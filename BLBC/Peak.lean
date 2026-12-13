import BLBC.Diffuse
import BLBC.SplitMass
import BLBC.Packs

noncomputable section
open Filter Finset Topology
namespace BLBC

theorem small_windows {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {A : Clouds} {f : Heights} (hb : BoundedSize U A) (M ε : ℝ)
    (hnone : ∀ B : Clouds, Subcloud U B A → ∀ x, ε ≤ mass U B → ¬ Clusters U B f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in (U : Filter ℕ), ∀ x : ℝ, |x| ≤ M →
      (((A n).filter fun p => |f n p - x| ≤ δ).card : ℝ) ≤ ε * n := by
  classical
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hU
  by_contra! hfail
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let around (n : ℕ) (x δ : ℝ) : Cloud := (A n).filter fun p => |f n p - x| ≤ δ
  have hstep (j : ℕ) : ∀ᶠ n in (U : Filter ℕ),
      ∃ x : ℝ, |x| ≤ M ∧ ε * n < ((around n x (r j)).card : ℝ) := by
    have h := Ultrafilter.eventually_not.mpr (hfail (r j) (by dsimp [r]; positivity))
    filter_upwards [h] with n hn
    push_neg at hn
    exact hn
  obtain ⟨s, hs, hgood⟩ := slow_index hU hstep
  let center (n : ℕ) : ℝ :=
    Classical.epsilon (fun x : ℝ => |x| ≤ M ∧ ε * n < ((around n x (r (s n))).card : ℝ))
  let B : Clouds := fun n => around n (center n) (r (s n))
  have hcenter : ∀ᶠ n in (U : Filter ℕ), |center n| ≤ M ∧ ε * n < (B n).card :=
    hgood.mono (fun _ h => Classical.epsilon_spec h)
  have hsub : Subcloud U B A := Eventually.of_forall fun _ => filter_subset _ _
  have hbB := hb.mono hsub
  have hmass : ε ≤ mass U B := by
    apply ge_of_tendsto (mass_tendsto hbB)
    filter_upwards [hcenter, hnpos] with n hn hnp
    exact (le_div_iff₀ (Nat.cast_pos.mpr hnp)).mpr hn.2.le
  obtain ⟨x, _, _, hx⟩ := ultra_converge (hcenter.mono fun _ hn => abs_le.mp hn.1)
  have hsmall : Tendsto (fun n => r (s n)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs
  exact hnone B hsub x hmass (by
    intro e he
    have hr : ∀ᶠ n in (U : Filter ℕ), r (s n) < e / 2 :=
      hsmall.eventually (gt_mem_nhds (half_pos he))
    have hc : ∀ᶠ n in (U : Filter ℕ), |center n - x| < e / 2 := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hx (e / 2) (half_pos he))
    filter_upwards [hr, hc] with n hrn hcn
    intro p hp
    have hnear : |f n p - center n| ≤ r (s n) := (mem_filter.mp hp).2
    rw [show f n p - x = (f n p - center n) + (center n - x) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hnear, hrn, hcn]))

theorem peak {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {P : Clouds} {f : Heights} (hp : BoundedSize U P) (h : HasCluster U P f) :
    ∃ (B : Clouds) (x δ : ℝ), Subcloud U B P ∧ Clusters U B f x ∧
      0 < mass U B ∧ 0 < δ ∧ ∀ᶠ n in (U : Filter ℕ), ∀ y : ℝ, |y| ≤ 1 →
        (((P n).filter fun p => |f n p - y| ≤ δ).card : ℝ) ≤ 2 * mass U B * n := by
  let S := {r : ℝ | ∃ B : Clouds, Subcloud U B P ∧ (∃ x, Clusters U B f x) ∧ r = mass U B}
  obtain ⟨D,hd,hs,hx⟩ := h
  have hmem : mass U D ∈ S := ⟨D,hs,hx,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨mass U P,?_⟩
    rintro _ ⟨E,he,_,rfl⟩
    exact mass_mono he hp
  have hpos := ((mass_pos_iff hU (hp.mono hs)).mpr hd).trans_le (le_csSup hbd hmem)
  obtain ⟨_,⟨B,hb,⟨x,hcl⟩,rfl⟩,hbig⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,hmem⟩)
    (show sSup S / 2 < sSup S by linarith)
  have hh : ∀ E : Clouds, Subcloud U E P → ∀ y, 2 * mass U B ≤ mass U E → ¬ Clusters U E f y := by
    intro E he y hle hc
    have htop := le_csSup hbd (show mass U E ∈ S from ⟨E,he,⟨y,hc⟩,rfl⟩)
    linarith
  obtain ⟨δ,hδ,hnear⟩ := small_windows hU hp 1 _ hh
  exact ⟨B,x,δ,hb,hcl,by linarith,hδ,hnear⟩

theorem cluster_in_atoms {U : Ultrafilter ℕ} {P A B : Clouds} {f : Heights} {x : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P)
    (ha : Subcloud U A P) (hb : Subcloud U B P)
    (hd : ¬ HasCluster U (fun n => P n \ A n) f) (hx : Clusters U B f x) :
    mass U B ≤ mass U A := by
  classical
  let C : Clouds := fun n => B n ∩ A n
  have hcb : Subcloud U C B := Eventually.of_forall fun _ => inter_subset_left
  have hca : Subcloud U C A := Eventually.of_forall fun _ => inter_subset_right
  have hbc : Subcloud U (fun n => B n \ C n) B := Eventually.of_forall fun _ => sdiff_subset
  have hsub : Subcloud U (fun n => B n \ C n) (fun n => P n \ A n) := by
    filter_upwards [hb] with n hn
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨hn h₁,fun h' => h₂ (mem_inter.mpr ⟨h₁,h'⟩)⟩
  by_contra! hh
  have hl := (mass_pos_iff hU ((hp.mono hb).mono hbc)).mp (by
    rw [mass_sdiff (hp.mono hb) hcb]
    linarith [mass_mono hca (hp.mono ha)])
  exact hd ⟨_,hl,hsub,x,hx.mono hbc⟩

end BLBC
