import BLBC.Mass
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

open Filter Finset Topology

namespace BLBC

/-- The absence of a large cluster is equivalent to uniformly small counts in
sufficiently narrow intervals centered in any fixed bounded set. -/
theorem diffuse_iff {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {A : Clouds} {f : Heights} (hb : BoundedSize U A) :
    ¬ HasCluster U A f ↔ ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in (U : Filter ℕ), ∀ x : ℝ, |x| ≤ M →
        (((A n).filter fun p => |f n p - x| ≤ δ).card : ℝ) ≤ ε * n := by
  classical
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hU
  constructor
  · intro hnone M ε hε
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
    have hlarge := (mass_pos_iff hU hbB).mp (hε.trans_le hmass)
    obtain ⟨x, _, _, hx⟩ := ultra_converge (hcenter.mono fun _ hn => abs_le.mp hn.1)
    have hsmall : Tendsto (fun n => r (s n)) (U : Filter ℕ) (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hs
    apply hnone
    refine ⟨B, hlarge, hsub, x, ?_⟩
    intro e he
    have hr : ∀ᶠ n in (U : Filter ℕ), r (s n) < e / 2 :=
      hsmall.eventually (gt_mem_nhds (half_pos he))
    have hc : ∀ᶠ n in (U : Filter ℕ), |center n - x| < e / 2 := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hx (e / 2) (half_pos he))
    filter_upwards [hr, hc] with n hrn hcn
    intro p hp
    have hnear : |f n p - center n| ≤ r (s n) := (mem_filter.mp hp).2
    rw [show f n p - x = (f n p - center n) + (center n - x) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hnear, hrn, hcn])
  · intro hdiff
    rintro ⟨B, hlarge, hsub, x, hx⟩
    have hbB := hb.mono hsub
    have hmass := (mass_pos_iff hU hbB).mpr hlarge
    have hhalf := half_pos hmass
    obtain ⟨δ, hδ, hsmall⟩ := hdiff |x| (mass U B / 2) hhalf
    have hle : mass U B ≤ mass U B / 2 := by
      apply le_of_tendsto (mass_tendsto hbB)
      filter_upwards [hsmall, hsub, hx δ hδ, hnpos] with n hsn hbn hxn hn
      have hsubset : B n ⊆ (A n).filter (fun p => |f n p - x| ≤ δ) :=
        fun p hp => mem_filter.mpr ⟨hbn hp, hxn p hp⟩
      apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      exact (Nat.cast_le.mpr (card_le_card hsubset)).trans (hsn x le_rfl)
    linarith only [hmass, hle]

/-- Uniformly vanishing changes of height preserve the absence of a large cluster. -/
theorem diffuse_stable {U : Ultrafilter ℕ} {A : Clouds} {f g : Heights}
    (h : ¬ HasCluster U A f) (hnear : Clusters U A (fun n p => g n p - f n p) 0) :
    ¬ HasCluster U A g := by
  rintro ⟨B, hlarge, hsub, x, hx⟩
  apply h
  refine ⟨B, hlarge, hsub, x, ?_⟩
  intro ε hε
  filter_upwards [hsub, hx (ε / 2) (half_pos hε), hnear (ε / 2) (half_pos hε)]
    with n hsn hxn hnn
  intro p hp
  have hdiff : |g n p - f n p| ≤ ε / 2 := by
    simpa only [sub_zero] using hnn p (hsn hp)
  rw [show f n p - x = (g n p - x) + -(g n p - f n p) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [hxn p hp, hdiff])

end BLBC
