import BLBC.SplitMass
import Mathlib.Analysis.SpecificLimits.Basic

namespace BLBC
open Filter Topology

def AtZero (U : Ultrafilter ℕ) (P : Clouds) (f : Heights) : Prop :=
  ∃ A : Clouds, Large U A ∧ Subcloud U A P ∧ Clusters U A f 0

private noncomputable def radius (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

private theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

private noncomputable def core (P : Clouds) (f : Heights) (d : ℕ → ℝ) : Clouds :=
  fun n => (P n).filter (fun p => |f n p| ≤ d n)

private theorem core_sub (U : Ultrafilter ℕ) (P : Clouds) (f : Heights) (d : ℕ → ℝ) :
    Subcloud U (core P f d) P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)

private theorem core_mono {U : Ultrafilter ℕ} {P : Clouds} {f : Heights} {d e : ℕ → ℝ}
    (h : ∀ᶠ n in (U : Filter ℕ), d n ≤ e n) : Subcloud U (core P f d) (core P f e) := by
  filter_upwards [h] with n hn p hp
  obtain ⟨hpP, hp'⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hpP, hp'.trans hn⟩

private noncomputable def core_values (U : Ultrafilter ℕ) (P : Clouds) (f : Heights) : Set ℝ :=
  Set.range (fun j => mass U (core P f (fun _ => radius j)))

private theorem core_values_bdd {U : Ultrafilter ℕ} {P : Clouds} (hp : BoundedSize U P)
    (f : Heights) : BddBelow (core_values U P f) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact mass_nonneg (hp.mono (core_sub U P f (fun _ => radius j)))

private theorem diagonal_core {U : Ultrafilter ℕ} {P : Clouds}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (f : Heights) :
    ∃ d : ℕ → ℝ, Tendsto d (U : Filter ℕ) (𝓝 0) ∧ (∀ n, 0 < d n) ∧
      sInf (core_values U P f) ≤ mass U (core P f d) := by
  let m := sInf (core_values U P f)
  have htest (j : ℕ) : ∀ᶠ n in (U : Filter ℕ),
      m - radius j ≤ ((core P f (fun _ => radius j) n).card : ℝ) / n := by
    have hm : m ≤ mass U (core P f (fun _ => radius j)) :=
      csInf_le (core_values_bdd hp f) ⟨j, rfl⟩
    have hlt := (sub_lt_self _ (radius_pos j)).trans_le hm
    have hlim := mass_tendsto (hp.mono (core_sub U P f (fun _ => radius j)))
    exact (hlim.eventually (Ioi_mem_nhds hlt)).mono (fun _ hn => hn.le)
  obtain ⟨s, hs, hdiag⟩ := slow_index hU htest
  let d (n : ℕ) := radius (s n)
  have hd : Tendsto d (U : Filter ℕ) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hs
  have hlower : Tendsto (fun n => m - d n) (U : Filter ℕ) (𝓝 m) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  exact ⟨d, hd, fun _ => radius_pos _,
    le_of_tendsto_of_tendsto hlower (mass_tendsto (hp.mono (core_sub U P f d))) hdiag⟩

/-- A shrinking positive threshold captures every positive-mass zero
cluster up to an error of mass zero. -/
theorem saturated {U : Ultrafilter ℕ} {P : Clouds} (hU : (U : Filter ℕ) ≤ atTop)
    (hp : BoundedSize U P) (f : Heights) :
    ∃ d : ℕ → ℝ, Tendsto d (U : Filter ℕ) (𝓝 0) ∧ (∀ n, 0 < d n) ∧
      ¬ AtZero U (fun n => (P n).filter (fun p => d n < |f n p|)) f := by
  classical
  obtain ⟨d, hd, hpos, hmass⟩ := diagonal_core hU hp f
  refine ⟨d, hd, hpos, ?_⟩
  rintro ⟨A, hAL, hAout, hAcl⟩
  have hAP : Subcloud U A P := hAout.trans (Eventually.of_forall (fun _ => Finset.filter_subset _ _))
  have hbA := hp.mono hAP
  have hApos := (mass_pos_iff hU hbA).mpr hAL
  let C := core P f d
  have hbC := hp.mono (core_sub U P f d)
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (C n) (A n) := by
    filter_upwards [hAout] with n hn
    exact Finset.disjoint_left.mpr (fun _ hp hq => (not_lt_of_ge (Finset.mem_filter.mp hp).2)
      (Finset.mem_filter.mp (hn hq)).2)
  have hAcore (j : ℕ) : Subcloud U A (core P f (fun _ => radius j)) := by
    filter_upwards [hAP, hAcl (radius j) (radius_pos j)] with n hAn hcl p hpA
    exact Finset.mem_filter.mpr ⟨hAn hpA, by simpa only [sub_zero] using hcl p hpA⟩
  have hCcore (j : ℕ) : Subcloud U C (core P f (fun _ => radius j)) :=
    core_mono ((hd.eventually_lt_const (radius_pos j)).mono (fun _ hn => hn.le))
  have hbound (j : ℕ) : mass U C + mass U A ≤ mass U (core P f (fun _ => radius j)) := by
    rw [← mass_add hbC hbA hdis]
    apply mass_mono _ (hp.mono (core_sub U P f (fun _ => radius j)))
    filter_upwards [hCcore j, hAcore j] with n hCn hAn using Finset.union_subset hCn hAn
  have hnear : sInf (core_values U P f) < sInf (core_values U P f) + mass U A :=
    lt_add_of_pos_right _ hApos
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hnear
  change sInf (core_values U P f) ≤ mass U C at hmass
  linarith only [hbound j, hj, hmass]

/-- If no positive-mass subcloud clusters at zero, a fixed positive
distance from zero retains at least half of the cloud's mass. -/
theorem separated_piece {U : Ultrafilter ℕ} {P : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (h : ¬ AtZero U P f)
    (hpos : 0 < mass U P) :
    ∃ δ : ℝ, 0 < δ ∧ mass U P / 2 ≤ mass U (fun n => (P n).filter (fun p => δ ≤ |f n p|)) := by
  classical
  obtain ⟨d, hd, _, hmass⟩ := diagonal_core hU hp f
  have hInf : sInf (core_values U P f) ≤ 0 := by
    by_contra! hn
    have hsub := core_sub U P f d
    have hlarge := (mass_pos_iff hU (hp.mono hsub)).mp (hn.trans_le hmass)
    apply h
    refine ⟨core P f d, hlarge, hsub, ?_⟩
    intro ε hε
    filter_upwards [hd.eventually_lt_const hε] with n hn p hp'
    simpa only [sub_zero] using (Finset.mem_filter.mp hp').2.trans hn.le
  have hlt : sInf (core_values U P f) < mass U P / 2 := hInf.trans_lt (by positivity)
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
  refine ⟨radius j, radius_pos j, ?_⟩
  let C := core P f (fun _ => radius j)
  let B : Clouds := fun n => (P n).filter (fun p => radius j ≤ |f n p|)
  have hsub : Subcloud U (fun n => P n \ C n) B := Eventually.of_forall (fun _ _ hp' => by
    obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp'
    exact Finset.mem_filter.mpr ⟨hpP, (lt_of_not_ge (fun habs => hpC (Finset.mem_filter.mpr ⟨hpP, habs⟩))).le⟩)
  have hbB : BoundedSize U B := hp.mono (Eventually.of_forall (fun _ => Finset.filter_subset _ _))
  have hmono := mass_mono hsub hbB
  have hdiff := mass_sdiff hp (core_sub U P f (fun _ => radius j))
  change mass U (fun n => P n \ C n) = mass U P - mass U C at hdiff
  change mass U C < mass U P / 2 at hj
  change mass U P / 2 ≤ mass U B
  linarith only [hj, hmono, hdiff]

end BLBC
