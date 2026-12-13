import BLBC.TinyAtoms
import BLBC.SplitMass

noncomputable section

open Filter Finset

namespace BLBC

private theorem mass_sdiff_lower {U : Ultrafilter ℕ} {A B : Clouds}
    (ha : BoundedSize U A) (hb : BoundedSize U B) :
    mass U A - mass U B ≤ mass U (fun n => A n \ B n) := by
  classical
  have hsub : Subcloud U (fun n => A n \ B n) A :=
    Eventually.of_forall (fun _ => sdiff_subset)
  apply sub_le_iff_le_add.mpr
  apply le_of_tendsto_of_tendsto (mass_tendsto ha)
    ((mass_tendsto (ha.mono hsub)).add (mass_tendsto hb))
  apply Eventually.of_forall
  intro n
  change ((A n).card : ℝ) / n ≤ (((A n \ B n).card : ℝ) / n) + ((B n).card : ℝ) / n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card_sdiff_add_card (s := A n) (t := B n))
    (Nat.cast_nonneg _)

/-- Trimming a small two-sided height tail preserves both a large diffuse
subcloud and a large cluster at the original height. -/
theorem trim_height {U : Ultrafilter ℕ} {P A I : Clouds} {X H : Heights} {u M : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (hmix : Mixture U P A X)
    (hsmall : mass U A ≤ mass U P / 4) (hi : Subcloud U I P) (him : 0 < mass U I)
    (hmi : mass U I ≤ mass U A) (hu : Clusters U I X u)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (H n))
    (htail : ∀ᶠ n in (U : Filter ℕ),
      (((P n).filter (fun p => M < |H n p|)).card : ℝ) < mass U I / 2 * n) :
    ∃ T D J : Clouds,
      (∀ᶠ n in (U : Filter ℕ), ClosedIn (T n) (P n) ∧ ∀ p ∈ T n, |H n p| ≤ M) ∧
      mass U P / 2 < mass U T ∧ Subcloud U D T ∧ Large U D ∧ ¬ HasCluster U D X ∧
      Subcloud U J T ∧ Large U J ∧ Clusters U J X u := by
  classical
  let O : Clouds := fun n => (P n).filter (fun p => M < |H n p|)
  let T : Clouds := fun n => (P n).filter (fun p => |H n p| ≤ M)
  let D : Clouds := fun n => T n \ A n
  let J : Clouds := fun n => I n ∩ T n
  have hOP : Subcloud U O P := Eventually.of_forall (fun _ => filter_subset _ _)
  have hTP : Subcloud U T P := Eventually.of_forall (fun _ => filter_subset _ _)
  have hbO := hp.mono hOP
  have hbT := hp.mono hTP
  have hbA := hp.mono hmix.sub
  have hbI := hp.mono hi
  have hO : mass U O ≤ mass U I / 2 := by
    apply le_of_tendsto (mass_tendsto hbO)
    filter_upwards [htail, (eventually_gt_atTop (0 : ℕ)).filter_mono hU] with n h hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr h.le
  have hTeq : T = fun n => P n \ O n := by
    funext n
    ext p
    simp only [T, O, mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, fun ht => (not_lt_of_ge h.2) ht.2⟩,
      fun h => ⟨h.1, le_of_not_gt (fun ht => h.2 ⟨h.1, ht⟩)⟩⟩
  have hTmass : mass U P / 2 < mass U T := by
    rw [hTeq, mass_sdiff hp hOP]
    linarith only [hO, hsmall, him, hmi]
  have hTclosed : ∀ᶠ n in (U : Filter ℕ), ClosedIn (T n) (P n) ∧
      ∀ p ∈ T n, |H n p| ≤ M := by
    filter_upwards [hf] with n hn
    refine ⟨⟨filter_subset _ _, ?_⟩, (fun p hp => (mem_filter.mp hp).2)⟩
    intro p q z hp hq hz hs
    have hP := abs_le.mp (mem_filter.mp hp).2
    have hQ := abs_le.mp (mem_filter.mp hq).2
    have hbet := coord_between hn hs
    exact mem_filter.mpr ⟨hz, abs_le.mpr
      ⟨(le_min hP.1 hQ.1).trans hbet.1, hbet.2.trans (max_le hP.2 hQ.2)⟩⟩
  have hDT : Subcloud U D T := Eventually.of_forall (fun _ => sdiff_subset)
  have hDdiff : Subcloud U D (fun n => P n \ A n) := by
    filter_upwards [hTP] with n h p hp
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨h h₁, h₂⟩
  have hDmass : 0 < mass U D := by
    have hlow : mass U T - mass U A ≤ mass U D := mass_sdiff_lower hbT hbA
    linarith only [hlow, hTmass, hsmall, him, hmi]
  have hDlarge := (mass_pos_iff hU (hbT.mono hDT)).mp hDmass
  have hJT : Subcloud U J T := Eventually.of_forall (fun _ => inter_subset_right)
  have hJI : Subcloud U J I := Eventually.of_forall (fun _ => inter_subset_left)
  have hbJ := hbI.mono hJI
  have hIJ : Subcloud U (fun n => I n \ O n) J := by
    filter_upwards [hi] with n hin p hp
    obtain ⟨hpI, hout⟩ := mem_sdiff.mp hp
    have hpT : p ∈ T n := mem_filter.mpr ⟨hin hpI, le_of_not_gt
      (fun h => hout (mem_filter.mpr ⟨hin hpI, h⟩))⟩
    exact mem_inter.mpr ⟨hpI, hpT⟩
  have hJmass : 0 < mass U J := by
    have hlow := (mass_sdiff_lower hbI hbO).trans (mass_mono hIJ hbJ)
    linarith only [hlow, hO, him]
  have hJlarge := (mass_pos_iff hU hbJ).mp hJmass
  refine ⟨T, D, J, hTclosed, hTmass, hDT, hDlarge, no_cluster_subcloud hmix.diffuse hDdiff,
    hJT, hJlarge, ?_⟩
  intro ε hε
  filter_upwards [hu ε hε, hJI] with n h hn p hp
  exact h p (hn hp)

end BLBC

