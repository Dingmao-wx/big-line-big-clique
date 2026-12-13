import BLBC.Window

noncomputable section

open Set Finset

namespace BLBC

private theorem Tails.infinite_halfspace {X : Sites} (h : Tails X) {a b : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    {i | c < a * (X i).1 + b * (X i).2}.Infinite := by
  intro hf
  let f (i : ℕ) := a * (X i).1 + b * (X i).2
  obtain ⟨B, hB⟩ := (hf.image f).bddAbove
  obtain ⟨i, hi⟩ := h.side hne (max B c)
  have hic : c < f i := (le_max_right B c).trans_lt hi
  have hiB : f i ≤ B := hB ⟨i, hic, rfl⟩
  exact (not_lt_of_ge hiB) ((le_max_left B c).trans_lt hi)

private theorem card_add_le_of_disjoint_subsets {A B D : Finset ℕ}
    (hA : A ⊆ D) (hB : B ⊆ D) (hd : Disjoint A B) :
    A.card + B.card ≤ D.card := by
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset hA hB)

/-- A line through a locally finite frame can have at most m indices,
counting all multiplicities. -/
theorem window_line_cap {X : Sites} {m : ℕ} {K : ℝ}
    (hm : 1 ≤ m) (hx : X ∈ FrameClass m K) :
    ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∀ A : Finset ℕ,
      (∀ i ∈ A, a * (X i).1 + b * (X i).2 = c) → A.card ≤ m := by
  intro a b c hne A hA
  by_contra! hmany
  obtain ⟨hfin, htail, hordered⟩ := hx
  let f (p : Point) := a * p.1 + b * p.2 - c
  have hf : AffCoord f := by
    intro p q r s hrs
    dsimp [f]
    nlinarith only [congrArg (c * ·) hrs]
  have hA0 (i : ℕ) (hi : i ∈ A) : f (X i) = 0 := sub_eq_zero.mpr (hA i hi)
  have hplus : {i | 0 < f (X i)}.Infinite := by
    simpa only [f, sub_pos] using htail.infinite_halfspace hne c
  have hminus : {i | f (X i) < 0}.Infinite := by
    have hne' : -a ≠ 0 ∨ -b ≠ 0 := hne.imp neg_ne_zero.mpr neg_ne_zero.mpr
    refine (htail.infinite_halfspace hne' (-c)).mono ?_
    intro i hi
    change -c < -a * (X i).1 + -b * (X i).2 at hi
    change a * (X i).1 + b * (X i).2 - c < 0
    linarith
  obtain ⟨N, hN, hNc⟩ := hminus.exists_subset_card_eq (2 * m)
  obtain ⟨P, hP, hPc⟩ := hplus.exists_subset_card_eq (2 * m)
  let radius (i : ℕ) := max |(X i).1| |(X i).2|
  obtain ⟨B, hB⟩ := (((A ∪ N ∪ P : Finset ℕ).finite_toSet).image radius).bddAbove
  let D := (hfin B).toFinset
  have hD (i : ℕ) : i ∈ D ↔ |(X i).1| ≤ B ∧ |(X i).2| ≤ B := (hfin B).mem_toFinset
  have hsub : A ∪ N ∪ P ⊆ D := by
    intro i hi
    have hrad : radius i ≤ B := hB ⟨i, hi, rfl⟩
    exact (hD i).mpr (max_le_iff.mp hrad)
  have hAD : A ⊆ D := fun _ hi => hsub (mem_union_left _ (mem_union_left _ hi))
  have hND : N ⊆ D := fun _ hi => hsub (mem_union_left _ (mem_union_right _ hi))
  have hPD : P ⊆ D := fun _ hi => hsub (mem_union_right _ hi)
  have hWin : Window X D := by
    refine ⟨Icc (-B) B ×ˢ Icc (-B) B, (convex_Icc (-B) B).prod (convex_Icc (-B) B), ?_⟩
    intro i
    simp only [hD, abs_le, Set.mem_prod, Set.mem_Icc]
  obtain ⟨u, hu, hcomp⟩ := hordered D hWin f hf
  let Dlt := D.filter fun i => f (X i) < 0
  let Dle := D.filter fun i => f (X i) ≤ 0
  have hNlt : N.card ≤ Dlt.card :=
    card_le_card fun _ hi => Finset.mem_filter.mpr ⟨hND hi, hN hi⟩
  have hleD : Dle.card ≤ D.card := card_le_card (filter_subset _ _)
  have hzeroCount : Dlt.card + A.card ≤ Dle.card := by
    apply card_add_le_of_disjoint_subsets
    · intro i hi
      obtain ⟨hiD, hip⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hiD, hip.le⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨hAD hi, (hA0 i hi).le⟩
    · exact Finset.disjoint_left.mpr fun i hi hj =>
        (Finset.mem_filter.mp hi).2.ne (hA0 i hj)
  have hposCount : Dle.card + P.card ≤ D.card := by
    refine card_add_le_of_disjoint_subsets (filter_subset _ _) hPD ?_
    exact Finset.disjoint_left.mpr fun i hi hj =>
      (not_lt_of_ge (Finset.mem_filter.mp hi).2) (hP hj)
  let lo : ℤ := (Dlt.card : ℤ) + 1
  let lastZero : ℤ := Dle.card
  have hlo : 1 ≤ lo ∧ lo ≤ D.card := by dsimp [lo]; omega
  have hlast : 1 ≤ lastZero ∧ lastZero ≤ D.card := by dsimp [lastZero]; omega
  have hnext : 1 ≤ lastZero + 1 ∧ lastZero + 1 ≤ D.card := by dsimp [lastZero]; omega
  have zero_at (i : ℤ) (hi : 1 ≤ i) (hiD : i ≤ D.card)
      (hil : (Dlt.card : ℤ) < i) (hir : i ≤ lastZero) : u i = 0 :=
    le_antisymm ((hu.lecut i hi hiD 0).mpr hir)
      (le_of_not_gt fun hiu => (not_le_of_gt hil) ((hu.ltcut i hi hiD 0).mp hiu))
  have hulo : u lo = 0 :=
    zero_at lo hlo.1 hlo.2 (by dsimp [lo]; omega) (by dsimp [lo, lastZero]; omega)
  have hulast : u lastZero = 0 :=
    zero_at lastZero hlast.1 hlast.2 (by dsimp [lastZero]; omega) le_rfl
  have hunext : 0 < u (lastZero + 1) := by
    apply lt_of_not_ge
    intro h
    have hle := (hu.lecut (lastZero + 1) hnext.1 hnext.2 0).mp h
    change lastZero + 1 ≤ lastZero at hle
    omega
  have hleft : 1 + 2 * (m : ℤ) ≤ lastZero := by dsimp [lastZero]; omega
  have hright : lastZero + 2 * (m : ℤ) ≤ D.card := by dsimp [lastZero]; omega
  have hz := Rank.zero_block_bound (m := (m : ℤ)) hu.mono (by exact_mod_cast hm) le_rfl
    hcomp hleft hright hulo hulast hunext
  dsimp [lo, lastZero] at hz
  omega

end BLBC
