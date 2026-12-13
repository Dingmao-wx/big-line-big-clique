import BLBC.Window

noncomputable section

open Set Finset

namespace BLBC

private theorem infinite_above_in {S : Set ℕ} {u : ℕ → ℝ}
    (h : ∀ R : ℝ, ∃ i ∈ S, R < u i) (c : ℝ) :
    {i | i ∈ S ∧ c < u i}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image u).bddAbove
  obtain ⟨i, hi, hlarge⟩ := h (max B c)
  have hc : c < u i := (le_max_right _ _).trans_lt hlarge
  have hiB : u i ≤ B := hB ⟨i, ⟨hi, hc⟩, rfl⟩
  exact (not_lt_of_ge hiB) ((le_max_left _ _).trans_lt hlarge)

private theorem convex_abs_bound {f : Point → ℝ} (hf : AffCoord f) (R : ℝ) :
    Convex ℝ {p | |f p| ≤ R} := by
  intro x hx y hy a b ha hb hab
  change |f x| ≤ R at hx
  change |f y| ≤ R at hy
  change |f (a • x + b • y)| ≤ R
  rw [hf _ _ _ _ hab]
  calc
    _ ≤ |a * f x| + |b * f y| := abs_add_le _ _
    _ ≤ a * R + b * R := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = R := by rw [← add_mul, hab, one_mul]

/-- Crop a strip to a finite convex window retaining both many tail points
and every point of the prescribed central section. -/
theorem strip_crop {X : Sites} (_hf : LocFin X) {f g : Point → ℝ}
    (ha : AffCoord f) (hb : AffCoord g) (L F : ℝ)
    (hn : ∀ R : ℝ, {i | |g (X i)| ≤ L ∧ |f (X i)| ≤ R}.Finite)
    (hl : ∀ R : ℝ, ∃ i, |g (X i)| ≤ L ∧ f (X i) < R)
    (hr : ∀ R : ℝ, ∃ i, |g (X i)| ≤ L ∧ R < f (X i)) (B : ℕ) :
    ∃ D : Finset ℕ, Window X D ∧ (∀ i ∈ D, |g (X i)| ≤ L) ∧
      (∀ i, |g (X i)| ≤ L → |f (X i)| ≤ F → i ∈ D) ∧
      B ≤ (D.filter (fun i => f (X i) < -1)).card ∧
      B ≤ (D.filter (fun i => 1 < f (X i))).card := by
  classical
  let S : Set ℕ := {i | |g (X i)| ≤ L}
  have hpos : {i | i ∈ S ∧ 1 < f (X i)}.Infinite :=
    infinite_above_in (S := S) hr 1
  have hneg : {i | i ∈ S ∧ f (X i) < -1}.Infinite := by
    have h : ∀ R : ℝ, ∃ i ∈ S, R < -f (X i) := by
      intro R
      obtain ⟨i, hi, hx⟩ := hl (-R)
      exact ⟨i, hi, by linarith⟩
    refine (infinite_above_in h 1).mono ?_
    intro i hi
    exact ⟨hi.1, by linarith [hi.2]⟩
  obtain ⟨N, hN, hNc⟩ := hneg.exists_subset_card_eq B
  obtain ⟨P, hP, hPc⟩ := hpos.exists_subset_card_eq B
  obtain ⟨r, hr'⟩ := (((N ∪ P : Finset ℕ).finite_toSet).image (fun i => |f (X i)|)).bddAbove
  let R := max F r
  let D := (hn R).toFinset
  have hD (i : ℕ) : i ∈ D ↔ |g (X i)| ≤ L ∧ |f (X i)| ≤ R := (hn R).mem_toFinset
  have hbound (i : ℕ) (hi : i ∈ N ∪ P) : |f (X i)| ≤ R :=
    (hr' ⟨i, hi, rfl⟩).trans (le_max_right F r)
  refine ⟨D, ⟨{p | |g p| ≤ L} ∩ {p | |f p| ≤ R},
    (convex_abs_bound hb L).inter (convex_abs_bound ha R), hD⟩,
    fun i hi => ((hD i).mp hi).1, ?_, ?_, ?_⟩
  · intro i hig hif
    exact (hD i).mpr ⟨hig, hif.trans (le_max_left F r)⟩
  · rw [← hNc]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨(hD i).mpr
      ⟨(hN hi).1, hbound i (Finset.mem_union_left _ hi)⟩, (hN hi).2⟩
  · rw [← hPc]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨(hD i).mpr
      ⟨(hP hi).1, hbound i (Finset.mem_union_right _ hi)⟩, (hP hi).2⟩

/-- The two transverse strip ends are unbounded in the V coordinate. -/
theorem tails_uv {X : Sites} {t : ℝ} (ht : Cone.FourTails (Set.range X) t)
    {L : ℝ} (hL : 0 < L) :
    (∀ R : ℝ, ∃ i, |U t (X i)| ≤ L ∧ V t (X i) < R) ∧
    (∀ R : ℝ, ∃ i, |U t (X i)| ≤ L ∧ R < V t (X i)) := by
  constructor
  · intro R
    obtain ⟨_, ⟨i, rfl⟩, hl, hw⟩ := ht 3 (-R) L hL
    have hv : Cone.dot (X i) (Cone.axis 3 t) = -V t (X i) := by
      simp [Cone.dot, Cone.axis, V]
      ring
    have hu : Cone.dot (X i) (Cone.normal (Cone.axis 3 t)) = U t (X i) := by
      simp [Cone.dot, Cone.axis, Cone.normal, U]
      ring
    rw [hv] at hl
    rw [hu] at hw
    exact ⟨i, hw.le, neg_lt_neg_iff.mp hl⟩
  · intro R
    obtain ⟨_, ⟨i, rfl⟩, hl, hw⟩ := ht 1 R L hL
    have hv : Cone.dot (X i) (Cone.axis 1 t) = V t (X i) := by
      simp [Cone.dot, Cone.axis, V]
      ring
    have hu : Cone.dot (X i) (Cone.normal (Cone.axis 1 t)) = -U t (X i) := by
      simp [Cone.dot, Cone.axis, Cone.normal, U]
      ring
    rw [hv] at hl
    rw [hu, abs_neg] at hw
    exact ⟨i, hw.le, hl⟩

end BLBC

