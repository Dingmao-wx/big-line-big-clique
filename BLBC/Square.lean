import BLBC.Normal

namespace BLBC

private theorem aff_fst : AffCoord (fun p : Point => p.1) := by
  intro x y a b _
  rfl

private theorem aff_snd : AffCoord (fun p : Point => p.2) := by
  intro x y a b _
  rfl

private theorem finite_rect {X : Sites} (hf : LocFin X) (a b : ℝ) :
    {i | |(X i).1| ≤ a ∧ |(X i).2| ≤ b}.Finite :=
  (hf (max a b)).subset fun _ h =>
    ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_right _ _)⟩

private theorem horizontal_crop {X : Sites} (hf : LocFin X) (ht : Tails X) (F : ℝ) (B : ℕ) :
    ∃ D : Finset ℕ, Window X D ∧ (∀ i ∈ D, |(X i).2| ≤ 1) ∧
      (∀ i, |(X i).2| ≤ 1 → |(X i).1| ≤ F → i ∈ D) ∧
      B ≤ (D.filter (fun i => (X i).1 < -1)).card ∧
      B ≤ (D.filter (fun i => 1 < (X i).1)).card := by
  apply strip_crop hf aff_fst aff_snd 1 F (B := B)
  · intro R
    exact (finite_rect hf R 1).subset fun _ h => ⟨h.2, h.1⟩
  · intro R
    obtain ⟨i, hx, hy⟩ := ht 2 (-R)
    refine ⟨i, ?_, ?_⟩
    · simpa [Cone.dot, Cone.axis, Cone.normal] using hy
    · simpa [Cone.dot, Cone.axis] using hx
  · intro R
    obtain ⟨i, hx, hy⟩ := ht 0 R
    exact ⟨i, by simpa [Cone.dot, Cone.axis, Cone.normal] using hy,
      by simpa [Cone.dot, Cone.axis] using hx⟩

/-- A finite convex crop of the horizontal unit strip retains the full unit
square and at least `B` points in each tail. -/
theorem unit_crop {X : Sites} (hf : LocFin X) (ht : Tails X) (B : ℕ) :
    ∃ D : Finset ℕ, Window X D ∧ (∀ i ∈ D, |(X i).2| ≤ 1) ∧
      (∀ i, |(X i).2| ≤ 1 → |(X i).1| ≤ 1 → i ∈ D) ∧
      B ≤ (D.filter (fun i => (X i).1 < -1)).card ∧
      B ≤ (D.filter (fun i => 1 < (X i).1)).card :=
  horizontal_crop hf ht 1 B

private theorem vertical_crop {X : Sites} (hf : LocFin X) (ht : Tails X)
    (F : ℝ) (hF : 1 ≤ F) (B : ℕ) :
    ∃ D : Finset ℕ, Window X D ∧ (∀ i ∈ D, |(X i).1| ≤ F) ∧
      (∀ i, |(X i).1| ≤ F → |(X i).2| ≤ F → i ∈ D) ∧
      B ≤ (D.filter (fun i => (X i).2 < -1)).card ∧
      B ≤ (D.filter (fun i => 1 < (X i).2)).card := by
  apply strip_crop hf aff_snd aff_fst F F (finite_rect hf F) (B := B)
  · intro R
    obtain ⟨i, hy, hx⟩ := ht 3 (-R)
    exact ⟨i, (by simpa [Cone.dot, Cone.axis, Cone.normal] using hx : |(X i).1| ≤ 1).trans hF,
      by simpa [Cone.dot, Cone.axis] using hy⟩
  · intro R
    obtain ⟨i, hy, hx⟩ := ht 1 R
    exact ⟨i, (by simpa [Cone.dot, Cone.axis, Cone.normal] using hx : |(X i).1| ≤ 1).trans hF,
      by simpa [Cone.dot, Cone.axis] using hy⟩

/-- A normalized configuration has a uniform count bound in every fixed
square `[-F,F] × [-F,F]`. -/
theorem normal_cap {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) (F : ℝ) (hF : 1 ≤ F) :
    ∃ M : ℕ, ∀ {X : Sites}, Normal m K X → ∀ A : Finset ℕ,
      (∀ i ∈ A, |(X i).1| ≤ F ∧ |(X i).2| ≤ F) → A.card ≤ M := by
  obtain ⟨Bh, hcapH⟩ := span_cap hm hk (3 * m) F
  obtain ⟨Bv, hcapV⟩ := span_cap hm hk Bh F
  refine ⟨Bv, ?_⟩
  intro X hX A hA
  obtain ⟨⟨hlocal, htails, hordered⟩, W, hW, hWmin, hWmax⟩ := hX
  obtain ⟨D, hD, hDstrip, hDcontains, hDleft, hDright⟩ := horizontal_crop hlocal htails F Bh
  obtain ⟨u, hu, hcu⟩ := hordered D hD (fun p => p.1) aff_fst
  have hunit : D.filter (fun i => |(X i).1| ≤ 1) = W := by
    ext i
    rw [Finset.mem_filter, hW]
    exact ⟨fun h => ⟨h.2, hDstrip i h.1⟩, fun h => ⟨hDcontains i h.2 (h.1.trans hF), h.1⟩⟩
  have hunitCard : StripCount D (fun i => (X i).1) 1 = W.card := congrArg Finset.card hunit
  have hH := hcapH D (fun i => (X i).1) u hu hcu
    (by rw [hunitCard]; exact hWmin) (by rw [hunitCard]; exact hWmax) hDleft hDright
  obtain ⟨E, hE, hEstrip, hEcontains, hEleft, hEright⟩ := vertical_crop hlocal htails F hF Bv
  obtain ⟨v, hv, hcv⟩ := hordered E hE (fun p => p.2) aff_snd
  have hEmin : m + 1 ≤ StripCount E (fun i => (X i).2) 1 := by
    refine hWmin.trans (Finset.card_le_card ?_)
    intro i hi
    have hi' := (hW i).mp hi
    exact Finset.mem_filter.mpr ⟨hEcontains i (hi'.1.trans hF) (hi'.2.trans hF), hi'.2⟩
  have hEmax : StripCount E (fun i => (X i).2) 1 ≤ Bh := by
    refine (Finset.card_le_card ?_).trans hH
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hDcontains i hi'.2 (hEstrip i hi'.1), hEstrip i hi'.1⟩
  have hV := hcapV E (fun i => (X i).2) v hv hcv hEmin hEmax hEleft hEright
  refine (Finset.card_le_card ?_).trans hV
  intro i hi
  have hi' := hA i hi
  exact Finset.mem_filter.mpr ⟨hEcontains i hi'.1 hi'.2, hi'.2⟩

end BLBC
