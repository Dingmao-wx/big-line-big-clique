import BLBC.Geometry
import Mathlib.Order.Filter.AtTopBot.Basic

noncomputable section

open Filter Finset

namespace BLBC

/-- On the unit box, finite groups of source indices admit injective matches
to target indices with arbitrarily small coordinate errors. -/
def LocalMatch (X : ℕ → ℕ → Point) (Y : ℕ → Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ A : Finset ℕ,
    (∀ i ∈ A, |(X n i).1| ≤ 1 ∧ |(X n i).2| ≤ 1) →
    ∃ f : ℕ → ℕ, Set.InjOn f (A : Set ℕ) ∧ ∀ i ∈ A,
      |(X n i).1 - (Y (f i)).1| < ε ∧ |(X n i).2 - (Y (f i)).2| < ε

/-- Indexed multiplicities converging to the origin survive locally finite matching. -/
theorem match_zero {X : ℕ → ℕ → Point} {Y : ℕ → Point} {A : Finset ℕ}
    (h : LocalMatch X Y) (hfin : {i | |(Y i).1| ≤ 1 ∧ |(Y i).2| ≤ 1}.Finite)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ i ∈ A,
      |(X n i).1| < ε ∧ |(X n i).2| < ε) :
    ∃ B : Finset ℕ, B.card = A.card ∧ ∀ i ∈ B, Y i = 0 := by
  let S := hfin.toFinset.filter fun i => Y i ≠ 0
  let radius (i : ℕ) : ℝ := max |(Y i).1| |(Y i).2|
  let R := insert 1 (S.image radius)
  obtain ⟨δ, hδR, hδmin⟩ := exists_min_image R id ⟨1, mem_insert_self _ _⟩
  have hδle : δ ≤ 1 := hδmin 1 (mem_insert_self _ _)
  have hδpos : 0 < δ := by
    rcases mem_insert.mp hδR with hδ | hδ
    · rw [hδ]
      exact zero_lt_one
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hδ
      have hne := (mem_filter.mp hi).2
      change 0 < max |(Y i).1| |(Y i).2|
      rw [lt_max_iff, abs_pos, abs_pos]
      by_contra! hzero
      exact hne (Prod.ext hzero.1 hzero.2)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδpos
  have hεle : ε ≤ 1 := by dsimp [ε]; linarith
  obtain ⟨n, hmatch, hn⟩ := ((h ε hε).and (hc ε hε)).exists
  obtain ⟨f, hf, herr⟩ := hmatch A fun i hi =>
    ⟨(hn i hi).1.le.trans hεle, (hn i hi).2.le.trans hεle⟩
  have hclose {a b : ℝ} (ha : |a| < ε) (hab : |a - b| < ε) : |b| < δ := by
    calc
      |b| = |a + -(a - b)| := by rw [show a + -(a - b) = b by ring]
      _ ≤ |a| + |a - b| := by simpa only [abs_neg] using abs_add_le a (-(a - b))
      _ < δ := by dsimp [ε] at ha hab; linarith
  refine ⟨A.image f, card_image_of_injOn hf, ?_⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  have h₁ := hclose (hn i hi).1 (herr i hi).1
  have h₂ := hclose (hn i hi).2 (herr i hi).2
  by_contra hne
  have hunit : f i ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨h₁.le.trans hδle, h₂.le.trans hδle⟩
  have hiS : f i ∈ S := mem_filter.mpr ⟨hunit, hne⟩
  have hrad : δ ≤ radius (f i) := hδmin _ (mem_insert_of_mem (mem_image_of_mem _ hiS))
  exact (not_lt_of_ge hrad) (max_lt h₁ h₂)

end BLBC
