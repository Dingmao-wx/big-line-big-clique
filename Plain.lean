import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

/-- A formulation independent of BLBC imports. Both witnesses have exact size.
    Visibility is expressed by intersection with the closed segment. -/
def PlaneVisibilityStatement : Prop :=
  ∀ k l : ℕ, 1 ≤ k → 1 ≤ l → ∃ N : ℕ, 1 ≤ N ∧
    ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∃ D ⊆ P, D.card = l ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ p ∈ D, a * p.1 + b * p.2 = c) ∨
      (∃ S ⊆ P, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        (P : Set (ℝ × ℝ)) ∩ segment ℝ x y = {x, y})
