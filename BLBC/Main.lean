import BLBC.LastReduction
import BLBC.MakeStripes
import BLBC.StretchProof

namespace BLBC

theorem big_line_big_clique : Conjecture := by
  apply conjecture_of_flat
  intro k l _ hl ih
  by_contra hf
  obtain ⟨U,P,X,Y,F,M,hU,h⟩ := make_stripes (by omega) ih hf
  exact no_stretch hU (by omega) ih h (prove_stretch hU (by omega) ih h)

/-- Full statement over the real plane, with all project definitions expanded. -/
theorem explicit_statement :
    ∀ k l : ℕ, 0 < k → 0 < l → ∃ N : ℕ, ∀ P : Finset (ℝ × ℝ), N ≤ P.card →
      (∃ (a b c : ℝ) (D : Finset (ℝ × ℝ)), (a ≠ 0 ∨ b ≠ 0) ∧ D ⊆ P ∧
        l ≤ D.card ∧ ∀ x ∈ D, a*x.1 + b*x.2 = c) ∨
      (∃ S : Finset (ℝ × ℝ), (S ⊆ P ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∀ z ∈ P, z ∉ openSegment ℝ x y) ∧ k ≤ S.card) :=
  big_line_big_clique

end BLBC
