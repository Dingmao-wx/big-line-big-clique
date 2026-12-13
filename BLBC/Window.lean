import BLBC.Tail
import BLBC.Gap
import Mathlib.Analysis.Convex.Basic

noncomputable section
namespace BLBC

/-- An ordered list on indices [1,#A]. Both strict and weak cuts are recorded
to avoid imposing an order on ties. -/
structure Ranked (A : Finset ℕ) (f : ℕ → ℝ) (u : ℤ → ℝ) : Prop where
  mono : Monotone u
  ltcut : ∀ i : ℤ, 1 ≤ i → i ≤ (A.card : ℤ) → ∀ c : ℝ,
    (u i < c ↔ i ≤ ((A.filter fun j => f j < c).card : ℤ))
  lecut : ∀ i : ℤ, 1 ≤ i → i ≤ (A.card : ℤ) → ∀ c : ℝ,
    (u i ≤ c ↔ i ≤ ((A.filter fun j => f j ≤ c).card : ℤ))

def Window (X : Sites) (A : Finset ℕ) : Prop :=
  ∃ W : Set Point, Convex ℝ W ∧ ∀ i, i ∈ A ↔ X i ∈ W

def OrderedWindows (m : ℕ) (K : ℝ) (X : Sites) : Prop :=
  ∀ A : Finset ℕ, Window X A → ∀ f : Point → ℝ, AffCoord f →
    ∃ u : ℤ → ℝ, Ranked A (fun i => f (X i)) u ∧
      Rank.WindowComparison u K (m : ℤ) 1 (A.card : ℤ)

def LocFin (X : Sites) : Prop :=
  ∀ B : ℝ, {i | |(X i).1| ≤ B ∧ |(X i).2| ≤ B}.Finite

def FrameClass (m : ℕ) (K : ℝ) : Set Sites :=
  {X | LocFin X ∧ Tails X ∧ OrderedWindows m K X}

end BLBC

