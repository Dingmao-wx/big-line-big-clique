import BLBC.NoFrame
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace BLBC
open Filter

/-- The finite counterpart to OrderedWindows. -/
def FiniteOrders (m : ℕ) (K : ℝ) (N : ℕ) (X : Sites) : Prop :=
  ∀ W : Set Point, Convex ℝ W → ∀ A : Finset ℕ,
    (∀ i, i ∈ A ↔ i < N ∧ X i ∈ W) → ∀ f : Point → ℝ, AffCoord f →
      ∃ u : ℤ → ℝ, Ranked A (fun i => f (X i)) u ∧
        Rank.WindowComparison u K (m : ℤ) 1 (A.card : ℤ)

def rad (x : Point) := max |x.1| |x.2|

def unitIndices (n : ℕ) (X : Sites) :=
  (Finset.range n).filter fun i => rad (X i) ≤ 1

def tailIndices (n : ℕ) (X : Sites) (d : Fin 4) :=
  (Finset.range n).filter fun i => 1 < Cone.dot (X i) (Cone.axis d 0) ∧
    |Cone.dot (X i) (Cone.normal (Cone.axis d 0))| ≤ 1

structure Sample (m : ℕ) (K : ℝ) (M : ℕ) (N : ℕ → ℕ) (X : ℕ → Sites) : Prop where
  order : ∀ n, FiniteOrders m K (N n) (X n)
  sorted : ∀ n i j, i ≤ j → j < N n → rad (X n i) ≤ rad (X n j)
  count : ∀ n, m+1 ≤ (unitIndices (N n) (X n)).card ∧ (unitIndices (N n) (X n)).card ≤ M
  tails : ∀ d, Tendsto (fun n => (tailIndices (N n) (X n) d).card) atTop atTop

def LocalUpper (N : ℕ → ℕ) (X : ℕ → Sites) : Prop :=
  ∀ R : ℝ, ∃ B : ℕ, ∀ᶠ n in atTop,
    ((Finset.range (N n)).filter fun i => rad (X n i) ≤ R).card ≤ B

def LocalTails (N : ℕ → ℕ) (X : ℕ → Sites) : Prop :=
  ∀ d : Fin 4, ∀ q : ℕ, ∃ R : ℝ, ∀ᶠ n in atTop,
    q ≤ ((tailIndices (N n) (X n) d).filter fun i => rad (X n i) ≤ R).card

end BLBC

