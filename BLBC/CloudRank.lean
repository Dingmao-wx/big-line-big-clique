import BLBC.NoSample

noncomputable section
namespace BLBC

structure Listed (A : Cloud) (f : Point → ℝ) (u : ℤ → ℝ) : Prop where
  mono : Monotone u
  ltcut : ∀ i : ℤ, 1 ≤ i → i ≤ (A.card : ℤ) → ∀ c : ℝ,
    (u i < c ↔ i ≤ ((A.filter fun j => f j < c).card : ℤ))
  lecut : ∀ i : ℤ, 1 ≤ i → i ≤ (A.card : ℤ) → ∀ c : ℝ,
    (u i ≤ c ↔ i ≤ ((A.filter fun j => f j ≤ c).card : ℤ))

def Controlled (m : ℕ) (K : ℝ) (P : Cloud) : Prop :=
  ∀ D : Cloud, ClosedIn D P → ∀ f : Point → ℝ, AffCoord f →
    ∃ u, Listed D f u ∧ Rank.WindowComparison u K m 1 D.card

def flatBox (P : Cloud) (x y : Point → ℝ) (a b c d : ℝ) : Cloud :=
  P.filter fun p => (a ≤ x p ∧ x p ≤ b) ∧ c ≤ y p ∧ y p ≤ d

def RichBox (m M T : ℕ) (P : Cloud) (x y : Point → ℝ) (a b c d : ℝ) : Prop :=
  a < b ∧ c < d ∧ m+1 ≤ (flatBox P x y a b c d).card ∧
  (flatBox P x y a b c d).card ≤ M ∧
  T ≤ (P.filter fun p => x p < a ∧ c ≤ y p ∧ y p ≤ d).card ∧
  T ≤ (P.filter fun p => b < x p ∧ c ≤ y p ∧ y p ≤ d).card ∧
  T ≤ (P.filter fun p => y p < c ∧ a ≤ x p ∧ x p ≤ b).card ∧
  T ≤ (P.filter fun p => d < y p ∧ a ≤ x p ∧ x p ≤ b).card

end BLBC

