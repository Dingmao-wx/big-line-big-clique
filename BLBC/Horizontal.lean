import BLBC.Bulk
import BLBC.Projective

open Filter
namespace BLBC

def Narrow (U : Ultrafilter ℕ) (A : Clouds) (X : Heights) (x d : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, |X n p - x n| ≤ ε * d n

structure Aligned (U : Ultrafilter ℕ) (A B C : Clouds) (X : Heights)
    (a b c : ℕ → ℝ) : Prop where
  sep : ∀ᶠ n in (U : Filter ℕ), a n < b n ∧ b n < c n
  left : Narrow U A X a (fun n => b n - a n)
  midL : Narrow U B X b (fun n => b n - a n)
  midR : Narrow U B X b (fun n => c n - b n)
  right : Narrow U C X c (fun n => c n - b n)

abbrev Frames := ℕ → Frame

def RegularOn (U : Ultrafilter ℕ) (F : Frames) (A : Clouds) : Prop :=
  ∃ d : ℕ → ℝ, (∀ᶠ n in (U : Filter ℕ), 0 < d n) ∧
    Clusters U A (fun n p => (F n).w.ev p / d n) 1

noncomputable def mapped (F : Frames) (A : Clouds) : Clouds :=
  fun n => (A n).image (F n).map

def Horizontal (U : Ultrafilter ℕ) (F : Frames) (A : Clouds) (x : ℝ) : Prop :=
  RegularOn U F A ∧ Clusters U (mapped F A) (fun _ p => p.1) x

end BLBC
