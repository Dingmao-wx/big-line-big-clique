import BLBC.Before
import BLBC.RankWindow

namespace BLBC
open Filter

def Colorful (P : Cloud) (X Y : Point → ℝ) (F m : ℕ) : Prop :=
  ∀ i j : ℕ, i + m ≤ j → j ≤ P.card →
    let W := rankWindow P X i j
    (j - i ≤ F * (W.filter fun p => Y p ≤ 0).card) ∧
    (j - i ≤ F * (W.filter fun p => 1 ≤ Y p).card)

structure Striped (U : Ultrafilter ℕ) (k l : ℕ) (P : Clouds) (X Y : Heights)
    (F : ℕ) (M : ℝ) : Prop extends SpreadCloud U k l P X where
  affY : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n)
  boundY : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, |Y n p| ≤ M
  hF : 1 ≤ F
  hM : 1 ≤ M
  color : ∀ j : ℕ, 1 ≤ j → ∀ᶠ n in (U : Filter ℕ),
    Colorful (P n) (X n) (Y n) F ((P n).card / j)

end BLBC
