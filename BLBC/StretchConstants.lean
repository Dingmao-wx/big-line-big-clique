import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BLBC

private theorem le_double_div {x c : ℕ} (hc : 0 < c) (hx : c ≤ x) :
    x ≤ 2 * c * (x / c) := by
  have hq := Nat.div_pos hx hc
  calc
    x ≤ c * (x / c + 1) := (Nat.lt_mul_div_succ x hc).le
    _ ≤ c * (2 * (x / c)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Choose integer parameters for the two rank scales and bound the error terms. -/
theorem stretch_constants {l N F H : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ N)
    (hf : 1 ≤ F) (hh : 1 ≤ H) :
    ∃ J D K H' m₀ : ℕ, 1 ≤ J ∧ 1 ≤ D ∧ 1 ≤ K ∧ 1 ≤ H' ∧
      ∀ m w : ℕ, m₀ ≤ m → 8 * w ≤ m → m ≤ 16 * w →
        ∃ r t : ℕ, 1 ≤ r ∧ 1 ≤ t ∧ J * r ≤ w ∧ w ≤ 2 * J * r ∧ 2 * N ≤ r ∧
          m / D ≤ t ∧ m / K < r ∧ H * (16 * J * t) ≤ m ∧ H' * (4 * N * l * (3 * r)) ≤ J * t ∧
          ∀ a b e v h : ℕ, t ≤ F * a → t ≤ F * b → b ≤ t → H' * h ≤ t →
            v * r ≤ 4 * N * l * m → a * (b / N) ≤ l * e + l * m * (m / K) + 4 * l * t * h →
              e ≤ l * b * v * v * (m / K) → False := by
  let C := 4 * N * l
  let U := 2 * N * F ^ 2
  let H' := 64 * N * l * F ^ 2
  let J := (H' * C * 3) * (32 * H)
  let S := 16 * H * J
  let D := 32 * S
  let V := 32 * C * J
  let E := l ^ 2 * V ^ 2 + l * D
  let K := D * (4 * U * E) + 32 * J + 1
  let m₀ := 16 * (J * (2 * N) + S * (F * N))
  have hl₀ : 0 < l := by omega
  have hn₀ : 0 < N := by omega
  have hf₀ : 0 < F := by omega
  have hh₀ : 0 < H := by omega
  have hH' : 0 < H' := by dsimp only [H']; positivity
  have hJ : 0 < J := by dsimp only [J, C]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hKJ : 32 * J < K := by dsimp only [K]; omega
  have hK : 0 < K := by omega
  refine ⟨J, D, K, H', m₀, hJ, hD, hK, hH', ?_⟩
  intro m w hm₀ hm₁ hm₂
  let r := w / J
  let t := w / S
  have hw₀ : J * (2 * N) + S * (F * N) ≤ w :=
    Nat.le_of_mul_le_mul_left (hm₀.trans hm₂) (by decide)
  have h2Nr : 2 * N ≤ r := (Nat.le_div_iff_mul_le hJ).mpr (by
    rw [Nat.mul_comm]
    exact (Nat.le_add_right _ _).trans hw₀)
  have hFN : F * N ≤ t := (Nat.le_div_iff_mul_le hS).mpr (by
    rw [Nat.mul_comm]
    exact (Nat.le_add_left _ _).trans hw₀)
  have hr₀ : 0 < r := by omega
  have ht₀ : 0 < t := (Nat.mul_pos hf₀ hn₀).trans_le hFN
  have hJr : J * r ≤ w := Nat.mul_div_le _ _
  have hSt : S * t ≤ w := Nat.mul_div_le _ _
  have hJw : J ≤ w := (by simpa only [mul_one] using Nat.mul_le_mul_left J (show 1 ≤ r from hr₀) : J ≤ J * r).trans hJr
  have hSw : S ≤ w := (by simpa only [mul_one] using Nat.mul_le_mul_left S (show 1 ≤ t from ht₀) : S ≤ S * t).trans hSt
  have hwr : w ≤ 2 * J * r := le_double_div hJ hJw
  have hwt : w ≤ 2 * S * t := le_double_div hS hSw
  have hmDt : m ≤ D * t := hm₂.trans (calc
    _ ≤ 16 * (2 * S * t) := Nat.mul_le_mul_left _ hwt
    _ = D * t := by dsimp only [D]; ring)
  have hmJr : m ≤ (32 * J) * r := hm₂.trans (calc
    _ ≤ 16 * (2 * J * r) := Nat.mul_le_mul_left _ hwr
    _ = (32 * J) * r := by ring)
  have hrt : r ≤ (32 * H) * t := Nat.le_of_mul_le_mul_left (hJr.trans (hwt.trans_eq (by
    dsimp only [S]; ring))) hJ
  have hbudget : H' * (4 * N * l * (3 * r)) ≤ J * t := calc
    _ = (H' * C * 3) * r := by dsimp only [C]; ring
    _ ≤ (H' * C * 3) * ((32 * H) * t) := Nat.mul_le_mul_left _ hrt
    _ = J * t := by dsimp only [J]; ring
  refine ⟨r, t, hr₀, ht₀, hJr, hwr, h2Nr, Nat.div_le_of_le_mul hmDt, ?_, ?_, hbudget, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hK).mpr
    exact hmJr.trans_lt (by simpa only [Nat.mul_comm r K] using Nat.mul_lt_mul_of_pos_right hKJ hr₀)
  · calc
      H * (16 * J * t) = S * t := by dsimp only [S]; ring
      _ ≤ w := hSt
      _ ≤ m := by omega
  intro a b e v h ha hb hbt hht hvr hmain he
  have hbN : N ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ hf₀
    exact hFN.trans hb
  have hbDiv : b ≤ 2 * N * (b / N) := le_double_div hn₀ hbN
  have hV : v ≤ V := Nat.le_of_mul_le_mul_right (hvr.trans (calc
    _ ≤ C * ((32 * J) * r) := Nat.mul_le_mul_left _ hmJr
    _ = V * r := by dsimp only [V]; ring)) hr₀
  -- The two color counts force a quadratic lower bound.
  have hlower : t * t ≤ U * (a * (b / N)) := calc
    _ ≤ (F * a) * (F * b) := Nat.mul_le_mul ha hb
    _ ≤ (F * a) * (F * (2 * N * (b / N))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbDiv)
    _ = _ := by dsimp only [U]; ring
  have he₁ : e ≤ l * t * V * V * (m / K) := he.trans <|
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hbt) hV) hV)
  have hcost : a * (b / N) ≤ E * t * (m / K) + 4 * l * t * h := calc
    _ ≤ l * e + l * m * (m / K) + 4 * l * t * h := hmain
    _ ≤ l * (l * t * V * V * (m / K)) + l * (D * t) * (m / K) + 4 * l * t * h :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ he₁)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmDt))) _
    _ = _ := by dsimp only [E]; ring
  -- The two groups of losses each consume at most a quarter of that bound.
  have hKmain : D * (4 * U * E) ≤ K := by dsimp only [K]; omega
  have hsmall : (4 * U * E) * (m / K) ≤ t := Nat.le_of_mul_le_mul_left (calc
    _ = (D * (4 * U * E)) * (m / K) := by ring
    _ ≤ K * (m / K) := Nat.mul_le_mul_right _ hKmain
    _ ≤ m := Nat.mul_div_le _ _
    _ ≤ _ := hmDt) hD
  have hsmall' : (4 * U * (4 * l)) * h ≤ t := calc
    _ ≤ H' * h := Nat.mul_le_mul_right _ (by
      have heq : H' = 2 * (4 * U * (4 * l)) := by dsimp only [H', U]; ring
      omega)
    _ ≤ t := hht
  have htotal : 4 * (t * t) ≤ t * t + t * t := calc
    _ ≤ 4 * (U * (a * (b / N))) := Nat.mul_le_mul_left _ hlower
    _ ≤ 4 * (U * (E * t * (m / K) + 4 * l * t * h)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcost)
    _ = (4 * U) * (E * t * (m / K) + 4 * l * t * h) := by ring
    _ = ((4 * U * E) * (m / K)) * t + ((4 * U * (4 * l)) * h) * t := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hsmall) (Nat.mul_le_mul_right _ hsmall')
  have hpos : 0 < t * t := Nat.mul_pos ht₀ ht₀
  omega

end BLBC
