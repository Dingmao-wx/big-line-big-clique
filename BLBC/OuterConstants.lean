import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BLBC

/-- One choice of sampling constants works uniformly for all clouds
satisfying the size, degree, and loss estimates. -/
theorem outer_constants {l N F : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ N) (hf : 1 ≤ F) :
    ∃ s R K : ℕ, 1 ≤ s ∧ 8 ≤ R ∧ 2 ≤ K ∧
      ∀ m w u L a b e : ℕ, 1 ≤ u → w = R * s * u → m ≤ 16 * w → K * L ≤ u →
        2 * F * N ≤ u → w ≤ F * a → u ≤ F * b → b ≤ u →
        a * (b / N) ≤ l * e + l * b * (8 * s * u) + l * m * L →
        0 < e ∧ 8 * (m + 2 * s * (l * u)) * m ≤ s^2 * e := by
  let C := 2 * N * F^2 * l
  let R := 32 * C
  let K := 64 * C
  let s := 128 * (16 * R + 2 * l) * (2 * C)
  have hCpos : 0 < C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hn) (pow_pos hf 2)) hl
  have hRpos : 0 < R := by unfold R; positivity
  have hspos : 0 < s := by unfold s; positivity
  refine ⟨s, R, K, hspos, by unfold R; omega, by unfold K; omega, ?_⟩
  intro m w u L a b e hu hw hm hKL huN hwa hub hbu hcount
  have hfb : F * (2 * N) ≤ F * b := by
    rw [show F * (2 * N) = 2 * F * N by ring]
    exact huN.trans hub
  have hbN' : 2 * N ≤ b := Nat.le_of_mul_le_mul_left hfb hf
  have hbN : N ≤ b := by omega
  have hq : 1 ≤ b / N := (Nat.le_div_iff_mul_le hn).mpr (by simpa only [one_mul] using hbN)
  have hqmul : N ≤ N * (b / N) := by simpa only [mul_one] using Nat.mul_le_mul_left N hq
  have hbquot : b ≤ 2 * N * (b / N) := by
    have hdiv := Nat.mod_add_div b N
    have hmod := Nat.mod_lt b hn
    rw [show 2 * N * (b / N) = N * (b / N) + N * (b / N) by ring]
    omega
  have hbudget : w * u ≤ C * e + C * b * (8 * s * u) + C * m * L := calc
    _ ≤ (F * a) * (F * b) := Nat.mul_le_mul hwa hub
    _ = F^2 * (a * b) := by ring
    _ ≤ F^2 * (a * (2 * N * (b / N))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbquot)
    _ = (2 * N * F^2) * (a * (b / N)) := by ring
    _ ≤ (2 * N * F^2) * (l * e + l * b * (8 * s * u) + l * m * L) :=
      Nat.mul_le_mul_left _ hcount
    _ = _ := by unfold C; ring
  have herror₁ : 4 * (C * b * (8 * s * u)) ≤ w * u := calc
    _ ≤ 4 * (C * u * (8 * s * u)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbu))
    _ = _ := by rw [hw]; unfold R; ring
  have herror₂ : 4 * (C * m * L) ≤ w * u := calc
    _ ≤ 4 * (C * (16 * w) * L) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
    _ = w * (K * L) := by unfold K; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hKL
  have hedges : w * u ≤ (2 * C) * e := by
    rw [show (2 * C) * e = 2 * (C * e) by ring]
    omega
  have hwpos : 0 < w := by rw [hw]; exact Nat.mul_pos (Nat.mul_pos hRpos hspos) hu
  refine ⟨?_, ?_⟩
  · by_contra! hen
    have hezero : e = 0 := by omega
    rw [hezero, Nat.mul_zero] at hedges
    exact (not_le_of_gt (Nat.mul_pos hwpos hu)) hedges
  · have hm' : m + 2 * s * (l * u) ≤ (16 * R + 2 * l) * s * u := calc
      _ ≤ 16 * w + 2 * s * (l * u) := Nat.add_le_add_right hm _
      _ = _ := by rw [hw]; ring
    calc
      _ ≤ 8 * ((16 * R + 2 * l) * s * u) * (16 * w) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hm') hm
      _ = (128 * (16 * R + 2 * l)) * s * (w * u) := by ring
      _ ≤ (128 * (16 * R + 2 * l)) * s * ((2 * C) * e) := Nat.mul_le_mul_left _ hedges
      _ = s^2 * e := by unfold s; ring

end BLBC
