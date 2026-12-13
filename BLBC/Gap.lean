import BLBC.Rank
import Mathlib.Data.Real.Archimedean

namespace BLBC.Rank

/-- If `steps` doublings grow a span by a factor greater than `A`, a gap
that is at least `1 / A` of the window width cannot have both rank margins. -/
theorem window_gap_near_boundary_of_growth {u : ℤ → ℝ} {K A : ℝ}
    {m₀ first last i : ℤ} {steps : ℕ}
    (hm₀ : 1 ≤ m₀) (hK : 0 < K) (hgrowth : A < (1 + 1 / K) ^ steps)
    (hu : Monotone u) (hcomp : WindowComparison u K m₀ first last)
    (hgap : 0 < span u i 1) (hwide : u last - u first ≤ A * span u i 1) :
    i - first < (2 : ℤ) ^ steps * m₀ ∨ last - i < 3 * ((2 : ℤ) ^ steps * m₀) := by
  by_contra! h
  let q : ℤ := (2 : ℤ) ^ steps * m₀
  obtain ⟨hleft, hright⟩ := h
  change q ≤ i - first at hleft
  change 3 * q ≤ last - i at hright
  have hmnonneg : 0 ≤ m₀ := by omega
  have hqnonneg : 0 ≤ q := mul_nonneg (pow_nonneg (by decide) _) hmnonneg
  have hmargins (j : ℕ) (hj : j < steps) :
      first ≤ i - (2 : ℤ) ^ j * m₀ ∧ i + 3 * ((2 : ℤ) ^ j * m₀) ≤ last := by
    have hlength : (2 : ℤ) ^ j * m₀ ≤ q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hj.le) hmnonneg
    omega
  have hfirst : first ≤ i := by omega
  have hlast : i + q ≤ last := by omega
  have hseed : span u i 1 ≤ span u i m₀ :=
    sub_le_sub_right (hu (by omega)) _
  have hdoubling := right_doubling_iterate hK hmnonneg le_rfl hcomp hmargins
  have hfactor : 0 ≤ (1 + 1 / K) ^ steps := by positivity
  have hcontradiction : A * span u i 1 < A * span u i 1 := calc
    A * span u i 1 < (1 + 1 / K) ^ steps * span u i 1 :=
      mul_lt_mul_of_pos_right hgrowth hgap
    _ ≤ (1 + 1 / K) ^ steps * span u i m₀ := mul_le_mul_of_nonneg_left hseed hfactor
    _ ≤ span u i q := hdoubling
    _ ≤ u last - u first := sub_le_sub (hu hlast) (hu hfirst)
    _ ≤ A * span u i 1 := hwide
  exact (lt_irrefl _) hcontradiction

/-- With fixed comparison constants, any gap at least `1 / A` of the window
width lies within a bounded number of ranks of a window endpoint. -/
theorem window_gap_near_boundary {K A : ℝ} {m₀ : ℤ} (hm₀ : 1 ≤ m₀) (hK : 1 ≤ K) :
    ∃ M : ℕ, ∀ (u : ℤ → ℝ) (first last i : ℤ), Monotone u →
      WindowComparison u K m₀ first last → 0 < span u i 1 →
      u last - u first ≤ A * span u i 1 → i - first ≤ (M : ℤ) ∨ last - i ≤ (M : ℤ) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hfactor : (1 : ℝ) < 1 + 1 / K := lt_add_of_pos_right _ (one_div_pos.mpr hKpos)
  obtain ⟨steps, hgrowth⟩ := pow_unbounded_of_one_lt A hfactor
  let M : ℕ := 3 * 2 ^ steps * m₀.toNat
  refine ⟨M, fun u first last i hu hcomp hgap hwide => ?_⟩
  have hM : (M : ℤ) = 3 * ((2 : ℤ) ^ steps * m₀) := by
    dsimp [M]
    push_cast
    rw [Int.toNat_of_nonneg (show 0 ≤ m₀ by omega), mul_assoc]
  have hq : 0 ≤ (2 : ℤ) ^ steps * m₀ := mul_nonneg (pow_nonneg (by decide) _) (by omega)
  rw [hM]
  rcases window_gap_near_boundary_of_growth hm₀ hKpos hgrowth hu hcomp hgap hwide with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h.le

end BLBC.Rank
