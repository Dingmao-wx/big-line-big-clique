import BLBC.CloudRank

namespace BLBC

private theorem grid_start_le {u : ℤ → ℝ} {K : ℝ} (hK : 0 < K) {a q : ℤ} {r : ℕ}
    (hcomp : ∀ j : ℕ, j < r → Rank.ComparableAt u K (a + (j : ℤ) * q) q) :
    Rank.span u a q ≤ K ^ r * Rank.span u (a + (r : ℤ) * q) q := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := (div_le_iff₀ hK).mp (hcomp r (Nat.lt_succ_self r)).1
    have hnext : a + ((r + 1 : ℕ) : ℤ) * q = (a + (r : ℤ) * q) + q := by
      push_cast
      ring
    calc
      _ ≤ K ^ r * Rank.span u (a + (r : ℤ) * q) q := ih (fun j hj => hcomp j (by omega))
      _ ≤ K ^ r * (K * Rank.span u (a + ((r + 1 : ℕ) : ℤ) * q) q) := by
        rw [hnext]
        exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hstep) (pow_nonneg hK.le _)
      _ = _ := by rw [pow_succ, mul_assoc]

/-- In the central part of the window, every interval of at least `n`
ranks captures a uniform positive fraction of the central span. -/
theorem central_gap {K : ℝ} (hK : 1 ≤ K) (s : ℕ) (hs : 4 ≤ s) :
    ∃ d : ℝ, 0 < d ∧ ∀ (u : ℤ → ℝ) (m n : ℕ), 1 ≤ n → m ≤ n → Monotone u →
      Rank.WindowComparison u K m 1 (6 * (s : ℤ) * n) → ∀ i j : ℤ,
        (s : ℤ) * n ≤ i → i + n ≤ j → j ≤ 5 * (s : ℤ) * n →
        d * (u (5 * (s : ℤ) * n) - u ((s : ℤ) * n)) ≤ u j - u i := by
  let r : ℕ := 4 * s
  let den : ℝ := ((r : ℝ) + 1) * (K ^ r * K ^ r)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hden : 0 < den := by unfold den; positivity
  refine ⟨1 / den, one_div_pos.mpr hden, ?_⟩
  intro u m n hn hm hu hc i j hi hij hj
  let q : ℤ := n
  let S : ℤ := (s : ℤ) * q
  have hq : 1 ≤ q := by dsimp only [q]; exact_mod_cast hn
  have hqpos : 0 < q := by omega
  have hmq : (m : ℤ) ≤ q := by dsimp only [q]; exact_mod_cast hm
  have hS : 4 * q ≤ S := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hqpos.le
  have hr : (r : ℤ) * q = 4 * S := by dsimp only [r, S]; push_cast; ring
  have hlast : 6 * (s : ℤ) * n = 6 * S := by dsimp only [S, q]; ring
  have hright : 5 * (s : ℤ) * n = 5 * S := by dsimp only [S, q]; ring
  rw [hlast] at hc
  rw [hright] at hj ⊢
  change S ≤ i at hi
  change i + q ≤ j at hij
  let a := S + (i - S) % q - q
  have hrem := Int.emod_nonneg (i - S) hqpos.ne'
  have hremlt := Int.emod_lt_of_pos (i - S) hqpos
  have haL : S - q ≤ a := by dsimp only [a]; omega
  have haR : a ≤ S := by dsimp only [a]; omega
  have hleftGrid : 1 ≤ a - q := by omega
  have hrightGrid : a + (r : ℤ) * q + 2 * q ≤ 6 * S := by omega
  have hcmp (t : ℕ) (ht : t < r) : Rank.ComparableAt u K (a + (t : ℤ) * q) q := by
    have htpos : 0 ≤ (t : ℤ) * q := mul_nonneg (Nat.cast_nonneg _) hqpos.le
    have htend : (t : ℤ) * q + q ≤ (r : ℤ) * q := by
      rw [show (t : ℤ) * q + q = ((t : ℤ) + 1) * q by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt ht) hqpos.le
    exact hc _ _ hmq (by omega) (by omega)
  let left := ((i - S) / q + 1).toNat
  have hleftCast : (left : ℤ) = (i - S) / q + 1 :=
    Int.toNat_of_nonneg (by have := Int.ediv_nonneg (show 0 ≤ i - S by omega) hqpos.le; omega)
  have hindex : a + (left : ℤ) * q = i := by
    have hdiv := Int.emod_add_ediv (i - S) q
    rw [hleftCast, add_mul, one_mul, mul_comm ((i - S) / q) q]
    dsimp only [a]
    omega
  have hleftr : left ≤ r := by
    have hmul : (left : ℤ) * q ≤ (r : ℤ) * q := by omega
    exact_mod_cast Int.le_of_mul_le_mul_right hmul hqpos
  have hback := grid_start_le hKpos (a := a) (q := q) (r := left)
    (fun t ht => hcmp t (ht.trans_le hleftr))
  rw [hindex] at hback
  have hspanStart : Rank.span u a q ≤ K ^ r * Rank.span u i q := hback.trans <|
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hleftr) (Rank.span_nonneg hu i hqpos.le)
  have hwide : u (5 * S) - u S ≤ den * Rank.span u i q := calc
    _ ≤ Rank.span u a (((r : ℤ) + 1) * q) := by
      unfold Rank.span
      rw [add_mul, one_mul]
      exact sub_le_sub (hu (by omega)) (hu haR)
    _ ≤ ((r : ℝ) + 1) * (K ^ r * Rank.span u a q) :=
      (Rank.grid_upper_bounds hu hK hqpos.le hcmp).2
    _ ≤ ((r : ℝ) + 1) * (K ^ r * (K ^ r * Rank.span u i q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hspanStart (by positivity)) (by positivity)
    _ = _ := by unfold den; ring
  change (1 / den) * (u (5 * S) - u S) ≤ u j - u i
  have hcentral : (u (5 * S) - u S) / den ≤ Rank.span u i q :=
    (div_le_iff₀ hden).mpr (by simpa only [mul_comm] using hwide)
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  exact hcentral.trans (sub_le_sub_right (hu hij) _)

end BLBC
