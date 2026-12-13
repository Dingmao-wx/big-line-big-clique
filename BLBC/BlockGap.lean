import BLBC.CloudRank

namespace BLBC
open scoped BigOperators

/-- A block with total span at least `q * g` has a consecutive gap of
size at least `g`. -/
private theorem exists_consecutive_gap {u : ℤ → ℝ} (a : ℤ) {q : ℕ} (hq : 0 < q)
    {g : ℝ} (hspan : (q : ℝ) * g ≤ u (a + q) - u a) :
    ∃ k : ℕ, k < q ∧ g ≤ u (a + ((k + 1 : ℕ) : ℤ)) - u (a + k) := by
  by_contra! h
  have hlt : (∑ k ∈ Finset.range q, (u (a + ((k + 1 : ℕ) : ℤ)) - u (a + k))) <
      ∑ _k ∈ Finset.range q, g :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hq⟩ (fun k hk => h k (Finset.mem_range.mp hk))
  rw [Finset.sum_range_sub (fun k : ℕ => u (a + k)), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_zero, add_zero] at hlt
  exact (not_lt_of_ge hspan) hlt

/-- Two separated coordinate tails force an interior anchor with a positive
span in both directions. The anchor leaves at least `T` ranks outside the
two spans on each side. -/
theorem block_gap {m L T : ℕ} {K c d : ℝ} {D : Cloud} {y : Point → ℝ} {u : ℤ → ℝ}
    (hm : 1 ≤ m) (hK : 1 ≤ K) (hcd : c < d) (hn : D.card ≤ L)
    (hr : Listed D y u) (hc : Rank.WindowComparison u K m 1 D.card)
    (hl : T + 3*m + 2 ≤ (D.filter fun p => y p ≤ c).card)
    (hh : T + 3*m + 2 ≤ (D.filter fun p => d ≤ y p).card) :
    ∃ j : ℤ, (T : ℤ) + 1 ≤ j - m ∧ j + m + T ≤ (D.card : ℤ) ∧
      (d - c) / ((L : ℝ) * K) ≤ u j - u (j - m) ∧
      (d - c) / ((L : ℝ) * K) ≤ u (j + m) - u j := by
  let n : ℤ := D.card
  let a : ℤ := (T : ℤ) + 3 * (m : ℤ) + 2
  let b : ℤ := n - (T : ℤ) - 3 * (m : ℤ) - 1
  have hm' : 1 ≤ (m : ℤ) := by exact_mod_cast hm
  have hLbound : n ≤ (L : ℤ) := by dsimp only [n]; exact_mod_cast hn
  have hleft : a ≤ ((D.filter fun p => y p ≤ c).card : ℤ) := by
    dsimp only [a]
    exact_mod_cast hl
  have hright : a ≤ ((D.filter fun p => d ≤ y p).card : ℤ) := by
    dsimp only [a]
    exact_mod_cast hh
  have hrightSize : ((D.filter fun p => d ≤ y p).card : ℤ) ≤ n := by
    dsimp only [n]
    exact_mod_cast Finset.card_filter_le D (fun p => d ≤ y p)
  have ha : 1 ≤ a := by dsimp only [a]; omega
  have han : a ≤ n := hright.trans hrightSize
  have hb : 1 ≤ b := by dsimp only [a, b] at *; omega
  have hbn : b ≤ n := by dsimp only [b]; omega
  have hca : u a ≤ c := (hr.lecut a ha han c).mpr hleft
  have hdb : d ≤ u b := by
    apply le_of_not_gt
    intro h
    have hbad := (hr.ltcut b hb hbn d).mp h
    have hparts := Finset.filter_card_add_filter_neg_card_eq_card (s := D) (fun p => y p < d)
    simp only [not_lt] at hparts
    dsimp only [a, b, n] at *
    omega
  have hab : a < b := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hcd) (hdb.trans ((hr.mono h).trans hca))
  let q := (b - a).toNat
  have hq : (q : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hqpos : 0 < q := by omega
  have hqL : q ≤ L := by omega
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (hqpos.trans_le hqL)
  let g : ℝ := (d - c) / L
  have hg : 0 < g := div_pos (sub_pos.mpr hcd) hLpos
  have hspan : (q : ℝ) * g ≤ u (a + q) - u a := calc
    _ ≤ (L : ℝ) * g := mul_le_mul_of_nonneg_right (by exact_mod_cast hqL) hg.le
    _ = d - c := by dsimp only [g]; rw [mul_comm, div_mul_cancel₀ _ hLpos.ne']
    _ ≤ _ := by rw [hq, show a + (b - a) = b by omega]; exact sub_le_sub hdb hca
  obtain ⟨k, hk, hgap⟩ := exists_consecutive_gap a hqpos hspan
  let j : ℤ := a + ((k + 1 : ℕ) : ℤ)
  have haj : a + 1 ≤ j := by dsimp only [j]; omega
  have hjb : j ≤ b := by dsimp only [j]; omega
  have hjprev : j - (m : ℤ) ≤ a + (k : ℤ) := by dsimp only [j]; omega
  have hspanLeft : g ≤ u j - u (j - m) :=
    hgap.trans (sub_le_sub_left (hr.mono hjprev) _)
  have hcomp := (hc (j - m) m le_rfl (by dsimp only [a] at haj; omega)
    (by dsimp only [b] at hjb; omega)).1
  have hspanRight : (u j - u (j - m)) / K ≤ u (j + m) - u j := by
    simpa only [Rank.span, sub_add_cancel] using hcomp
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hdiv : (d - c) / ((L : ℝ) * K) = g / K := (div_div _ _ _).symm
  refine ⟨j, by dsimp only [a] at haj; omega, by dsimp only [b] at hjb; omega, ?_, ?_⟩
  · rw [hdiv]
    exact (div_le_self hg.le hK).trans hspanLeft
  · rw [hdiv]
    exact (div_le_div_of_nonneg_right hspanLeft hKpos.le).trans hspanRight

end BLBC
