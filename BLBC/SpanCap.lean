import BLBC.Window

namespace BLBC

/-- The number of entries in the closed coordinate strip `[-R, R]`. -/
noncomputable def StripCount (D : Finset ℕ) (f : ℕ → ℝ) (R : ℝ) : ℕ :=
  (D.filter (fun i => |f i| ≤ R)).card

private theorem strip_count_parts (D : Finset ℕ) (f : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (D.filter (fun i => f i < -R)).card + StripCount D f R =
      (D.filter (fun i => f i ≤ R)).card := by
  let U := D.filter (fun i => f i ≤ R)
  have hleft : U.filter (fun i => f i < -R) = D.filter (fun i => f i < -R) := by
    ext i
    simp only [U, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
  have hstrip : U.filter (fun i => ¬ f i < -R) = D.filter (fun i => |f i| ≤ R) := by
    ext i
    simp only [U, Finset.mem_filter, not_lt, abs_le]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  simpa only [hleft, hstrip, StripCount, U] using
    Finset.filter_card_add_filter_neg_card_eq_card (s := U) (fun i => f i < -R)

/-- Given comparison in a finite rank window and a bounded central strip,
a fixed larger strip has a uniform count bound if both tails are sufficiently long. -/
theorem span_cap {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hK : 1 ≤ K) (M : ℕ) (F : ℝ) :
    ∃ B : ℕ, ∀ (D : Finset ℕ) (f : ℕ → ℝ) (u : ℤ → ℝ), Ranked D f u →
      Rank.WindowComparison u K m 1 D.card →
      m + 1 ≤ StripCount D f 1 → StripCount D f 1 ≤ M →
      B ≤ (D.filter (fun i => f i < -1)).card → B ≤ (D.filter (fun i => 1 < f i)).card →
      StripCount D f F ≤ B := by
  by_cases hF : 0 ≤ F
  swap
  · refine ⟨0, fun D f _ _ _ _ _ _ _ => ?_⟩
    unfold StripCount
    rw [Finset.filter_eq_empty_iff.mpr (fun i _ h => hF ((abs_nonneg (f i)).trans h))]
    exact le_rfl
  let s : ℕ := M + 1
  let ε : ℝ := 2 / (((s : ℝ) + 1) * K ^ (s + 1))
  let δ : ℝ := ε / K
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hε : 0 < ε := by unfold ε; positivity
  have hδ : 0 < δ := div_pos hε hKpos
  have hδε : δ ≤ ε := div_le_self hε.le hK
  have hfactor : (1 : ℝ) < 1 + 1 / K := lt_add_of_pos_right _ (one_div_pos.mpr hKpos)
  obtain ⟨steps, hgrowth⟩ := pow_unbounded_of_one_lt ((F + 1) / δ) hfactor
  have hbig : F + 1 < (1 + 1 / K) ^ steps * δ := (div_lt_iff₀ hδ).mp hgrowth
  let B : ℕ := (s + 3) * m + 3 * (2 ^ steps * m)
  let q : ℤ := (2 : ℤ) ^ steps * m
  have hBgrid : (s : ℤ) * m + 3 * (m : ℤ) ≤ (B : ℤ) := by
    have h : (s + 3) * m ≤ B := Nat.le_add_right _ _
    rw [add_mul] at h
    exact_mod_cast h
  have hBpower : 3 * q ≤ (B : ℤ) := by
    have h : 3 * (2 ^ steps * m) ≤ B := Nat.le_add_left _ _
    dsimp only [q]
    exact_mod_cast h
  have hmpos : 1 ≤ (m : ℤ) := by exact_mod_cast hm
  have hmnonneg : 0 ≤ (m : ℤ) := by positivity
  have hgridLen : (s : ℤ) ≤ (s : ℤ) * m := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmpos (Nat.cast_nonneg s)
  have hqpos : 0 < q := mul_pos (pow_pos (by decide) _) (by omega)
  refine ⟨B, ?_⟩
  intro D f u hr hc hcenterMin hcenterMax htailL htailR
  let a : ℤ := (D.filter (fun i => f i < -1)).card
  let b : ℤ := (D.filter (fun i => f i ≤ 1)).card
  let n : ℤ := D.card
  let i : ℤ := a + 1
  have hcenter : a + (StripCount D f 1 : ℤ) = b := by
    dsimp only [a, b]
    exact_mod_cast strip_count_parts D f (R := 1) zero_le_one
  have hsplit := Finset.filter_card_add_filter_neg_card_eq_card (s := D) (fun j => f j ≤ 1)
  simp only [not_le] at hsplit
  have hleft : (B : ℤ) ≤ a := by dsimp only [a]; exact_mod_cast htailL
  have hright : b + (B : ℤ) ≤ n := by dsimp only [b, n]; omega
  have hi : 1 ≤ i := by dsimp only [i, a]; omega
  have hib : i ≤ b := by dsimp only [i]; omega
  have hin : i ≤ n := by omega
  have hilow : -1 ≤ u i := by
    apply le_of_not_gt
    intro h
    have hbad : i ≤ a := (hr.ltcut i hi hin (-1)).mp h
    dsimp only [i] at hbad
    omega
  have hihigh : u i ≤ 1 := (hr.lecut i hi hin 1).mpr hib
  have hgridRight : i + (s : ℤ) * m ≤ n := by omega
  have hgridRight' : b < i + (s : ℤ) * m := by dsimp only [i, s] at *; omega
  have hstart : u (i - m) < -1 :=
    (hr.ltcut (i - m) (by dsimp only [i]; omega) (by omega) (-1)).mpr
      (by dsimp only [i]; omega)
  have hend : 1 < u (i + (s : ℤ) * m) := by
    apply lt_of_not_ge
    intro h
    exact (not_le_of_gt hgridRight') ((hr.lecut _ (by omega) hgridRight 1).mp h)
  have hwide : 2 ≤ Rank.span u (i - m) (((s : ℤ) + 1) * m) := by
    unfold Rank.span
    rw [show i - (m : ℤ) + ((s : ℤ) + 1) * m = i + (s : ℤ) * m by ring]
    linarith
  have hgrid (j : ℕ) (hj : j < s) : Rank.ComparableAt u K (i - m + (j : ℤ) * m) m := by
    have hjnonneg : 0 ≤ (j : ℤ) * m := mul_nonneg (Nat.cast_nonneg _) hmnonneg
    have hjle : (j : ℤ) * m ≤ (s : ℤ) * m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hmnonneg
    exact hc _ _ le_rfl (by dsimp only [i]; omega) (by omega)
  have hs : 0 < s := by omega
  have hanchor : ε ≤ Rank.span u i m :=
    Rank.grid_anchor_lower_bound hr.mono hK hmnonneg hs hgrid hwide
  have hprev : Rank.span u i m ≤ K * Rank.span u (i - m) m := by
    simpa only [Nat.cast_zero, zero_mul, add_zero, sub_add_cancel] using (hgrid 0 hs).2
  have hanchorL : δ ≤ Rank.span u (i - m) m :=
    (div_le_iff₀ hKpos).mpr (by simpa only [mul_comm] using hanchor.trans hprev)
  have hqbound (j : ℕ) (hj : j < steps) : (2 : ℤ) ^ j * m ≤ q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hj.le) hmnonneg
  have hmarginL : 1 ≤ i - 3 * q := by dsimp only [i]; omega
  have hmarginR : i + 3 * q ≤ n := by omega
  have hdoubleL := Rank.left_doubling_iterate hKpos (i := i) (steps := steps) hmnonneg le_rfl hc
    (fun j hj => have hqj := hqbound j hj; ⟨by omega, by omega⟩)
  have hdoubleR := Rank.right_doubling_iterate hKpos (i := i) (steps := steps) hmnonneg le_rfl hc
    (fun j hj => have hqj := hqbound j hj; ⟨by omega, by omega⟩)
  have hgrowthL : F + 1 < Rank.span u (i - q) q := hbig.trans_le <|
    (mul_le_mul_of_nonneg_left hanchorL (by positivity)).trans hdoubleL
  have hgrowthR : F + 1 < Rank.span u i q := hbig.trans_le <|
    (mul_le_mul_of_nonneg_left (hδε.trans hanchor) (by positivity)).trans hdoubleR
  have hfarL : u (i - q) < -F := by
    unfold Rank.span at hgrowthL
    rw [sub_add_cancel] at hgrowthL
    linarith
  have hfarR : F < u (i + q) := by unfold Rank.span at hgrowthR; linarith
  have hcountL : i - q ≤ ((D.filter (fun j => f j < -F)).card : ℤ) :=
    (hr.ltcut _ (by omega) (by omega) (-F)).mp hfarL
  have hcountR : ((D.filter (fun j => f j ≤ F)).card : ℤ) < i + q :=
    lt_of_not_ge fun h => (not_le_of_gt hfarR) ((hr.lecut _ (by omega) (by omega) F).mpr h)
  have hparts := strip_count_parts D f hF
  omega

end BLBC
