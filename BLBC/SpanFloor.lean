import BLBC.Window

noncomputable section

open Finset

namespace BLBC

private theorem card_abs_cut (D : Finset ℕ) (f : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (D.filter (fun i => f i < -r)).card + (D.filter (fun i => |f i| ≤ r)).card =
      (D.filter (fun i => f i ≤ r)).card := by
  let U := D.filter (fun i => f i ≤ r)
  have hbelow : U.filter (fun i => f i < -r) = D.filter (fun i => f i < -r) := by
    ext i
    simp only [U, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans (by linarith)⟩, h.2⟩⟩
  have habove : U.filter (fun i => ¬ f i < -r) = D.filter (fun i => |f i| ≤ r) := by
    ext i
    simp only [U, mem_filter, not_lt, abs_le]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [← hbelow, ← habove]
  exact filter_card_add_filter_neg_card_eq_card (s := U) (fun i => f i < -r)

/-- A uniformly bounded number of indices in the unit interval forces a positive
lower scale below which at most m indices fit near zero. -/
theorem span_floor {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hK : 1 ≤ K) (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Finset ℕ) (f : ℕ → ℝ) (u : ℤ → ℝ),
      Ranked D f u → Rank.WindowComparison u K m 1 D.card →
      (D.filter (fun i => |f i| ≤ 1)).card ≤ M →
      4 * m + M + 10 ≤ (D.filter (fun i => f i < -1)).card →
      4 * m + M + 10 ≤ (D.filter (fun i => 1 < f i)).card →
      (D.filter (fun i => |f i| ≤ δ)).card ≤ m := by
  let steps := M / m
  have hm₀ : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hstepBound : (steps : ℤ) * (m : ℤ) ≤ M := by
    exact_mod_cast Nat.div_mul_le_self M m
  have hreach : (M : ℤ) ≤ ((steps : ℤ) + 1) * (m : ℤ) := by
    rw [add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add hm).le
  let C := ((steps : ℝ) + 1) * K ^ steps
  have hC : 0 < C := by
    have hKpos := zero_lt_one.trans_le hK
    dsimp [C]
    positivity
  let δ := 1 / (1 + 2 * C)
  have hden : 0 < 1 + 2 * C := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hden
  have hδle : δ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hδeq : δ + C * (2 * δ) = 1 := by
    have h := div_mul_cancel₀ (1 : ℝ) hden.ne'
    change δ * (1 + 2 * C) = 1 at h
    nlinarith only [h]
  refine ⟨δ, hδ, ?_⟩
  intro D f u hu hcomp hunit hleft hright
  by_contra! hsmall
  let L := D.filter (fun i => f i < -δ)
  let lo : ℤ := (L.card : ℤ) + 1
  let U := D.filter (fun i => f i ≤ 1)
  have hLleft : (D.filter fun i => f i < -1).card ≤ L.card := by
    apply card_le_card
    intro i hi
    obtain ⟨hiD, hil⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiD, hil.trans_le (neg_le_neg hδle)⟩
  have hLU : L.card ≤ U.card := by
    apply card_le_card
    intro i hi
    obtain ⟨hiD, hil⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiD, hil.le.trans (by linarith)⟩
  have hparts := filter_card_add_filter_neg_card_eq_card (s := D) (fun i => f i ≤ 1)
  simp only [not_le] at hparts
  change U.card + (D.filter fun i => 1 < f i).card = D.card at hparts
  have hbefore : 1 ≤ lo - (m : ℤ) := by dsimp [lo]; omega
  have hafter : lo + (M : ℤ) + 2 * (m : ℤ) ≤ (D.card : ℤ) := by dsimp [lo]; omega
  have hlo : 1 ≤ lo := by omega
  have hLoD : lo ≤ (D.card : ℤ) := by omega
  have hLow : -δ ≤ u lo := by
    apply le_of_not_gt
    intro h
    have hx := (hu.ltcut lo hlo hLoD (-δ)).mp h
    change lo ≤ (L.card : ℤ) at hx
    omega
  have hsmallParts := card_abs_cut D f hδ.le
  change L.card + (D.filter fun i => |f i| ≤ δ).card =
    (D.filter fun i => f i ≤ δ).card at hsmallParts
  have hseed : lo + (m : ℤ) ≤ ((D.filter (fun i => f i ≤ δ)).card : ℤ) := by
    dsimp [lo]
    omega
  have hseedD : lo + (m : ℤ) ≤ (D.card : ℤ) :=
    hseed.trans (by exact_mod_cast card_le_card (filter_subset (fun i => f i ≤ δ) D))
  have hHigh : u (lo + m) ≤ δ := (hu.lecut _ (by omega) hseedD δ).mpr hseed
  have hStart : u lo ≤ δ := (hu.mono (by omega)).trans hHigh
  have hSeedSpan : Rank.span u lo m ≤ 2 * δ := by
    unfold Rank.span
    linarith only [hLow, hHigh]
  have hgrid : ∀ j : ℕ, j < steps → Rank.ComparableAt u K (lo + (j : ℤ) * m) m := by
    intro j hj
    apply hcomp _ _ le_rfl
    · have hnonneg : 0 ≤ (j : ℤ) * (m : ℤ) := by positivity
      omega
    · have hjstep : (j : ℤ) + 1 ≤ (steps : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_right hjstep hm₀
      rw [add_mul, one_mul] at hmul
      omega
  have hspan : Rank.span u lo (((steps : ℤ) + 1) * m) ≤ C * (2 * δ) := calc
    _ ≤ C * Rank.span u lo m := by
      simpa only [C, mul_assoc] using (Rank.grid_upper_bounds hu.mono hK hm₀ hgrid).2
    _ ≤ _ := mul_le_mul_of_nonneg_left hSeedSpan hC.le
  have hend : u (lo + (M : ℤ)) ≤ 1 := calc
    _ ≤ u (lo + ((steps : ℤ) + 1) * m) := hu.mono (by omega)
    _ = u lo + Rank.span u lo (((steps : ℤ) + 1) * m) := by unfold Rank.span; ring
    _ ≤ δ + C * (2 * δ) := add_le_add hStart hspan
    _ = 1 := hδeq
  have hEndCount := (hu.lecut (lo + (M : ℤ)) (by omega) (by omega) 1).mp hend
  have hunitParts := card_abs_cut D f (zero_le_one : (0 : ℝ) ≤ 1)
  change (D.filter (fun i => f i < -1)).card + (D.filter (fun i => |f i| ≤ 1)).card =
    U.card at hunitParts
  change lo + (M : ℤ) ≤ (U.card : ℤ) at hEndCount
  dsimp [lo] at hEndCount
  omega

end BLBC
