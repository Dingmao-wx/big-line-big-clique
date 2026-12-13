import BLBC.Reduction
import Mathlib.Tactic.LinearCombination

namespace BLBC

/-- A fixed positive fraction at each end of a bounded projection. -/
def SplitEnds (P : Cloud) (f : Point → ℝ) (δ : ℝ) : Prop :=
  (∀ p ∈ P, 0 < f p ∧ f p < 1) ∧
  P.card ≤ 5 * (P.filter fun p => f p ≤ δ).card ∧
  P.card ≤ 5 * (P.filter fun p => 1 - δ ≤ f p).card

def EndBound (k l : ℕ) : Prop :=
  ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ P : Cloud, Bad P k l → N ≤ P.card →
    ∀ f : Point → ℝ, AffCoord f → ¬ SplitEnds P f δ

def FifthBound (k l : ℕ) : Prop :=
  ∃ N : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ P : Cloud, Bad P k l → N ≤ P.card →
    ∀ f : Point → ℝ, AffCoord f → (∀ p ∈ P, 0 < f p) →
      ∀ a b : ℝ, 0 < a → P.card ≤ 5 * (P.filter fun p => f p ≤ a).card →
        P.card ≤ 5 * (P.filter fun p => b ≤ f p).card → b ≤ (K+1)*a

theorem rank_comparison_of_slab {P : Cloud} {k l N : ℕ} {K : ℝ} (hk : 1 ≤ K)
    (hb : Bad P k l) {f : Point → ℝ} (hf : AffCoord f) {u : ℤ → ℝ}
    (hr : Listed P f u)
    (hbnd : ∀ D : Cloud, Bad D k l → N ≤ D.card →
      ∀ g : Point → ℝ, AffCoord g → (∀ p ∈ D, 0 < g p) →
        ∀ a b : ℝ, 0 < a → D.card ≤ 5 * (D.filter fun p => g p ≤ a).card →
          D.card ≤ 5 * (D.filter fun p => b ≤ g p).card → b ≤ (K+1)*a)
    {i m : ℤ} (hm : (N : ℤ) ≤ m)
    (hi : 1 ≤ i-m) (hend : i+3*m ≤ P.card)
    (slab : ∀ a : ℤ, 1 ≤ a → a+3*m ≤ P.card → u a < u (a+3*m) →
      ∃ D : Cloud, ClosedIn D P ∧ m ≤ (D.card : ℤ) ∧
        (∀ p ∈ D, u a ≤ f p ∧ f p ≤ u (a+3*m)) ∧
        D.card ≤ 5 * (D.filter fun p => f p ≤ u (a+m)).card ∧
        D.card ≤ 5 * (D.filter fun p => u (a+2*m) ≤ f p).card) :
    Rank.ComparableAt u K i m := by
  have hk' : 0 < K := by linarith
  apply Rank.comparableAt_of_total_bounds hk'
  · unfold Rank.span
    by_cases hlt : u i < u (i+3*m)
    · obtain ⟨D, hc, hs, hh, hl, hu⟩ := slab i (by omega) hend hlt
      apply Rank.total_bound_of_positive_translations hk'
      intro ε hε
      apply hbnd D (hc.bad hb) (by omega) (fun p => f p - u i + ε)
      · intro x y a b hab
        dsimp only
        rw [hf x y a b hab]
        linear_combination (u i - ε)*hab
      · intro p hp
        linarith [(hh p hp).1]
      · linarith [hr.mono (show i ≤ i+m by omega)]
      · exact hl.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun p hp =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
            by linarith [(Finset.mem_filter.mp hp).2]⟩))
      · rw [show i+(m+m) = i+2*m by omega]
        apply hu.trans
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by
          linarith [(Finset.mem_filter.mp hp).2]⟩
    · have hle := hr.mono (show i+(m+m) ≤ i+3*m by omega)
      exact le_trans (by linarith : u (i+(m+m)) - u i ≤ 0)
        (mul_nonneg (by linarith) (sub_nonneg.mpr (hr.mono (by omega))))
  · unfold Rank.span
    rw [show i+m+m = i+(m+m) by omega]
    by_cases hlt : u (i-m) < u (i-m+3*m)
    · obtain ⟨D, hc, hs, hh, hl, hu⟩ := slab (i-m) hi (by omega) hlt
      rw [show i-m+m = i by omega] at hl
      rw [show i-m+2*m = i+m by omega] at hu
      rw [show i-m+3*m = i+(m+m) by omega] at hh
      apply Rank.total_bound_of_positive_translations hk'
      intro ε hε
      apply hbnd D (hc.bad hb) (by omega) (fun p => u (i+(m+m)) - f p + ε)
      · intro x y a b hab
        dsimp only
        rw [hf x y a b hab]
        linear_combination -(u (i+(m+m)) + ε)*hab
      · intro p hp
        linarith [(hh p hp).2]
      · linarith [hr.mono (show i+m ≤ i+(m+m) by omega)]
      · apply hu.trans
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by
          linarith [(Finset.mem_filter.mp hp).2]⟩
      · apply hl.trans
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by
          linarith [(Finset.mem_filter.mp hp).2]⟩
    · rw [show i-m+3*m = i+(m+m) by omega] at hlt
      have hle := hr.mono (show i-m ≤ i by omega)
      exact le_trans (by linarith : u (i+(m+m)) - u i ≤ 0)
        (mul_nonneg (by linarith) (sub_nonneg.mpr (hr.mono (by omega))))

end BLBC
