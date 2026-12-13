import BLBC.Triples

noncomputable section

open Finset

namespace BLBC

/-- Triples with a fixed role in A and two ranks at distance at most n
have at most one fiber of size ℓ - 3 per point and rank difference. -/
theorem near_cost {P : Cloud} {T : Finset PointTriple} {ℓ : ℕ}
    (hline : ¬ BigLine P ℓ) (hT : ∀ t ∈ T, CollinearTripleIn P t)
    {i j : Fin 3} (hij : i ≠ j) {r : Point → ℕ} (hr : Set.InjOn r (P : Set Point))
    (A : Cloud) (n : ℕ) :
    (T.filter fun t => triplePoint t i ∈ A ∧ r (triplePoint t i) ≤ r (triplePoint t j) + n ∧
      r (triplePoint t j) ≤ r (triplePoint t i) + n).card ≤ (ℓ - 3) * A.card * (2 * n + 1) := by
  classical
  let U := T.filter fun t => triplePoint t i ∈ A ∧ r (triplePoint t i) ≤ r (triplePoint t j) + n ∧
      r (triplePoint t j) ≤ r (triplePoint t i) + n
  let bucket (t : PointTriple) := (triplePoint t i, r (triplePoint t j) + n - r (triplePoint t i))
  have hbound : U.card ≤ (ℓ - 3) * (A ×ˢ range (2 * n + 1)).card := by
    apply card_le_mul_card_image_of_maps_to (f := bucket)
    · intro t ht
      obtain ⟨_, hx, _, hy⟩ := mem_filter.mp ht
      exact mem_product.mpr ⟨hx, mem_range.mpr (by dsimp [bucket]; omega)⟩
    · intro b _
      let S := U.filter fun t => bucket t = b
      change S.card ≤ ℓ - 3
      by_cases hS : S.Nonempty
      · obtain ⟨t₀, ht₀⟩ := hS
        refine (card_le_card (t := T.filter fun t =>
          (triplePoint t i, triplePoint t j) = (triplePoint t₀ i, triplePoint t₀ j)) ?_).trans
          (triple_fiber_card_le hline hT hij (triplePoint t₀ i) (triplePoint t₀ j))
        intro t ht
        obtain ⟨htU, htb⟩ := mem_filter.mp ht
        obtain ⟨ht₀U, ht₀b⟩ := mem_filter.mp ht₀
        obtain ⟨htT, _, hnear, _⟩ := mem_filter.mp htU
        obtain ⟨ht₀T, _, hnear₀, _⟩ := mem_filter.mp ht₀U
        have heq : bucket t = bucket t₀ := htb.trans ht₀b.symm
        obtain ⟨hi, hd⟩ := Prod.mk.inj heq
        rw [hi] at hd hnear
        have hjr : r (triplePoint t j) = r (triplePoint t₀ j) := by omega
        have hj : triplePoint t j = triplePoint t₀ j :=
          hr ((hT t htT).mem j) ((hT t₀ ht₀T).mem j) hjr
        exact mem_filter.mpr ⟨htT, Prod.ext hi hj⟩
      · simp [not_nonempty_iff_eq_empty.mp hS]
  simpa only [U, card_product, card_range, Nat.mul_assoc] using hbound

end BLBC
