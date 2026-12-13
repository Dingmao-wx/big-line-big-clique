import BLBC.CloudRank

noncomputable section

open Finset

namespace BLBC

private theorem card_cut_partition (D : Cloud) {p q : Point → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, p x → q x) :
    (D.filter p).card + (D.filter (fun x => ¬ p x ∧ q x)).card = (D.filter q).card := by
  have hleft : (D.filter q).filter p = D.filter p := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hpq x h.2⟩, h.2⟩⟩
  have hright : (D.filter q).filter (fun x => ¬ p x) = D.filter (fun x => ¬ p x ∧ q x) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [← hleft, ← hright]
  exact filter_card_add_filter_neg_card_eq_card (s := D.filter q) p

/-- An injective coordinate has one point at each listed rank, with precise
counts for the strict and weak cuts there. -/
theorem Listed.at_rank {D : Cloud} {y : Point → ℝ} {u : ℤ → ℝ}
    (hr : Listed D y u) (inj : Set.InjOn y (D : Set Point)) {j : ℤ}
    (hj : 1 ≤ j) (hn : j ≤ D.card) :
    (∃ p ∈ D, y p = u j) ∧ ((D.filter fun p => y p < u j).card : ℤ) = j - 1 ∧
      ((D.filter fun p => y p ≤ u j).card : ℤ) = j := by
  let E := D.filter (fun p => y p = u j)
  have hE : E.card ≤ 1 := card_le_one.mpr fun p hp q hq => by
    obtain ⟨hpD, hpy⟩ := mem_filter.mp hp
    obtain ⟨hqD, hqy⟩ := mem_filter.mp hq
    exact inj hpD hqD (hpy.trans hqy.symm)
  have hstrict : ((D.filter fun p => y p < u j).card : ℤ) < j :=
    lt_of_not_ge fun h => (lt_irrefl (u j)) ((hr.ltcut j hj hn (u j)).mpr h)
  have hweak : j ≤ ((D.filter fun p => y p ≤ u j).card : ℤ) :=
    (hr.lecut j hj hn (u j)).mp le_rfl
  have heq : (D.filter fun p => ¬ y p < u j ∧ y p ≤ u j) = E := by
    ext p
    simp only [E, mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1, le_antisymm h.2.2 h.2.1⟩, fun h => ⟨h.1, h.2.ge, h.2.le⟩⟩
  have hparts := card_cut_partition D (p := fun p => y p < u j) (q := fun p => y p ≤ u j)
    (fun _ h => h.le)
  rw [heq] at hparts
  obtain ⟨p, hp⟩ : E.Nonempty := card_pos.mp (by omega)
  exact ⟨⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩, by omega, by omega⟩

/-- The interval between ranks j − m and j + m contains exactly 2m + 1
points, with the specified margins on both sides. -/
theorem Listed.middle {D : Cloud} {y : Point → ℝ} {u : ℤ → ℝ}
    (hr : Listed D y u) (inj : Set.InjOn y (D : Set Point)) {m T : ℕ} {j : ℤ}
    (hl : (T : ℤ) + 1 ≤ j - m) (hh : j + m + T ≤ (D.card : ℤ)) :
    (D.filter fun p => u (j - m) ≤ y p ∧ y p ≤ u (j + m)).card = 2 * m + 1 ∧
      T ≤ (D.filter fun p => y p < u (j - m)).card ∧
      T ≤ (D.filter fun p => u (j + m) < y p).card := by
  obtain ⟨_, hleft, _⟩ := hr.at_rank inj (show 1 ≤ j - (m : ℤ) by omega) (by omega)
  obtain ⟨_, _, hright⟩ := hr.at_rank inj (show 1 ≤ j + (m : ℤ) by omega) (by omega)
  have hmono : u (j - m) ≤ u (j + m) := hr.mono (by omega)
  have hcut := card_cut_partition D (p := fun p => y p < u (j - m))
    (q := fun p => y p ≤ u (j + m)) (fun _ h => h.le.trans hmono)
  simp only [not_lt] at hcut
  have htail := filter_card_add_filter_neg_card_eq_card (s := D) (fun p => y p ≤ u (j + m))
  simp only [not_le] at htail
  exact ⟨by omega, by omega, by omega⟩

end BLBC
