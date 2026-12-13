import BLBC.FanEdges
import BLBC.Stretch

noncomputable section

open Finset

namespace BLBC

/-- Construct far blocker edges inside a rank window while excluding both
ends from the exceptional cloud. -/
theorem inner_edges {P B : Cloud} {X Y : Point → ℝ} {k l N F i t L : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (hx : AffCoord X) (hi : Set.InjOn X (P : Set Point))
    (hy : AffCoord Y) (hc : Colorful P X Y F t) (hp : ∀ p ∈ P, 0 < X p)
    (hsp : ScaleSparse P X 4 L) (ht : 1 ≤ t) (hm : i + 2 * t ≤ P.card) :
    let W := rankWindow P X i (i + 2 * t)
    ∃ (E : Finset (Point × Point)) (Q : Cloud) (a : ℕ),
      Q ⊆ W ∧ t ≤ F * a ∧ t ≤ F * Q.card ∧ Q.card ≤ t ∧
      a * (Q.card / N) ≤ l * E.card + l * P.card * L + 4 * l * t * (W ∩ B).card ∧
      ∀ e ∈ E, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ∉ B ∧ e.2 ∉ B ∧ Y e.1 ≤ 0 ∧
        4 * X e.1 < X e.2 ∧ ∃ q ∈ Q, 1 ≤ Y q ∧ e.2 ∈ openSegment ℝ e.1 q := by
  classical
  let W := rankWindow P X i (i + 2 * t)
  let A₀ := (rankWindow P X i (i + t)).filter fun p => Y p ≤ 0
  let A := A₀ \ B
  let Q := (rankWindow P X (i + t) (i + 2 * t)).filter fun q => 1 ≤ Y q
  let Z := W \ B
  let C := W ∩ B
  have hmid : i + t < i + 2 * t := by omega
  have hA₀ : t ≤ F * A₀.card := by
    simpa only [A₀, Nat.add_sub_cancel_left] using (hc i (i + t) le_rfl (hmid.le.trans hm)).1
  have hQ : t ≤ F * Q.card := by
    have h := (hc (i + t) (i + 2 * t) (by omega) hm).2
    simpa only [Q, show i + 2 * t - (i + t) = t by omega] using h
  have hQt : Q.card ≤ t := by
    exact (card_filter_le _ _).trans (by rw [rankWindow_card hi hmid.le hm]; omega)
  have hA₀W : A₀ ⊆ W := (filter_subset _ _).trans (rankWindow_mono le_rfl hmid.le)
  have hQW : Q ⊆ W := (filter_subset _ _).trans (rankWindow_mono (by omega) le_rfl)
  have ha : A ⊆ P := sdiff_subset.trans (hA₀W.trans (rankWindow_subset _ _ _ _))
  have hq : ClosedIn Q P := by
    have hwin := rankWindow_closed (P := P) hx (i + t) (i + 2 * t)
    refine ⟨(filter_subset _ _).trans hwin.sub, ?_⟩
    intro p q z hp hq hz hseg
    obtain ⟨hpw, hpY⟩ := mem_filter.mp hp
    obtain ⟨hqw, hqY⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hwin.keep hpw hqw hz hseg,
      (le_min hpY hqY).trans (coord_between hy hseg).1⟩
  have ho : ∀ p ∈ A, ∀ q ∈ Q, X p < X q := by
    intro p hp q hq
    have hpr := (mem_rankWindow.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2.2
    have hqr := (mem_rankWindow.mp (mem_filter.mp hq).1).2.1
    exact pos_lt_ev (hpr.trans_lt hqr)
  have hz : ∀ p ∈ A, ∀ q ∈ Q, ∀ z ∈ P, z ∈ openSegment ℝ p q → z ∈ Z ∨ z ∈ C := by
    intro p hp q hq z hz hseg
    have hzW := (rankWindow_closed hx i (i + 2 * t)).keep
      (hA₀W (mem_sdiff.mp hp).1) (hQW hq) hz hseg
    by_cases he : z ∈ B
    · exact Or.inr (mem_inter.mpr ⟨hzW, he⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hzW, he⟩)
  obtain ⟨E, hE, hcount, _, _⟩ := fan_edges ih hb ha hq hx ho hz
    (fun p h => hsp (X p) (hp p h))
  have hC : (A₀ ∩ B).card ≤ C.card :=
    card_le_card (inter_subset_inter hA₀W Subset.rfl)
  have hdiv : Q.card / N ≤ t := (Nat.div_le_self _ _).trans hQt
  have hsplit : A.card + (A₀ ∩ B).card = A₀.card := card_sdiff_add_card_inter A₀ B
  have hl : 1 ≤ l := by
    by_contra! hn
    have hzero : l = 0 := by omega
    exact hb.1 ⟨1, 0, 0, ∅, Or.inl one_ne_zero, empty_subset _, by simp [hzero], by simp⟩
  have hloss : t * C.card + l * Q.card * C.card ≤ 4 * l * t * C.card := calc
    _ ≤ (1 * t) * C.card + l * t * C.card := by
      simpa only [one_mul] using Nat.add_le_add_left
        (Nat.mul_le_mul_right C.card (Nat.mul_le_mul_left l hQt)) (t * C.card)
    _ = (1 + l) * t * C.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  refine ⟨E, Q, A₀.card, hQW, hA₀, hQ, hQt, ?_, ?_⟩
  · have hc : (A₀ ∩ B).card * (Q.card / N) ≤ t * C.card := by
      rw [Nat.mul_comm t]
      exact Nat.mul_le_mul hC hdiv
    calc
      _ = (A.card + (A₀ ∩ B).card) * (Q.card / N) := by rw [hsplit]
      _ = A.card * (Q.card / N) + (A₀ ∩ B).card * (Q.card / N) := by rw [add_mul]
      _ ≤ (l * E.card + l * Q.card * C.card + l * P.card * L) + t * C.card :=
        Nat.add_le_add hcount hc
      _ = (l * E.card + l * P.card * L) + (t * C.card + l * Q.card * C.card) := by ring
      _ ≤ _ := Nat.add_le_add_left hloss _
  · intro e he
    obtain ⟨hp, _, hz, hfar, q, hq, hseg⟩ := hE e he
    obtain ⟨hpA₀, hpB⟩ := mem_sdiff.mp hp
    obtain ⟨hzW, hzB⟩ := mem_sdiff.mp hz
    exact ⟨hA₀W hpA₀, hzW, hpB, hzB, (mem_filter.mp hpA₀).2, hfar,
      q, hq, (mem_filter.mp hq).2, hseg⟩

end BLBC
