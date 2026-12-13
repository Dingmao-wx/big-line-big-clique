import BLBC.Stretch
import BLBC.FanEdges

noncomputable section

open Finset

namespace BLBC

/-- Construct far blocker edges between the low prefix and a high rank window. -/
theorem outer_edges {P : Cloud} {X Y : Point → ℝ} {k l N F w s u L : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (hx : AffCoord X) (hi : Set.InjOn X (P : Set Point))
    (hy : AffCoord Y) (hc : Colorful P X Y F u) (hp : ∀ p ∈ P, 0 < X p)
    (hsp : ScaleSparse P X 4 L) (hu : 1 ≤ u) (hs : 1 ≤ s) (hw : 8 * s * u ≤ w)
    (hm : 8 * w ≤ P.card) (i : ℕ) (hi' : i < 4 * s) :
    ∃ (E : Finset (Point × Point)) (a b : ℕ),
      w ≤ F * a ∧ u ≤ F * b ∧ b ≤ u ∧
      a * (b / N) ≤ l * E.card + l * b * (8 * s * u) + l * P.card * L ∧
      (∀ p : Point, (E.filter fun e => e.1 = p).card ≤ l * u) ∧
      (∀ z : Point, (E.filter fun e => e.2 = z).card ≤ l * u) ∧
      ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ rankWindow P X 0 (2 * w) ∧ Y e.1 ≤ 0 ∧
        4 * X e.1 < X e.2 ∧
        ∃ q ∈ rankWindow P X (2 * w + 2 * i * u) (2 * w + 2 * i * u + u),
          1 ≤ Y q ∧ e.2 ∈ openSegment ℝ e.1 q := by
  classical
  let b₀ := 2 * w + 2 * i * u
  let b₁ := b₀ + u
  let A := (rankWindow P X 0 w).filter fun p => Y p ≤ 0
  let Q := (rankWindow P X b₀ b₁).filter fun q => 1 ≤ Y q
  let Z := rankWindow P X 0 (2 * w)
  let C := rankWindow P X (2 * w) b₁
  have hspan : 2 * i * u + u ≤ 8 * s * u := calc
    _ = (2 * i + 1) * u := by ring
    _ ≤ _ := Nat.mul_le_mul_right u (by omega)
  have hcut : b₁ ≤ P.card := by dsimp only [b₁, b₀]; omega
  have hwu : u ≤ w := by
    have hsu : u ≤ (8 * s) * u := by
      simpa only [one_mul] using Nat.mul_le_mul_right u (show 1 ≤ 8 * s by omega)
    exact hsu.trans hw
  have hA : w ≤ F * A.card := by
    simpa only [Nat.zero_add, Nat.sub_zero, A] using (hc 0 w (by omega) (by omega)).1
  have hQ : u ≤ F * Q.card := by
    simpa only [b₁, Nat.add_sub_cancel_left, Q] using (hc b₀ b₁ le_rfl hcut).2
  have hQu : Q.card ≤ u := by
    exact (card_filter_le _ _).trans (by
      rw [rankWindow_card hi (show b₀ ≤ b₁ by omega) hcut]
      simp [b₁])
  have hC : C.card ≤ 8 * s * u := by
    change (rankWindow P X (2 * w) b₁).card ≤ _
    rw [rankWindow_card hi (show 2 * w ≤ b₁ by dsimp [b₁, b₀]; omega) hcut]
    dsimp only [b₁, b₀]
    omega
  have ha : A ⊆ P := (filter_subset _ _).trans (rankWindow_subset _ _ _ _)
  have hq : ClosedIn Q P := by
    have hwin := rankWindow_closed (P := P) hx b₀ b₁
    refine ⟨(filter_subset _ _).trans hwin.sub, ?_⟩
    intro p q z hp hq hz hseg
    obtain ⟨hpw, hpY⟩ := mem_filter.mp hp
    obtain ⟨hqw, hqY⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hwin.keep hpw hqw hz hseg,
      (le_min hpY hqY).trans (coord_between hy hseg).1⟩
  have ho : ∀ p ∈ A, ∀ q ∈ Q, X p < X q := by
    intro p hp q hq
    have hpr := (mem_rankWindow.mp (mem_filter.mp hp).1).2.2
    have hqr := (mem_rankWindow.mp (mem_filter.mp hq).1).2.1
    exact pos_lt_ev (hpr.trans_lt ((show w ≤ b₀ by dsimp [b₀]; omega).trans_lt hqr))
  have hz : ∀ p ∈ A, ∀ q ∈ Q, ∀ z ∈ P, z ∈ openSegment ℝ p q → z ∈ Z ∨ z ∈ C := by
    intro p hp q hq z hz hseg
    have hqr := (mem_rankWindow.mp (mem_filter.mp hq).1).2.2
    have hzr := (pos_le (coord_strict hx hseg (ho p hp q hq)).2.le).trans hqr
    by_cases hz' : posRank P X z ≤ 2 * w
    · exact Or.inl (mem_rankWindow.mpr ⟨hz, (pos_bounds (X := X) hz).1, hz'⟩)
    · exact Or.inr (mem_rankWindow.mpr ⟨hz, lt_of_not_ge hz', hzr⟩)
  obtain ⟨E, hE, hcount, hdeg₁, hdeg₂⟩ := fan_edges ih hb ha hq hx ho hz
    (fun p hp' => hsp (X p) (hp p hp'))
  refine ⟨E, A.card, Q.card, hA, hQ, hQu, ?_, ?_, ?_, ?_⟩
  · exact hcount.trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left (l * Q.card) hC) _) _)
  · exact fun p => (hdeg₁ p).trans (Nat.mul_le_mul_left l hQu)
  · exact fun z => (hdeg₂ z).trans (Nat.mul_le_mul_left l hQu)
  · intro e he
    obtain ⟨hA, _, hz, hfar, q, hQ, hseg⟩ := hE e he
    exact ⟨ha hA, hz, (mem_filter.mp hA).2, hfar, q,
      (mem_filter.mp hQ).1, (mem_filter.mp hQ).2, hseg⟩

end BLBC
