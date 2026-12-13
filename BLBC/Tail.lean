import BLBC.Merge

noncomputable section

namespace BLBC

/-- The two horizontal and two vertical unit strip ends are unbounded. -/
def Tails (X : Sites) : Prop :=
  ∀ (d : Fin 4) (H : ℝ), ∃ i,
    H < Cone.dot (X i) (Cone.axis d 0) ∧
    |Cone.dot (X i) (Cone.normal (Cone.axis d 0))| ≤ 1

theorem Box.tails {m : ℕ} {X : Sites} (b : Box m X) :
    Tails (fun i => b.scale (X i)) := by
  intro d H
  let L := if d = 0 ∨ d = 2 then b.R else b.w
  let W := if d = 0 ∨ d = 2 then b.w else b.R
  have hL : 0 < L := by
    dsimp [L]
    split
    · exact b.length_pos
    · exact b.width_pos
  have hW : 0 < W := by
    dsimp [W]
    split
    · exact b.width_pos
    · exact b.length_pos
  have hcoords (p : Point) :
      Cone.dot (b.scale p) (Cone.axis d 0) = Cone.dot p (Cone.axis d b.t) / L ∧
      Cone.dot (b.scale p) (Cone.normal (Cone.axis d 0)) =
        Cone.dot p (Cone.normal (Cone.axis d b.t)) / W := by
    fin_cases d <;> constructor <;>
      simp [L, W, scale, U, V, Cone.dot, Cone.normal, Cone.axis] <;> ring
  obtain ⟨p, ⟨i, rfl⟩, hlong, hwide⟩ := b.four d (H * L) W hW
  refine ⟨i, ?_, ?_⟩
  · rw [(hcoords (X i)).1]
    exact (lt_div_iff₀ hL).mpr hlong
  · rw [(hcoords (X i)).2, abs_div, abs_of_pos hW, div_le_iff₀ hW, one_mul]
    exact hwide.le

theorem Box.unit_edges {m : ℕ} {X : Sites} (b : Box m X) (i : ℕ) :
    |(b.scale (X i)).1| ≠ 1 ∧ |(b.scale (X i)).2| ≠ 1 := by
  simp [scale, abs_div, abs_of_pos b.length_pos, abs_of_pos b.width_pos,
    div_eq_iff b.length_pos.ne', div_eq_iff b.width_pos.ne', b.short_edge i, b.long_edge i]

theorem Box.unit_count {m : ℕ} {X : Sites} (b : Box m X) :
    ∃ A : Finset ℕ, (∀ i, i ∈ A ↔ |(b.scale (X i)).1| ≤ 1 ∧ |(b.scale (X i)).2| ≤ 1) ∧
      m + 1 ≤ A.card ∧ A.card ≤ 3 * m := by
  obtain ⟨A, hA, hl, hh⟩ := b.count
  refine ⟨A, fun i => (hA i).trans ?_, hl, hh⟩
  simp [scale, abs_div, abs_of_pos b.length_pos, abs_of_pos b.width_pos,
    div_le_iff₀ b.length_pos, div_le_iff₀ b.width_pos, and_comm]

private theorem Tails.side_along {X : Sites} (h : Tails X) (d : Fin 4) {c : ℝ}
    (hc : 0 < c) (e R : ℝ) :
    ∃ i, R < c * Cone.dot (X i) (Cone.axis d 0) +
      e * Cone.dot (X i) (Cone.normal (Cone.axis d 0)) := by
  obtain ⟨i, hlong, hwide⟩ := h d ((R + |e|) / c)
  have hmain := (div_lt_iff₀ hc).mp hlong
  have hcross :
      -|e| ≤ e * Cone.dot (X i) (Cone.normal (Cone.axis d 0)) := by
    apply le_trans (neg_le_neg ?_) (neg_abs_le _)
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hwide (abs_nonneg e)
  exact ⟨i, by linarith only [hmain, hcross]⟩

/-- Every nonzero linear functional takes arbitrarily large values on a cloud
with four unbounded strip ends. -/
theorem Tails.side {X : Sites} (h : Tails X) {a b : ℝ}
    (hne : a ≠ 0 ∨ b ≠ 0) (R : ℝ) : ∃ i, R < a * (X i).1 + b * (X i).2 := by
  rcases hne with ha | hb
  · rcases lt_or_gt_of_ne ha with hneg | hpos
    · obtain ⟨i, hi⟩ := h.side_along 2 (neg_pos.mpr hneg) (-b) R
      exact ⟨i, by simpa [Cone.dot, Cone.normal, Cone.axis] using hi⟩
    · obtain ⟨i, hi⟩ := h.side_along 0 hpos b R
      exact ⟨i, by simpa [Cone.dot, Cone.normal, Cone.axis] using hi⟩
  · rcases lt_or_gt_of_ne hb with hneg | hpos
    · obtain ⟨i, hi⟩ := h.side_along 3 (neg_pos.mpr hneg) a R
      exact ⟨i, by simpa [Cone.dot, Cone.normal, Cone.axis, add_comm] using hi⟩
    · obtain ⟨i, hi⟩ := h.side_along 1 hpos (-a) R
      exact ⟨i, by simpa [Cone.dot, Cone.normal, Cone.axis, add_comm] using hi⟩

end BLBC
