import BLBC.HeightCover
import BLBC.Stretch

noncomputable section

open Finset

namespace BLBC

private theorem jump_blocker_bound {P : Cloud} {X Y : Point → ℝ} {p q z : Point}
    {M G : ℝ} (hx : AffCoord X) (hy : AffCoord Y) (hp : ∀ p ∈ P, 0 < X p)
    (hbd : ∀ p ∈ P, |Y p| ≤ M) (hg : 0 < G)
    (hpP : p ∈ P) (hqP : q ∈ P) (hzP : z ∈ P)
    (hjump : G * X z ≤ X q) (hseg : z ∈ openSegment ℝ p q) :
    |Y z - Y p| ≤ 2 * M / G := by
  have hzp := hp z hzP
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hseg
  have hX := hx p q s t hst
  have hY := hy p q s t hst
  have htx : t * X q ≤ X (s • p + t • q) := by
    rw [hX]
    exact le_add_of_nonneg_left (mul_nonneg hs.le (hp p hpP).le)
  have htG : t * G ≤ 1 := by
    apply le_of_mul_le_mul_right _ hzp
    calc
      _ = t * (G * X (s • p + t • q)) := by ring
      _ ≤ t * X q := mul_le_mul_of_nonneg_left hjump ht.le
      _ ≤ _ := by simpa only [one_mul] using htx
  have hdiff : Y (s • p + t • q) - Y p = t * (Y q - Y p) := by
    rw [hY]
    linear_combination (Y p) * hst
  have hYdiff : |Y q - Y p| ≤ 2 * M := by
    have htri : |Y q - Y p| ≤ |Y q| + |Y p| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (Y q) (-Y p)
    linarith only [htri, hbd p hpP, hbd q hqP]
  have hMn : 0 ≤ M := (abs_nonneg _).trans (hbd p hpP)
  rw [hdiff, abs_mul, abs_of_pos ht]
  calc
    _ ≤ t * (2 * M) := mul_le_mul_of_nonneg_left hYdiff ht.le
    _ ≤ _ := by
      apply (le_div_iff₀ hg).mpr
      calc
        _ = (2 * M) * (t * G) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) htG

/-- A multiplicative height jump confines all but a controlled exceptional
set in the initial rank window to a bounded number of thin height neighborhoods. -/
theorem jump_cover {P : Cloud} {X Y : Point → ℝ} {k l N w a b r : ℕ} {M G : ℝ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (hl : 1 ≤ l) (hn : 1 ≤ N) (hx : AffCoord X)
    (hi : Set.InjOn X (P : Set Point)) (hp : ∀ p ∈ P, 0 < X p) (hy : AffCoord Y)
    (hm : 1 ≤ M) (hbd : ∀ p ∈ P, |Y p| ≤ M) (hg : 0 < G) (hr : 2 * N ≤ r)
    (ha : 2 * w ≤ a) (hab : a + r ≤ b) (hb' : b ≤ a + 2 * r) (hs : b + r ≤ P.card)
    (hjump : ∀ z ∈ P, posRank P X z ≤ a →
      ∀ q ∈ rankWindow P X b (b + r), G * X z ≤ X q) :
    ∃ B V : Cloud, B.card ≤ 4 * N * l * (3 * r) ∧ V.card * r ≤ 4 * N * l * P.card ∧
      ∀ p ∈ rankWindow P X 0 (2 * w), p ∉ B → ∃ v ∈ V, |Y p - Y v| ≤ 2 * (2 * M / G) := by
  classical
  let A := rankWindow P X 0 (2 * w)
  let Q := rankWindow P X b (b + r)
  let C := rankWindow P X a (b + r)
  have hA : A ⊆ P := rankWindow_subset _ _ _ _
  have hQ : ClosedIn Q P := rankWindow_closed hx _ _
  have hQcard : Q.card = r := by
    change (rankWindow P X b (b + r)).card = r
    rw [rankWindow_card hi (by omega) hs, Nat.add_sub_cancel_left]
  have hC : C.card ≤ 3 * r := by
    change (rankWindow P X a (b + r)).card ≤ 3 * r
    rw [rankWindow_card hi (by omega) hs]
    omega
  have hbefore (p : Point) (hpa : p ∈ A) (q : Point) (hqb : q ∈ Q) : X p < X q := by
    have hp₀ := (mem_rankWindow.mp hpa).2.2
    have hq₀ := (mem_rankWindow.mp hqb).2.1
    exact pos_lt_ev (hp₀.trans_lt ((show 2 * w ≤ b by omega).trans_lt hq₀))
  have hdis : Disjoint A Q :=
    disjoint_left.mpr fun p hpa hpq => lt_irrefl _ (hbefore p hpa p hpq)
  have hblocker : ∀ p ∈ A, ∀ q ∈ Q, ∀ z ∈ P, z ∈ openSegment ℝ p q →
      z ∈ C ∨ |Y z - Y p| ≤ 2 * M / G := by
    intro p hpa q hqb z hzP hz
    by_cases hza : posRank P X z ≤ a
    · exact Or.inr (jump_blocker_bound hx hy hp hbd hg (hA hpa) (hQ.sub hqb) hzP
        (hjump z hzP hza q hqb) hz)
    · have hzq := (coord_strict hx hz (hbefore p hpa q hqb)).2
      have hzrank := (pos_le hzq.le).trans (mem_rankWindow.mp hqb).2.2
      exact Or.inl (mem_rankWindow.mpr ⟨hzP, lt_of_not_ge hza, hzrank⟩)
  have hradius : 0 < 2 * M / G := by positivity
  obtain ⟨B, V, _, _, hB, hV, hcover⟩ :=
    height_cover ih hb hA hQ hdis hl hn (by rwa [hQcard]) hradius hblocker
  exact ⟨B, V, hB.trans (Nat.mul_le_mul_left _ hC), hQcard ▸ hV, hcover⟩

end BLBC
