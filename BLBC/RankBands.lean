import BLBC.Window

namespace BLBC

/-- A closed coordinate interval containing ranks `a` through `b` contains
at least `b - a + 1` entries, also when coordinates tie at its endpoints. -/
private theorem ranked_interval_card {D : Finset ℕ} {f : ℕ → ℝ} {u : ℤ → ℝ}
    (hr : Ranked D f u) {a b : ℤ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ D.card)
    {lo hi : ℝ} (hlo : lo ≤ u a) (hhi : u b ≤ hi) :
    b - a + 1 ≤ ((D.filter (fun i => lo ≤ f i ∧ f i ≤ hi)).card : ℤ) := by
  have hbefore : ((D.filter (fun i => f i < lo)).card : ℤ) < a := by
    exact lt_of_not_ge fun h => (not_lt_of_ge hlo) ((hr.ltcut a ha (hab.trans hb) lo).mpr h)
  have hthrough : b ≤ ((D.filter (fun i => f i ≤ hi)).card : ℤ) :=
    (hr.lecut b (ha.trans hab) hb hi).mp hhi
  let U := D.filter (fun i => f i ≤ hi)
  let B := U.filter (fun i => f i < lo)
  have hB : B ⊆ D.filter (fun i => f i < lo) := by
    intro i hiB
    obtain ⟨hiU, hbelow⟩ := Finset.mem_filter.mp hiB
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hiU).1, hbelow⟩
  have hcard := Finset.card_le_card hB
  have hrest : U.filter (fun i => ¬ f i < lo) = D.filter (fun i => lo ≤ f i ∧ f i ≤ hi) := by
    ext i
    simp only [U, Finset.mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have hparts := Finset.filter_card_add_filter_neg_card_eq_card (s := U) (fun i => f i < lo)
  rw [hrest] at hparts
  change B.card + (D.filter (fun i => lo ≤ f i ∧ f i ≤ hi)).card = U.card at hparts
  change b ≤ (U.card : ℤ) at hthrough
  omega

/-- When sufficiently many ranks lie on either side of zero, two outer
bands at a common scale each contain at least `N` entries. -/
theorem rank_bands {D : Finset ℕ} {f : ℕ → ℝ} {u : ℤ → ℝ} {m N : ℕ} {K : ℝ}
    (hk : 1 ≤ K) (hn : m ≤ N) (hn' : 1 ≤ N) (hr : Ranked D f u)
    (hc : Rank.WindowComparison u K m 1 D.card)
    (hl : 3 * N + 1 ≤ (D.filter (fun i => f i ≤ 0)).card)
    (hp : 3 * N + 1 ≤ (D.filter (fun i => 0 < f i)).card) :
    ∃ R : ℝ, 0 < R ∧
      N ≤ (D.filter (fun i => -R ≤ f i ∧ f i ≤ -(R / (4 * K^3)))).card ∧
      N ≤ (D.filter (fun i => R / (4 * K^3) ≤ f i ∧ f i ≤ R)).card := by
  let h : ℤ := (D.filter (fun i => f i ≤ 0)).card
  let n : ℤ := N
  have hnpos : 1 ≤ n := by dsimp only [n]; exact_mod_cast hn'
  have hm : (m : ℤ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hleft : 3 * n + 1 ≤ h := by dsimp only [n, h]; exact_mod_cast hl
  have hcounts := Finset.filter_card_add_filter_neg_card_eq_card (s := D) (fun i => f i ≤ 0)
  simp only [not_le] at hcounts
  have hright : h + 3 * n + 1 ≤ (D.card : ℤ) := by dsimp only [h, n]; omega
  have hzero : u h ≤ 0 := (hr.lecut h (by omega) (by omega) 0).mpr le_rfl
  have hpos : 0 < u (h + 1) := by
    apply lt_of_not_ge
    intro hz
    have hbad := (hr.lecut (h + 1) (by omega) (by omega) 0).mp hz
    change h + 1 ≤ h at hbad
    omega
  let R := u (h + 2 * n) - u (h + 1 - 2 * n)
  have hlow : u (h + 1 - 2 * n) ≤ 0 := (hr.mono (by omega)).trans hzero
  have hhigh : 0 < u (h + 2 * n) := hpos.trans_le (hr.mono (by omega))
  have hR : 0 < R := sub_pos.mpr (hlow.trans_lt hhigh)
  have hkpos : 0 < K := zero_lt_one.trans_le hk
  have hden : 0 < (4 * K^3 : ℝ) := by positivity
  have hspanL : R ≤ Rank.span u (h - 2 * n) (4 * n) := by
    unfold R Rank.span
    rw [show h - 2 * n + 4 * n = h + 2 * n by omega]
    exact sub_le_sub_left (hr.mono (by omega)) _
  have hspanR : R ≤ Rank.span u (h + 1 - 2 * n) (4 * n) := by
    unfold R Rank.span
    rw [show h + 1 - 2 * n + 4 * n = h + 1 + 2 * n by omega]
    exact sub_le_sub_right (hr.mono (by omega)) _
  have hfourL := Rank.four_spans_lower_bound hr.mono hk (i := h - 2 * n)
    (show 0 ≤ n by omega) hm hc (by omega) (by omega)
  have hfourR := Rank.four_spans_lower_bound hr.mono hk (i := h + 1 - 2 * n)
    (show 0 ≤ n by omega) hm hc (by omega) (by omega)
  have hgapL : R / (4 * K^3) ≤ u h - u (h - n) := by
    have hgap := (div_le_div_of_nonneg_right hspanL hden.le).trans hfourL.2.1
    unfold Rank.span at hgap
    rwa [show h - 2 * n + n = h - n by omega, show h - n + n = h by omega] at hgap
  have hgapR : R / (4 * K^3) ≤ u (h + 1 + n) - u (h + 1) := by
    have hgap := (div_le_div_of_nonneg_right hspanR hden.le).trans hfourR.2.2.1
    unfold Rank.span at hgap
    rwa [show h + 1 - 2 * n + 2 * n = h + 1 by omega] at hgap
  have hstartL : -R ≤ u (h + 1 - 2 * n) := by dsimp [R]; linarith
  have hendL : u (h - n) ≤ -(R / (4 * K^3)) := by linarith
  have hstartR : R / (4 * K^3) ≤ u (h + 1 + n) := by linarith
  have hendR : u (h + 2 * n) ≤ R := by dsimp [R]; linarith
  refine ⟨R, hR, ?_, ?_⟩
  · have hcard := ranked_interval_card hr (a := h + 1 - 2 * n) (b := h - n)
      (by omega) (by omega) (by omega) hstartL hendL
    dsimp only [n] at hcard
    omega
  · have hcard := ranked_interval_card hr (a := h + 1 + n) (b := h + 2 * n)
      (by omega) (by omega) (by omega) hstartR hendR
    dsimp only [n] at hcard
    omega

end BLBC
