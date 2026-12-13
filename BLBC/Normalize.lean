import BLBC.Ranks
import BLBC.Projective
import BLBC.CentralGap

noncomputable section

open Finset

namespace BLBC

private theorem generic_slope (P : Cloud) :
    ∃ t : ℝ, Set.InjOn (fun p : Point => p.1 + t * p.2) (P : Set Point) := by
  let slope (pq : Point × Point) : ℝ := (pq.2.1 - pq.1.1) / (pq.1.2 - pq.2.2)
  obtain ⟨B, hB⟩ := ((P ×ˢ P).finite_toSet.image slope).bddAbove
  let t := B + 1
  refine ⟨t, ?_⟩
  intro p hp q hq he
  change p.1 + t * p.2 = q.1 + t * q.2 at he
  by_cases h₂ : p.2 = q.2
  · rw [h₂] at he
    exact Prod.ext (add_right_cancel he) h₂
  · have heq : t = slope (p, q) :=
      (eq_div_iff (sub_ne_zero.mpr h₂)).mpr (by dsimp [slope]; nlinarith only [he])
    have hle : slope (p, q) ≤ B := hB ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, rfl⟩
    rw [← heq] at hle
    dsimp [t] at hle
    linarith

/-- Normalizing by the span of the central ranks preserves their order and gives
a uniform positive separation for any pair at least n ranks apart there. -/
theorem norm_ranks {m s : ℕ} {K : ℝ} (hm : 1 ≤ m) (hs : 4 ≤ s) (hk : 1 ≤ K) :
    ∃ d : ℝ, 0 < d ∧ ∀ (n : ℕ), m ≤ n → ∀ P : Cloud,
      P.card = 6 * s * n → Controlled m K P →
      ∃ u : Form, u.a ≠ 0 ∧ Set.InjOn u.ev (P : Set Point) ∧
        ∀ p ∈ P, ∀ q ∈ P, s * n ≤ posRank P u.ev p →
          posRank P u.ev p + n ≤ posRank P u.ev q → posRank P u.ev q ≤ 5 * s * n →
            d ≤ u.ev q - u.ev p ∧ u.ev q - u.ev p ≤ 1 := by
  obtain ⟨d, hd, hgap⟩ := central_gap hk s hs
  refine ⟨d, hd, ?_⟩
  intro n hmn P hcard hP
  obtain ⟨t, ht⟩ := generic_slope P
  let v : Form := ⟨1, t, 0⟩
  have hv : Set.InjOn v.ev (P : Set Point) := by
    intro p hp q hq he
    exact ht hp hq (by simpa only [v, Form.ev, one_mul, add_zero] using he)
  obtain ⟨w, hw, hcomp⟩ := hP P (ClosedIn.refl P) v.ev v.aff
  let lo : ℤ := (s : ℤ) * n
  let hi : ℤ := 5 * (s : ℤ) * n
  have hnpos : 1 ≤ n := hm.trans hmn
  have hspos : 0 < s := by omega
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hmul : hi = 5 * lo := by dsimp [hi, lo]; ring
  have hcardZ : (P.card : ℤ) = 6 * (s : ℤ) * n := by exact_mod_cast hcard
  have hlast : (P.card : ℤ) = 6 * lo := by rw [hcardZ]; dsimp [lo]; ring
  have hstrict : w lo < w hi := by
    refine lt_of_le_of_ne (hw.mono (by omega)) ?_
    intro he
    obtain ⟨_, _, hlocount⟩ := hw.at_rank hv (j := lo) (by omega) (by omega)
    obtain ⟨_, _, hhicount⟩ := hw.at_rank hv (j := hi) (by omega) (by omega)
    rw [he] at hlocount
    omega
  let Δ := w hi - w lo
  have hΔ : 0 < Δ := sub_pos.mpr hstrict
  let u : Form := ⟨1 / Δ, t / Δ, 0⟩
  have hu (p : Point) : u.ev p = v.ev p / Δ := by
    simp [u, v, Form.ev, div_eq_mul_inv]
    ring
  have hrank (p : Point) : posRank P u.ev p = posRank P v.ev p := by
    unfold posRank
    congr 1
    ext q
    simp only [mem_filter, hu, div_le_div_iff_of_pos_right hΔ]
  refine ⟨u, (one_div_pos.mpr hΔ).ne', ?_, ?_⟩
  · intro p hp q hq he
    apply hv hp hq
    rw [hu, hu] at he
    exact (div_left_inj' hΔ.ne').mp he
  · intro p hp q hq hleft hstep hright
    rw [hrank p] at hleft hstep
    rw [hrank q] at hstep hright
    let i : ℤ := posRank P v.ev p
    let j : ℤ := posRank P v.ev q
    have hleft' : lo ≤ i := by dsimp [lo, i]; exact_mod_cast hleft
    have hstep' : i + (n : ℤ) ≤ j := by dsimp [i, j]; exact_mod_cast hstep
    have hright' : j ≤ hi := by dsimp [hi, j]; exact_mod_cast hright
    rw [hcardZ] at hcomp
    have hsep : d * Δ ≤ w j - w i :=
      hgap w m n hnpos hmn hw.mono hcomp i j hleft' hstep' hright'
    have hupper : w j - w i ≤ Δ := sub_le_sub (hw.mono hright') (hw.mono hleft')
    have hiRead : w i = v.ev p := hw.read hv hp
    have hjRead : w j = v.ev q := hw.read hv hq
    rw [hu p, hu q, ← sub_div, ← hiRead, ← hjRead]
    exact ⟨(le_div_iff₀ hΔ).mpr hsep, (div_le_iff₀ hΔ).mpr (by simpa using hupper)⟩

end BLBC
