import BLBC.Stretch
import BLBC.Forest

noncomputable section

open Finset

namespace BLBC

/-- The height gap to a blocker is comparable to its fractional horizontal
position when the endpoint heights lie on opposite sides of the gap. -/
theorem gap_ratio {X Y : Point → ℝ} {p z q : Point} {M : ℝ}
    (hx : AffCoord X) (hy : AffCoord Y) (hp : 0 < X p) (hz : 4 * X p < X z)
    (hseg : z ∈ openSegment ℝ p q) (hlo : Y p ≤ 0) (hhi : 1 ≤ Y q)
    (hp' : |Y p| ≤ M) (hq' : |Y q| ≤ M) :
    X z / (2 * X q) ≤ |Y p - Y z| ∧ |Y p - Y z| ≤ 2 * M * (X z / X q) := by
  have hpz : X p < X z := by linarith only [hp, hz]
  have hzq : X z ≤ X q :=
    (le_max_iff.mp (coord_between hx hseg).2).resolve_left (not_le_of_gt hpz)
  have hq : 0 < X q := (hp.trans hpz).trans_le hzq
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  have hXz : X z = a * X p + b * X q := by rw [← heq, hx _ _ _ _ hab]
  have hax : a * X p ≤ X p :=
    mul_le_of_le_one_left hp.le (by linarith only [hab, hb])
  have hbl : X z / (2 * X q) ≤ b :=
    (div_le_iff₀ (mul_pos (by norm_num) hq)).mpr (by nlinarith only [hz, hp, hax, hXz])
  have hbu : b ≤ X z / X q :=
    (le_div_iff₀ hq).mpr (by rw [hXz]; exact le_add_of_nonneg_left (mul_nonneg ha.le hp.le))
  have hYgap : 1 ≤ Y q - Y p := by linarith only [hlo, hhi]
  have hYcap : Y q - Y p ≤ 2 * M := by
    linarith only [(abs_le.mp hp').1, (abs_le.mp hq').2]
  have he : Y p - Y z = -(b * (Y q - Y p)) := by
    rw [← heq, hy _ _ _ _ hab, show a = 1 - b by linarith only [hab]]
    ring
  have hM : 0 ≤ M := (abs_nonneg _).trans hp'
  rw [he, abs_neg, abs_mul, abs_of_pos hb, abs_of_nonneg (zero_le_one.trans hYgap)]
  refine ⟨hbl.trans (le_mul_of_one_le_right hb.le hYgap), ?_⟩
  calc
    _ ≤ b * (2 * M) := mul_le_mul_of_nonneg_left hYcap hb.le
    _ ≤ (X z / X q) * (2 * M) := mul_le_mul_of_nonneg_right hbu (by positivity)
    _ = _ := mul_comm _ _

private theorem gap_cross_lt {a b z w q r M : ℝ} (hq : 0 < q) (hr : 0 < r)
    (ha : |a| ≤ 2 * M * (z / q)) (hb : w / (2 * r) ≤ |b|)
    (hcross : 16 * M * z * r < w * q) : 4 * |a| < |b| := calc
  _ ≤ 4 * (2 * M * (z / q)) := mul_le_mul_of_nonneg_left ha (by norm_num)
  _ < w / (2 * r) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) hr)).mpr
    calc
      _ = (16 * M * z * r) / q := by ring
      _ < w := (div_lt_iff₀ hq).mpr hcross
  _ ≤ _ := hb

private theorem gap_scale_cross {x y z w q r M : ℝ}
    (hM : 0 ≤ M) (hx : 0 < x) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hq : x ≤ q) (hr : r ≤ y) (h : 16 * M * (y / x) * z < w) :
    16 * M * z * r < w * q := calc
  _ ≤ 16 * M * z * y := mul_le_mul_of_nonneg_left hr (by positivity)
  _ = (16 * M * (y / x) * z) * x := by
    field_simp [hx.ne']
    ring
  _ < w * x := mul_lt_mul_of_pos_right h hx
  _ ≤ w * q := mul_le_mul_of_nonneg_left hq hw

/-- Edges with separated obstruction scales or endpoint scales have
fourfold-separated height gaps. -/
theorem gaps_separated {a b x y z w q r M : ℝ} (hm : 1 ≤ M) (hx : 0 < x)
    (hz : 0 < z) (hw : 0 < w) (hq : x ≤ q ∧ q ≤ y) (hr : x ≤ r ∧ r ≤ y)
    (ha : z / (2 * q) ≤ |a| ∧ |a| ≤ 2 * M * (z / q))
    (hb : w / (2 * r) ≤ |b| ∧ |b| ≤ 2 * M * (w / r))
    (hqr : 16 * M * q < r ∨ 16 * M * r < q)
    (hzw : z = w ∨ 16 * M * (y / x) * z < w ∨ 16 * M * (y / x) * w < z) :
    Forest.Separated a b := by
  have hq' : 0 < q := hx.trans_le hq.1
  have hr' : 0 < r := hx.trans_le hr.1
  have hM : 0 ≤ M := zero_le_one.trans hm
  rcases hzw with hEq | hzw | hwz
  · subst w
    rcases hqr with hql | hrl
    · refine Or.inr (gap_cross_lt hr' hq' hb.2 ha.1 ?_)
      calc
        _ = (16 * M * q) * z := by ring
        _ < r * z := mul_lt_mul_of_pos_right hql hz
        _ = _ := mul_comm _ _
    · refine Or.inl (gap_cross_lt hq' hr' ha.2 hb.1 ?_)
      calc
        _ = (16 * M * r) * z := by ring
        _ < q * z := mul_lt_mul_of_pos_right hrl hz
        _ = _ := mul_comm _ _
  · exact Or.inl (gap_cross_lt hq' hr' ha.2 hb.1
      (gap_scale_cross hM hx hz.le hw.le hq.1 hr.2 hzw))
  · exact Or.inr (gap_cross_lt hr' hq' hb.2 ha.1
      (gap_scale_cross hM hx hw.le hz.le hr.1 hq.2 hwz))

/-- A rank gap larger than the population of any one multiplicative band
forces the two endpoints to be farther apart than that band's scale. -/
theorem rank_ratio {P : Cloud} {X : Point → ℝ} {K : ℝ} {L : ℕ}
    (hs : ScaleSparse P X K L) {p q : Point} (_hp : p ∈ P) (_hq : q ∈ P)
    (hx : 0 < X p) (hgap : posRank P X p + L < posRank P X q) : K * X p < X q := by
  apply lt_of_not_ge
  intro h
  let A := P.filter (fun r => X r ≤ X p)
  let B := P.filter (fun r => X r ≤ X q)
  let I := P.filter (fun r => X p ≤ X r ∧ X r ≤ K * X p)
  have hsub : B ⊆ A ∪ I := by
    intro r hr
    obtain ⟨hrP, hrq⟩ := mem_filter.mp hr
    by_cases hrp : X r ≤ X p
    · exact mem_union_left _ (mem_filter.mpr ⟨hrP, hrp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hrP, (le_of_not_ge hrp), hrq.trans h⟩)
  have hcount := (card_le_card hsub).trans (card_union_le A I)
  have hI : I.card ≤ L := hs (X p) hx
  change A.card + L < B.card at hgap
  omega

end BLBC
