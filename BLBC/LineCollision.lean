import BLBC.PairCost
import BLBC.Packs

noncomputable section

open Filter Topology

namespace BLBC

private theorem abs_sub_triangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- A near-zero blocker and left endpoint, with a right endpoint away from
zero, force the left endpoint close to the blocker in any bounded affine coordinate. -/
private theorem collision_distance {p q z : Point} {X f : Point → ℝ}
    (hX : AffCoord X) (hf : AffCoord f) (hseg : z ∈ openSegment ℝ p q)
    (hXp : 0 < X p ∧ X p < 1) (hXq : 0 < X q ∧ X q < 1)
    {δ ε σ : ℝ} (hδ : 0 < δ) (hσδ : σ ≤ δ / 2) (hσε : σ ≤ ε * δ / 8)
    (hfp : |f p| ≤ σ) (hfz : |f z| ≤ σ) (hfq : δ ≤ |f q|) :
    |X p - X z| ≤ ε / 2 := by
  obtain ⟨a, b, _, hb, hab, heq⟩ := hseg
  have hfscale : f z - f p = b * (f q - f p) := by
    rw [← heq, hf _ _ _ _ hab, show a = 1 - b by linarith only [hab]]
    ring
  have htri : |f q| ≤ |f q - f p| + |f p| := by
    simpa only [sub_add_cancel] using abs_add_le (f q - f p) (f p)
  have hgap : δ / 2 ≤ |f q - f p| := by
    linarith only [htri, hfq, hfp, hσδ]
  have hscaled : b * (δ / 2) ≤ |f z - f p| := by
    rw [hfscale, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left hgap hb.le
  have hcount : |f z - f p| ≤ 2 * σ := by
    linarith only [abs_sub_triangle (f z) (f p), hfz, hfp]
  have hratio : b ≤ ε / 2 := by
    apply le_of_not_gt
    intro hgt
    have hmul := mul_lt_mul_of_pos_right hgt (half_pos hδ)
    nlinarith only [hscaled, hcount, hσε, hmul]
  have hXscale : X p - X z = -(b * (X q - X p)) := by
    rw [← heq, hX _ _ _ _ hab, show a = 1 - b by linarith only [hab]]
    ring
  have hXgap : |X q - X p| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hXp.2, hXq.1], by linarith only [hXp.1, hXq.2]⟩
  rw [hXscale, abs_neg, abs_mul, abs_of_pos hb]
  exact (mul_le_of_le_one_right hb.le hXgap).trans hratio

/-- A diffuse left coordinate rules out positive triple mass between two
near-zero height clouds and a third cloud separated from height zero. -/
theorem line_collision {U : Ultrafilter ℕ} {A Z B : Clouds} {l : ℕ} {X f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (ht : Triad U l A Z B)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧
      (∀ p ∈ A n, 0 < X n p ∧ X n p < 1) ∧
      (∀ p ∈ B n, 0 < X n p ∧ X n p < 1) ∧
      (∀ p ∈ Z n, 0 < X n p ∧ X n p < 1))
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n))
    (hd : ¬ HasCluster U A X) (ha : Clusters U A f 0) (hz : Clusters U Z f 0)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ B n, δ ≤ |f n p|) :
    triMass U A Z B = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (triMass_nonneg ht)
  intro hpos
  obtain ⟨z, D, hzD, hDlarge, hDsub, hstar⟩ :=
    dense_star hU ht ((triMass_pos_iff hU ht).mp hpos)
  have hcenter : ∀ᶠ n in (U : Filter ℕ), 0 ≤ X n (z n) ∧ X n (z n) ≤ 1 := by
    filter_upwards [hx, hzD] with n hxn hzn
    exact ⟨(hxn.2.2.2 (z n) hzn).1.le, (hxn.2.2.2 (z n) hzn).2.le⟩
  obtain ⟨x, _, _, hxlim⟩ := ultra_converge hcenter
  apply hd
  refine ⟨D, hDlarge, hDsub, x, ?_⟩
  intro ε hε
  let σ := min (δ / 2) (ε * δ / 8)
  have hσ : 0 < σ := lt_min (half_pos hδ) (by positivity)
  have hnear : ∀ᶠ n in (U : Filter ℕ), |X n (z n) - x| < ε / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hxlim (ε / 2) (half_pos hε))
  filter_upwards [hx, hf, hzD, hDsub, hstar, ha σ hσ, hz σ hσ, hb, hnear]
    with n hxn hfn hzn hdn hsn han hzn' hbn hnn
  intro p hp
  obtain ⟨q, hq, hseg⟩ := hsn p hp
  have hpA := hdn hp
  have hclose : |X n p - X n (z n)| ≤ ε / 2 :=
    collision_distance hxn.1 hfn hseg (hxn.2.1 p hpA) (hxn.2.2.1 q hq)
      hδ (min_le_left _ _) (min_le_right _ _)
      (by simpa only [sub_zero] using han p hpA)
      (by simpa only [sub_zero] using hzn' (z n) hzn) (hbn q hq)
  rw [show X n p - x = (X n p - X n (z n)) + (X n (z n) - x) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hclose, hnn])

end BLBC
