import BLBC.PairCost
import BLBC.Packs

noncomputable section

open Filter Topology

namespace BLBC

private theorem affine_pencil_identity {X Y : Point → ℝ} (hX : AffCoord X) (hY : AffCoord Y)
    {p z q : Point} (hz : z ∈ openSegment ℝ p q) :
    (Y z - Y q) * X p + (X q - X z) * Y p = X q * Y z - Y q * X z := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  rw [hX p q s t hst, hY p q s t hst, show s = 1 - t by linarith only [hst]]
  ring

private theorem abs_sub_triangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem abs_diff_diff_le {a b c d σ : ℝ} (h₁ : |a - c| ≤ σ) (h₂ : |d - b| ≤ σ) :
    |(a - b) - (c - d)| ≤ 2 * σ := calc
  _ = |(a - c) + (d - b)| := by congr 1; ring
  _ ≤ |a - c| + |d - b| := abs_add_le _ _
  _ ≤ _ := by linarith only [h₁, h₂]

private theorem abs_product_error {a b c d σ : ℝ}
    (h₁ : |a - c| ≤ σ) (h₂ : |b - d| ≤ σ) (hb : |b| ≤ 1) :
    |a * b - c * d| ≤ (1 + |c|) * σ := by
  have hσ : 0 ≤ σ := (abs_nonneg _).trans h₁
  calc
    _ = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ ≤ σ * 1 + |c| * σ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul h₁ hb (abs_nonneg _) hσ)
        (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    _ = _ := by ring

/-- A dense pencil converging to a separated blocker and endpoint yields
a large cluster in a nonzero linear combination of the two coordinates. -/
theorem pencil_line {U : Ultrafilter ℕ} {A Z B : Clouds} {X Y : Heights}
    {l : ℕ} {u v : ℝ} (hU : (U : Filter ℕ) ≤ atTop) (ht : Triad U l A Z B)
    (hd : DenseTriples U A Z B)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n) ∧
      (∀ p ∈ A n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1) ∧
      (∀ p ∈ Z n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1))
    (hu : Clusters U B X u) (hv : Clusters U B Y v)
    {δ : ℝ} (hδ : 0 < δ) (hz : ∀ᶠ n in (U : Filter ℕ), ∀ z ∈ Z n,
      δ ≤ max |X n z - u| |Y n z - v|) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ HasCluster U A (fun n p => a * X n p + b * Y n p) := by
  obtain ⟨z, D, hzD, hDlarge, hDsub, hstar⟩ := dense_star hU ht hd
  have hboxes : ∀ᶠ n in (U : Filter ℕ),
      (0 ≤ X n (z n) ∧ X n (z n) ≤ 1) ∧ (0 ≤ Y n (z n) ∧ Y n (z n) ≤ 1) := by
    filter_upwards [hx, hzD] with n hn hm
    obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hn.2.2.2 (z n) hm
    exact ⟨⟨hx₀.le, hx₁.le⟩, hy₀.le, hy₁.le⟩
  obtain ⟨x, _, _, hxlim⟩ := ultra_converge (hboxes.mono (fun _ hn => hn.1))
  obtain ⟨y, _, _, hylim⟩ := ultra_converge (hboxes.mono (fun _ hn => hn.2))
  have nearX (σ : ℝ) (hσ : 0 < σ) : ∀ᶠ n in (U : Filter ℕ), |X n (z n) - x| < σ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hxlim σ hσ)
  have nearY (σ : ℝ) (hσ : 0 < σ) : ∀ᶠ n in (U : Filter ℕ), |Y n (z n) - y| < σ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hylim σ hσ)
  have hnz : y - v ≠ 0 ∨ u - x ≠ 0 := by
    by_contra! hzero
    have hyv : y = v := sub_eq_zero.mp hzero.1
    have hux : x = u := (sub_eq_zero.mp hzero.2).symm
    have hfalse : ∀ᶠ n in (U : Filter ℕ), False := by
      filter_upwards [hz, hzD, nearX (δ / 2) (half_pos hδ), nearY (δ / 2) (half_pos hδ)]
        with n hzn hzmem hXn hYn
      rw [hux] at hXn
      rw [hyv] at hYn
      have hnear := max_lt hXn hYn
      exact (not_lt_of_ge (hzn (z n) hzmem)) (hnear.trans (half_lt_self hδ))
    exact hfalse.exists.choose_spec
  refine ⟨y - v, u - x, hnz, D, hDlarge, hDsub, u * y - v * x, ?_⟩
  intro ε hε
  let K : ℝ := 6 + |u| + |v|
  have hK : 0 < K := by dsimp only [K]; positivity
  let σ := ε / K
  have hσ : 0 < σ := div_pos hε hK
  filter_upwards [hx, hzD, hDsub, hstar, nearX σ hσ, nearY σ hσ, hu σ hσ, hv σ hσ]
    with n hxn hzn hDn hsn hxz hyz hun hvn
  intro p hp
  obtain ⟨q, hq, hseg⟩ := hsn p hp
  have hqX := hun q hq
  have hqY := hvn q hq
  have ⟨hpX₀, hpX₁, hpY₀, hpY₁⟩ := hxn.2.2.1 p (hDn hp)
  have ⟨hzX₀, hzX₁, hzY₀, hzY₁⟩ := hxn.2.2.2 (z n) hzn
  have hpX : |X n p| ≤ 1 := by simpa only [abs_of_pos hpX₀] using hpX₁.le
  have hpY : |Y n p| ≤ 1 := by simpa only [abs_of_pos hpY₀] using hpY₁.le
  have hzX : |X n (z n)| ≤ 1 := by simpa only [abs_of_pos hzX₀] using hzX₁.le
  have hzY : |Y n (z n)| ≤ 1 := by simpa only [abs_of_pos hzY₀] using hzY₁.le
  have ha : |(y - v) - (Y n (z n) - Y n q)| ≤ 2 * σ :=
    abs_diff_diff_le (by simpa only [abs_sub_comm y (Y n (z n))] using hyz.le) hqY
  have hb : |(u - x) - (X n q - X n (z n))| ≤ 2 * σ :=
    abs_diff_diff_le (by rwa [abs_sub_comm]) hxz.le
  have hu_err := abs_product_error hqX hyz.le hzY
  have hv_err := abs_product_error hqY hxz.le hzX
  have hid := affine_pencil_identity hxn.1 hxn.2.1 hseg
  let e₁ := ((y - v) - (Y n (z n) - Y n q)) * X n p
  let e₂ := ((u - x) - (X n q - X n (z n))) * Y n p
  let e₃ := (X n q * Y n (z n) - u * y) - (Y n q * X n (z n) - v * x)
  have he₁ : |e₁| ≤ 2 * σ := by
    dsimp only [e₁]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) hpX)
  have he₂ : |e₂| ≤ 2 * σ := by
    dsimp only [e₂]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
      (mul_le_of_le_one_right (by positivity) hpY)
  have he₃ : |e₃| ≤ (1 + |u|) * σ + (1 + |v|) * σ :=
    (abs_sub_triangle _ _).trans (add_le_add hu_err hv_err)
  have heq : (y - v) * X n p + (u - x) * Y n p - (u * y - v * x) = e₁ + e₂ + e₃ := by
    dsimp only [e₁, e₂, e₃]
    linear_combination hid
  change |(y - v) * X n p + (u - x) * Y n p - (u * y - v * x)| ≤ ε
  rw [heq]
  calc
    _ ≤ |e₁ + e₂| + |e₃| := abs_add_le _ _
    _ ≤ 2 * σ + 2 * σ + ((1 + |u|) * σ + (1 + |v|) * σ) :=
      add_le_add ((abs_add_le _ _).trans (add_le_add he₁ he₂)) he₃
    _ = σ * K := by dsimp only [K]; ring
    _ = ε := div_mul_cancel₀ _ hK.ne'

end BLBC

