import BLBC.Bulk

namespace BLBC
open Filter

private theorem middle_weights {p z q : Point} {a b δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hseg : a • p + b • q = z)
    (hp : |p.1| ≤ δ) (hz : |z.1 - 1 / 2| ≤ δ) (hq : |q.1 - 1| ≤ δ) :
    |a - 1 / 2| ≤ 2 * δ ∧ |b - 1 / 2| ≤ 2 * δ := by
  have hcoord : a * p.1 + b * q.1 = z.1 := congrArg Prod.fst hseg
  have hshift : |z.1 - b| ≤ δ := calc
    _ = |a * p.1 + b * (q.1 - 1)| := by congr 1; linarith only [hcoord]
    _ ≤ |a * p.1| + |b * (q.1 - 1)| := abs_add_le _ _
    _ ≤ a * δ + b * δ := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = δ := by rw [← add_mul, hab, one_mul]
  have hB : |b - 1 / 2| ≤ 2 * δ := by
    have hh := abs_sub_le b z.1 (1 / 2)
    rw [abs_sub_comm b z.1] at hh
    linarith only [hh, hshift, hz]
  refine ⟨?_, hB⟩
  rw [show a - 1 / 2 = -(b - 1 / 2) by linarith only [hab], abs_neg]
  exact hB

private theorem endpoint_bound {a b x y z : ℝ} (ha : 1 / 4 ≤ a) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (hz : z = a * x + b * y) (hy : |y| ≤ 1) (hz' : |z| ≤ 1) : |x| ≤ 10 := by
  have hmul : a * |x| ≤ 2 := calc
    _ = |z - b * y| := by
      rw [show z - b * y = a * x by linarith only [hz], abs_mul,
        abs_of_nonneg (show 0 ≤ a by linarith only [ha])]
    _ ≤ |z| + |b * y| := by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le z (-(b * y))
    _ ≤ 1 + 1 := by
      rw [abs_mul, abs_of_nonneg hb]
      exact add_le_add hz' (by simpa only [one_mul] using mul_le_mul hb' hy (abs_nonneg _) zero_le_one)
    _ = _ := by norm_num
  have hlo := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
  linarith only [hlo, hmul]

/-- A blocker near the horizontal midpoint either stays bounded along with
both endpoints, or two of the three heights lie outside the unit strip. -/
theorem tail_pair {U : Ultrafilter ℕ} {A B C : Clouds} {f : Heights}
    (ha : Clusters U A (fun _ p => p.1) 0) (hb : Clusters U B (fun _ p => p.1) (1 / 2))
    (hc : Clusters U C (fun _ p => p.1) 1) (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) :
    ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ B n, ∀ q ∈ C n,
      z ∈ openSegment ℝ p q →
        (|f n p| ≤ 10 ∧ |f n z| ≤ 10 ∧ |f n q| ≤ 10) ∨
        (1 < |f n p| ∧ 1 < |f n z|) ∨ (1 < |f n p| ∧ 1 < |f n q|) ∨
        (1 < |f n z| ∧ 1 < |f n q|) := by
  filter_upwards [ha (1 / 8) (by norm_num), hb (1 / 8) (by norm_num), hc (1 / 8) (by norm_num), hf]
    with n hAn hBn hCn hfn p hp z hz q hq hseg
  obtain ⟨a, b, ha', hb', hab, hpoint⟩ := hseg
  obtain ⟨hwa, hwb⟩ := middle_weights ha'.le hb'.le hab hpoint
    (by simpa only [sub_zero] using hAn p hp) (hBn z hz) (hCn q hq)
  have haLow : 1 / 4 ≤ a := by linarith only [(abs_le.mp hwa).1]
  have hbLow : 1 / 4 ≤ b := by linarith only [(abs_le.mp hwb).1]
  have haHi : a ≤ 1 := by linarith only [hab, hb']
  have hbHi : b ≤ 1 := by linarith only [hab, ha']
  have hval : f n z = a * f n p + b * f n q := by rw [← hpoint]; exact hfn p q a b hab
  by_cases hp' : |f n p| ≤ 1
  · by_cases hq' : |f n q| ≤ 1
    · have hz' : |f n z| ≤ 1 := calc
        _ ≤ |a * f n p| + |b * f n q| := by rw [hval]; exact abs_add_le _ _
        _ ≤ a * 1 + b * 1 := by
          rw [abs_mul, abs_mul, abs_of_pos ha', abs_of_pos hb']
          exact add_le_add (mul_le_mul_of_nonneg_left hp' ha'.le) (mul_le_mul_of_nonneg_left hq' hb'.le)
        _ = 1 := by simpa only [mul_one] using hab
      exact Or.inl ⟨hp'.trans (by norm_num), hz'.trans (by norm_num), hq'.trans (by norm_num)⟩
    · by_cases hz' : |f n z| ≤ 1
      · have hqBound := endpoint_bound (x := f n q) (y := f n p) (z := f n z)
          hbLow ha'.le haHi (by rw [hval]; ring) hp' hz'
        exact Or.inl ⟨hp'.trans (by norm_num), hz'.trans (by norm_num), hqBound⟩
      · exact Or.inr (Or.inr (Or.inr ⟨lt_of_not_ge hz', lt_of_not_ge hq'⟩))
  · by_cases hz' : |f n z| ≤ 1
    · by_cases hq' : |f n q| ≤ 1
      · exact Or.inl ⟨endpoint_bound haLow hb'.le hbHi hval hq' hz',
          hz'.trans (by norm_num), hq'.trans (by norm_num)⟩
      · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge hp', lt_of_not_ge hq'⟩))
    · exact Or.inr (Or.inl ⟨lt_of_not_ge hp', lt_of_not_ge hz'⟩)

/-- A collinear triple at the three horizontal centers forces the two
endpoint heights to sum to twice the middle height. -/
theorem middle_law {U : Ultrafilter ℕ} {A B C : Clouds} {f : Heights}
    (ha : Clusters U A (fun _ p => p.1) 0) (hb : Clusters U B (fun _ p => p.1) (1 / 2))
    (hc : Clusters U C (fun _ p => p.1) 1) (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n))
    {i j k : ℝ} (hi : Clusters U A f i) (hj : Clusters U C f j)
    (hk : Clusters U B (fun n p => 2 * f n p) k) (hne : i + j ≠ k) :
    ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ B n, ∀ q ∈ C n, z ∉ openSegment ℝ p q := by
  let G := |i + j - k|
  have hG : 0 < G := abs_pos.mpr (sub_ne_zero.mpr hne)
  let L := |i| + |j| + 1
  have hL : 0 < L := by unfold L; positivity
  let δ := G / (16 * L)
  let ε := G / 8
  have hδ : 0 < δ := by unfold δ; positivity
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [ha δ hδ, hb δ hδ, hc δ hδ, hf, hi ε hε, hj ε hε, hk ε hε]
    with n hAn hBn hCn hfn hin hjn hkn p hp z hz q hq hseg
  obtain ⟨a, b, ha', hb', hab, hpoint⟩ := hseg
  obtain ⟨hwa, hwb⟩ := middle_weights ha'.le hb'.le hab hpoint
    (by simpa only [sub_zero] using hAn p hp) (hBn z hz) (hCn q hq)
  have hval : f n z = a * f n p + b * f n q := by rw [← hpoint]; exact hfn p q a b hab
  have hweight (v : ℝ) (hv : |v - 1 / 2| ≤ 2 * δ) : |1 - 2 * v| ≤ 4 * δ := by
    rw [show 1 - 2 * v = (-2) * (v - 1 / 2) by ring, abs_mul, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    linarith only [hv]
  have hoffset : |i + j - (2 * a * i + 2 * b * j)| ≤ 4 * δ * (|i| + |j|) := calc
    _ = |(1 - 2 * a) * i + (1 - 2 * b) * j| := by congr 1; ring
    _ ≤ |(1 - 2 * a) * i| + |(1 - 2 * b) * j| := abs_add_le _ _
    _ ≤ (4 * δ) * |i| + (4 * δ) * |j| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hweight a hwa) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hweight b hwb) (abs_nonneg _))
    _ = _ := by ring
  have herr : |(2 * a * i + 2 * b * j) - 2 * f n z| ≤ 2 * ε := calc
    _ = |(2 * a) * (i - f n p) + (2 * b) * (j - f n q)| := by congr 1; rw [hval]; ring
    _ ≤ |(2 * a) * (i - f n p)| + |(2 * b) * (j - f n q)| := abs_add_le _ _
    _ ≤ (2 * a) * ε + (2 * b) * ε := by
      simp only [abs_mul, abs_of_nonneg ha'.le, abs_of_nonneg hb'.le,
        abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
      exact add_le_add (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hin p hp) (by positivity))
        (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm] using hjn q hq) (by positivity))
    _ = 2 * ε := by calc
      _ = 2 * (a + b) * ε := by ring
      _ = _ := by rw [hab, mul_one]
  have hδbound : 4 * δ * (|i| + |j|) ≤ G / 4 := calc
    _ ≤ 4 * δ * L := mul_le_mul_of_nonneg_left (by unfold L; linarith) (by positivity)
    _ = _ := by unfold δ; field_simp [hL.ne']; ring
  have hg₁ := abs_sub_le (i + j) (2 * a * i + 2 * b * j) k
  have hg₂ := abs_sub_le (2 * a * i + 2 * b * j) (2 * f n z) k
  have hg₃ := hkn z hz
  change G ≤ _ at hg₁
  change |2 * f n z - k| ≤ ε at hg₃
  unfold ε at herr hg₃
  linarith only [hg₁, hg₂, hg₃, hoffset, herr, hδbound, hG]

end BLBC
