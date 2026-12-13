import BLBC.Geometry
import Mathlib.Data.Real.Archimedean

namespace BLBC

private theorem strip_width_lower {D : Cloud} {X Y : Point → ℝ} {x y z : Point}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : X x ≠ X y)
    (hdet : (Y z - Y x) * (X y - X x) ≠ (Y y - Y x) * (X z - X x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, ∃ p ∈ D, δ ≤ |Y p - s * X p - t| := by
  let A := X y - X x
  let B := X z - X x
  let C := (Y z - Y x) * A - (Y y - Y x) * B
  let w := 4 * (|A| + |B|)
  let δ := |C| / w
  have hA : 0 < |A| := abs_pos.mpr (sub_ne_zero.mpr hxy.symm)
  have hC : 0 < |C| := abs_pos.mpr (sub_ne_zero.mpr hdet)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨δ, div_pos hC hw, ?_⟩
  intro s t
  by_contra! hn
  let e (p : Point) := Y p - s * X p - t
  have he (p : Point) (hp : p ∈ D) : |e p| ≤ δ := (hn p hp).le
  have habs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have he₂ (p : Point) (hp : p ∈ D) : |e p - e x| ≤ 2 * δ := by
    linarith only [habs (e p) (e x), he p hp, he x hx]
  have hidentity : C = (e z - e x) * A - (e y - e x) * B := by
    unfold C A B e
    ring
  have hbound : |C| ≤ 2 * δ * (|A| + |B|) := calc
    _ = |(e z - e x) * A - (e y - e x) * B| := by rw [hidentity]
    _ ≤ |e z - e x| * |A| + |e y - e x| * |B| := by
      simpa only [abs_mul] using habs ((e z - e x) * A) ((e y - e x) * B)
    _ ≤ (2 * δ) * |A| + (2 * δ) * |B| := add_le_add
      (mul_le_mul_of_nonneg_right (he₂ z hz) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (he₂ y hy) (abs_nonneg _))
    _ = _ := by ring
  have hmul : δ * w = |C| := div_mul_cancel₀ _ hw.ne'
  unfold w at hmul
  linarith only [hbound, hmul, hC]

/-- A finite nonempty family of noncollinear clouds has a positive strip
width, and one strip realizes the infimum to within a fixed factor. -/
theorem fit_band (P : Cloud) (X Y : Point → ℝ) (F : Finset Cloud) (hF : F.Nonempty)
    (hfamily : ∀ D ∈ F, D ⊆ P ∧ ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D,
      X x ≠ X y ∧ (Y z - Y x) * (X y - X x) ≠ (Y y - Y x) * (X z - X x)) :
    ∃ s t d : ℝ, 0 < d ∧
      (∃ D ∈ F, ∀ p ∈ D, |Y p - s * X p - t| ≤ d) ∧
      ∀ s' t' : ℝ, ∀ D' ∈ F, ∃ p ∈ D', d / 4 ≤ |Y p - s' * X p - t'| := by
  classical
  have hlocal (D : Cloud) (hD : D ∈ F) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, ∃ p ∈ D, δ ≤ |Y p - s * X p - t| := by
    obtain ⟨_, x, hx, y, hy, z, hz, hxy, hdet⟩ := hfamily D hD
    exact strip_width_lower hx hy hz hxy hdet
  choose! δ hδpos hδ using hlocal
  obtain ⟨D₀, hD₀, hmin⟩ := F.exists_min_image δ hF
  let widths : Set ℝ := {r | ∃ s t : ℝ, ∃ D ∈ F, ∀ p ∈ D, |Y p - s * X p - t| ≤ r}
  have hnonempty : widths.Nonempty := by
    obtain ⟨r, hr⟩ := (D₀.finite_toSet.image (fun p => |Y p|)).bddAbove
    refine ⟨r, 0, 0, D₀, hD₀, ?_⟩
    intro p hp
    simpa only [zero_mul, sub_zero] using hr ⟨p, hp, rfl⟩
  have hlow (r : ℝ) (hr : r ∈ widths) : δ D₀ ≤ r := by
    obtain ⟨s, t, D, hD, hres⟩ := hr
    obtain ⟨p, hp, hδp⟩ := hδ D hD s t
    exact (hmin D hD).trans (hδp.trans (hres p hp))
  have hbelow : BddBelow widths := ⟨δ D₀, hlow⟩
  have hpos : 0 < sInf widths := (hδpos D₀ hD₀).trans_le (le_csInf hnonempty hlow)
  obtain ⟨d, hd, hdapprox⟩ := exists_lt_of_csInf_lt hnonempty
    (show sInf widths < 2 * sInf widths by linarith)
  have hdpos : 0 < d := (hδpos D₀ hD₀).trans_le (hlow d hd)
  obtain ⟨s, t, D, hD, hres⟩ := hd
  refine ⟨s, t, d, hdpos, ⟨D, hD, hres⟩, ?_⟩
  intro s' t' D' hD'
  by_contra! h
  have hquarter : d / 4 ∈ widths := ⟨s', t', D', hD', fun p hp => (h p hp).le⟩
  have hbad := csInf_le hbelow hquarter
  linarith

end BLBC
