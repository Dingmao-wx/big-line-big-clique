import BLBC.Sequence

namespace BLBC
open Filter

private theorem aff_fst : AffCoord (fun p : Point => p.1) := by
  intro x y a b _
  rfl

private theorem aff_snd : AffCoord (fun p : Point => p.2) := by
  intro x y a b _
  rfl

private theorem convex_strip {f : Point → ℝ} (hf : AffCoord f) (L : ℝ) :
    Convex ℝ {p | |f p| ≤ L} := by
  intro x hx y hy a b ha hb hab
  change |f x| ≤ L at hx
  change |f y| ≤ L at hy
  change |f (a • x + b • y)| ≤ L
  rw [hf x y a b hab]
  calc
    _ ≤ |a * f x| + |b * f y| := abs_add_le _ _
    _ ≤ a * L + b * L := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = L := by rw [← add_mul, hab, one_mul]

/-- The normalized finite samples eventually have uniformly bounded counts
in every fixed square. -/
theorem Sample.upper {m M : ℕ} {K : ℝ} {N : ℕ → ℕ} {X : ℕ → Sites}
    (h : Sample m K M N X) (hm : 1 ≤ m) (hk : 1 ≤ K) : LocalUpper N X := by
  intro R
  let F := max R 1
  have hF : 1 ≤ F := le_max_right _ _
  obtain ⟨Bh, hcapH⟩ := span_cap hm hk M F
  obtain ⟨Bv, hcapV⟩ := span_cap hm hk Bh F
  refine ⟨Bv, ?_⟩
  filter_upwards [(tendsto_atTop.1 (h.tails 2)) Bh, (tendsto_atTop.1 (h.tails 0)) Bh,
    (tendsto_atTop.1 (h.tails 3)) Bv, (tendsto_atTop.1 (h.tails 1)) Bv] with n h₂ h₀ h₃ h₁
  let x (i : ℕ) := (X n i).1
  let y (i : ℕ) := (X n i).2
  let D := (Finset.range (N n)).filter (fun i => |y i| ≤ 1)
  let E := (Finset.range (N n)).filter (fun i => |x i| ≤ F)
  have hD (i : ℕ) : i ∈ D ↔ i < N n ∧ |y i| ≤ 1 := by
    simp only [D, Finset.mem_filter, Finset.mem_range]
  have hE (i : ℕ) : i ∈ E ↔ i < N n ∧ |x i| ≤ F := by
    simp only [E, Finset.mem_filter, Finset.mem_range]
  obtain ⟨u, hu, hcu⟩ := h.order n _ (convex_strip aff_snd 1) D hD _ aff_fst
  obtain ⟨v, hv, hcv⟩ := h.order n _ (convex_strip aff_fst F) E hE _ aff_snd
  have hDunit : D.filter (fun i => |x i| ≤ 1) = unitIndices (N n) (X n) := by
    ext i
    simp only [D, x, y, unitIndices, rad, Finset.mem_filter, max_le_iff]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have hDunitCount : StripCount D x 1 = (unitIndices (N n) (X n)).card :=
    congrArg Finset.card hDunit
  have hDleft : Bh ≤ (D.filter (fun i => x i < -1)).card := by
    refine h₂.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hiN, hx, hy⟩ := Finset.mem_filter.mp hi
    have hx' : 1 < -x i := by simpa [x, Cone.axis, Cone.dot] using hx
    exact Finset.mem_filter.mpr ⟨(hD i).mpr ⟨Finset.mem_range.mp hiN,
      by simpa [y, Cone.axis, Cone.dot, Cone.normal] using hy⟩,
      by simpa only [neg_neg] using neg_lt_neg hx'⟩
  have hDright : Bh ≤ (D.filter (fun i => 1 < x i)).card := by
    refine h₀.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hiN, hx, hy⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(hD i).mpr ⟨Finset.mem_range.mp hiN,
      by simpa [y, Cone.axis, Cone.dot, Cone.normal] using hy⟩,
      by simpa [x, Cone.axis, Cone.dot] using hx⟩
  have hhorizontal : StripCount D x F ≤ Bh := hcapH D x u hu hcu
    (hDunitCount ▸ (h.count n).1) (hDunitCount ▸ (h.count n).2) hDleft hDright
  have hEleft : Bv ≤ (E.filter (fun i => y i < -1)).card := by
    refine h₃.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hiN, hy, hx⟩ := Finset.mem_filter.mp hi
    have hx' : |x i| ≤ 1 := by simpa [x, Cone.axis, Cone.dot, Cone.normal] using hx
    have hy' : 1 < -y i := by simpa [y, Cone.axis, Cone.dot] using hy
    exact Finset.mem_filter.mpr ⟨(hE i).mpr ⟨Finset.mem_range.mp hiN, hx'.trans hF⟩,
      by simpa only [neg_neg] using neg_lt_neg hy'⟩
  have hEright : Bv ≤ (E.filter (fun i => 1 < y i)).card := by
    refine h₁.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hiN, hy, hx⟩ := Finset.mem_filter.mp hi
    have hx' : |x i| ≤ 1 := by simpa [x, Cone.axis, Cone.dot, Cone.normal] using hx
    exact Finset.mem_filter.mpr ⟨(hE i).mpr ⟨Finset.mem_range.mp hiN, hx'.trans hF⟩,
      by simpa [y, Cone.axis, Cone.dot] using hy⟩
  have hEmin : m + 1 ≤ StripCount E y 1 := by
    refine (h.count n).1.trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hiN, hiRad⟩ := Finset.mem_filter.mp hi
    have hxy := max_le_iff.mp hiRad
    exact Finset.mem_filter.mpr ⟨(hE i).mpr ⟨Finset.mem_range.mp hiN, hxy.1.trans hF⟩, hxy.2⟩
  have hEmax : StripCount E y 1 ≤ Bh := by
    refine (Finset.card_le_card ?_).trans hhorizontal
    intro i hi
    obtain ⟨hiE, hy⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiN, hx⟩ := (hE i).mp hiE
    exact Finset.mem_filter.mpr ⟨(hD i).mpr ⟨hiN, hy⟩, hx⟩
  have hvertical := hcapV E y v hv hcv hEmin hEmax hEleft hEright
  refine (Finset.card_le_card ?_).trans hvertical
  intro i hi
  obtain ⟨hiN, hiRad⟩ := Finset.mem_filter.mp hi
  have hxy := max_le_iff.mp hiRad
  exact Finset.mem_filter.mpr ⟨(hE i).mpr ⟨Finset.mem_range.mp hiN, hxy.1.trans (le_max_left _ _)⟩,
    hxy.2.trans (le_max_left _ _)⟩

end BLBC
