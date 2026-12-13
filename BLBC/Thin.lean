import BLBC.Cone
import BLBC.Geometry
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section

open Set Finset

namespace BLBC

/-- The longitudinal coordinate for slope t, before normalization. -/
def U (t : ℝ) (p : Point) := p.1 + t * p.2

/-- The transverse coordinate for slope t, before normalization. -/
def V (t : ℝ) (p : Point) := p.2 - t * p.1

private theorem uv_sq (t : ℝ) (p : Point) :
    (U t p) ^ 2 + (V t p) ^ 2 = (1 + t ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
  unfold U V
  ring

private theorem point_box_le {t R w : ℝ} {p : Point}
    (hU : |U t p| ≤ R) (hV : |V t p| ≤ w) :
    |p.1| ≤ R + w ∧ |p.2| ≤ R + w := by
  have hR : 0 ≤ R := (abs_nonneg _).trans hU
  have hw : 0 ≤ w := (abs_nonneg _).trans hV
  have hsum : p.1 ^ 2 + p.2 ^ 2 ≤ (U t p) ^ 2 + (V t p) ^ 2 := by
    rw [uv_sq]
    nlinarith only [mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))]
  have hUsq : (U t p) ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR])
  have hVsq : (V t p) ^ 2 ≤ w ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hw])
  have hbox : p.1 ^ 2 + p.2 ^ 2 ≤ (R + w) ^ 2 := by
    nlinarith only [hsum, hUsq, hVsq, mul_nonneg hR hw]
  refine ⟨abs_le_of_sq_le_sq ?_ (add_nonneg hR hw), abs_le_of_sq_le_sq ?_ (add_nonneg hR hw)⟩
  · exact (le_add_of_nonneg_right (sq_nonneg p.2)).trans hbox
  · exact (le_add_of_nonneg_left (sq_nonneg p.1)).trans hbox

/-- Any bounded rectangle in the U,V coordinates contains only finitely many indices. -/
theorem uv_finite {X : ℕ → Point}
    (hfin : ∀ B : ℝ, {i | |(X i).1| ≤ B ∧ |(X i).2| ≤ B}.Finite) (t R w : ℝ) :
    {i | |V t (X i)| ≤ w ∧ |U t (X i)| ≤ R}.Finite :=
  (hfin (R + w)).subset fun _ hi => point_box_le hi.2 hi.1

private theorem continuous_abs_U (p : Point) : Continuous fun t => |U t p| :=
  (continuous_const.add (continuous_id.mul continuous_const)).abs

private theorem continuous_abs_V (p : Point) : Continuous fun t => |V t p| :=
  (continuous_const.sub (continuous_id.mul continuous_const)).abs

/-- Choose an axis with four populated strip ends and a thin strip whose
bounded central rectangle meets only indices on the original axis. -/
theorem thin_slope {X : ℕ → Point}
    (hfin : ∀ B : ℝ, {i | |(X i).1| ≤ B ∧ |(X i).2| ≤ B}.Finite)
    {p : Point} {s ε L : ℝ} (hp : V s p = 0) (he : 0 < ε) (hL : 0 < L)
    (hLp : |U s p| < ε * L) (hd : Dense {t : ℝ | Cone.FourTails (Set.range X) t}) :
    ∃ t w : ℝ, 0 < w ∧ Cone.FourTails (Set.range X) t ∧ |U t p| < ε * L ∧
      |V t p| < ε * w ∧ (∀ i, |V t (X i)| ≠ w) ∧
      ∀ i, |U t (X i)| ≤ L → |V t (X i)| ≤ w → V s (X i) = 0 := by
  let S := {i : ℕ | (|(X i).1| ≤ L + 1 ∧ |(X i).2| ≤ L + 1) ∧ V s (X i) ≠ 0}
  have hS : S.Finite := (hfin (L + 1)).subset fun _ hi => hi.1
  let distances := insert (min L 1) (hS.toFinset.image fun i => |V s (X i)|)
  obtain ⟨δ, hδmem, hδmin⟩ :=
    exists_min_image distances id ⟨min L 1, mem_insert_self _ _⟩
  have hδpos : 0 < δ := by
    rcases Finset.mem_insert.mp hδmem with hδ | hδ
    · rw [hδ, lt_min_iff]
      exact ⟨hL, zero_lt_one⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hδ
      exact abs_pos.mpr (hS.mem_toFinset.mp hi).2
  have hδle : δ ≤ 1 :=
    (show δ ≤ min L 1 from hδmin _ (mem_insert_self _ _)).trans (min_le_right _ _)
  let w₀ := δ / 2
  have hw₀ : 0 < w₀ := half_pos hδpos
  have hw₀le : w₀ ≤ 1 := (half_lt_self hδpos).le.trans hδle
  have hgap : ∀ i ∈ S, w₀ < |V s (X i)| := fun i hi =>
    (half_lt_self hδpos).trans_le
      (hδmin _ (mem_insert_of_mem (mem_image_of_mem _ (hS.mem_toFinset.mpr hi))))
  let D : Set ℝ :=
    {t | |U t p| < ε * L} ∩
      ({t | |V t p| < ε * (w₀ / 2)} ∩ ⋂ i ∈ S, {t | w₀ < |V t (X i)|})
  have hD : IsOpen D :=
    (isOpen_lt (continuous_abs_U p) continuous_const).inter
      ((isOpen_lt (continuous_abs_V p) continuous_const).inter
        (hS.isOpen_biInter fun i _ => isOpen_lt continuous_const (continuous_abs_V (X i))))
  have hs : s ∈ D := by
    refine ⟨hLp, ?_, Set.mem_iInter₂.mpr hgap⟩
    change |V s p| < ε * (w₀ / 2)
    rw [hp, abs_zero]
    exact mul_pos he (half_pos hw₀)
  obtain ⟨t, htD, htt⟩ := hd.inter_open_nonempty D hD ⟨s, hs⟩
  have hdw := (countable_range fun i => |V t (X i)|).dense_compl ℝ
  obtain ⟨w, hw, hwavoid⟩ :=
    hdw.inter_open_nonempty (Ioo (w₀ / 2) w₀) isOpen_Ioo
      (nonempty_Ioo.mpr (half_lt_self hw₀))
  refine ⟨t, w, (half_pos hw₀).trans hw.1, htt, htD.1, ?_, ?_, ?_⟩
  · exact htD.2.1.trans (mul_lt_mul_of_pos_left hw.1 he)
  · intro i hi
    exact hwavoid ⟨i, hi⟩
  · intro i hiU hiV
    by_contra hne
    have hbox := point_box_le hiU (hiV.trans (hw.2.le.trans hw₀le))
    have hiS : i ∈ S := ⟨hbox, hne⟩
    exact (not_lt_of_ge (hiV.trans hw.2.le)) (Set.mem_iInter₂.mp htD.2.2 i hiS)

end BLBC
