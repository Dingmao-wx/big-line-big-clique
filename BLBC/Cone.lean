import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Set

namespace BLBC.Cone

abbrev Point := ℝ × ℝ

/-- A convex set contained between the two V-shaped bounds cannot meet both
open half-planes defined by the vertical axis. -/
theorem convex_v_bounds_impossible {S : Set Point} {c A : ℝ}
    (hc : 0 < c) (hconv : Convex ℝ S)
    (hbounds : ∀ z ∈ S, c * |z.1| ≤ z.2 ∧ z.2 ≤ A * |z.1|)
    {p q : Point} (hp : p ∈ S) (hq : q ∈ S) (hpl : p.1 < 0) (hqr : 0 < q.1) :
    False := by
  have hden : 0 < q.1 - p.1 := sub_pos.mpr (hpl.trans hqr)
  let a := q.1 / (q.1 - p.1)
  let b := -p.1 / (q.1 - p.1)
  have ha : 0 < a := div_pos hqr hden
  have hb : 0 < b := div_pos (neg_pos.mpr hpl) hden
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, ← sub_eq_add_neg, div_self (ne_of_gt hden)]
  have hpv : 0 < p.2 :=
    (mul_pos hc (abs_pos.mpr (ne_of_lt hpl))).trans_le (hbounds p hp).1
  have hqv : 0 < q.2 :=
    (mul_pos hc (abs_pos.mpr (ne_of_gt hqr))).trans_le (hbounds q hq).1
  let z := a • p + b • q
  have hz : z ∈ S := hconv hp hq ha.le hb.le hab
  have hzu : z.1 = 0 := by
    change a * p.1 + b * q.1 = 0
    dsimp [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply div_eq_zero_iff.mpr
    left
    ring
  have hzv : 0 < z.2 := add_pos (mul_pos ha hpv) (mul_pos hb hqv)
  have hupper := (hbounds z hz).2
  rw [hzu, abs_zero, mul_zero] at hupper
  exact (not_lt_of_ge hupper) hzv

/-- The direction with slope parameter $t$, rotated by $d$ quarter-turns. -/
def axis (d : Fin 4) (t : ℝ) : Point :=
  match d.val with
  | 0 => (1, t)
  | 1 => (-t, 1)
  | 2 => (-1, -t)
  | _ => (t, -1)

def dot (z e : Point) : ℝ := z.1 * e.1 + z.2 * e.2

def normal (e : Point) : Point := (-e.2, e.1)

def RaySlopes (S : Set Point) (d : Fin 4) (H : ℝ) : Set ℝ :=
  {t | ∃ r : ℝ, H < r ∧ r • axis d t ∈ S}

def FourTails (S : Set Point) (t : ℝ) : Prop :=
  ∀ (d : Fin 4) (H w : ℝ), 0 < w →
    ∃ z ∈ S, H < dot z (axis d t) ∧ |dot z (normal (axis d t))| < w

private def TailSlopes (S : Set Point) (d : Fin 4) (H w : ℝ) : Set ℝ :=
  {t | ∃ z ∈ S, H < dot z (axis d t) ∧ |dot z (normal (axis d t))| < w}

private theorem continuous_axis (d : Fin 4) : Continuous (axis d) := by
  fin_cases d
  · exact continuous_const.prodMk continuous_id
  · exact continuous_id.neg.prodMk continuous_const
  · exact continuous_const.prodMk continuous_id.neg
  · exact continuous_id.prodMk continuous_const

private theorem continuous_dot (z : Point) : Continuous (dot z) :=
  (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

private theorem continuous_normal : Continuous normal :=
  continuous_snd.neg.prodMk continuous_fst

private theorem isOpen_tailSlopes (S : Set Point) (d : Fin 4) (H w : ℝ) :
    IsOpen (TailSlopes S d H w) := by
  have heq : TailSlopes S d H w = ⋃ z : S,
      {t : ℝ | H < dot z.val (axis d t)} ∩ {t : ℝ | |dot z.val (normal (axis d t))| < w} := by
    ext t
    simp [TailSlopes, and_left_comm]
  rw [heq]
  apply isOpen_iUnion
  intro z
  exact
    (isOpen_lt continuous_const ((continuous_dot z.val).comp (continuous_axis d))).inter
      (isOpen_lt (((continuous_dot z.val).comp
        (continuous_normal.comp (continuous_axis d))).abs) continuous_const)

private theorem dot_axis_self (d : Fin 4) (t : ℝ) :
    dot (axis d t) (axis d t) = 1 + t ^ 2 := by
  fin_cases d <;> simp [axis, dot] <;> ring

private theorem dot_normal_self (e : Point) : dot e (normal e) = 0 := by
  simp only [dot, normal]
  ring

private theorem dot_smul_left (r : ℝ) (z e : Point) : dot (r • z) e = r * dot z e := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem raySlopes_subset_tailSlopes {S : Set Point} {d : Fin 4} {H w : ℝ}
    (hw : 0 < w) : RaySlopes S d (max H 0) ⊆ TailSlopes S d H w := by
  rintro t ⟨r, hr, hz⟩
  refine ⟨r • axis d t, hz, ?_, ?_⟩
  · have hr0 : 0 < r := (le_max_right H 0).trans_lt hr
    rw [dot_smul_left, dot_axis_self]
    have hradial : r ≤ r * (1 + t ^ 2) :=
      calc
        r = r * 1 := (mul_one r).symm
        _ ≤ r * (1 + t ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg t)) hr0.le
    exact (le_max_left H 0).trans_lt (hr.trans_le hradial)
  · rwa [dot_smul_left, dot_normal_self, mul_zero, abs_zero]

/-- Dense sets of arbitrarily distant ray directions give a dense set of slopes
admitting arbitrarily distant points in all four strip tails of every positive width. -/
theorem dense_four_tail_slopes {S : Set Point}
    (hray : ∀ (d : Fin 4) (H : ℝ), Dense (RaySlopes S d H)) :
    Dense {t : ℝ | FourTails S t} := by
  let U (i : Fin 4 × ℕ × ℕ) : Set ℝ :=
    TailSlopes S i.1 (i.2.1 : ℝ) (1 / (i.2.2 + 1 : ℝ))
  have hU : Dense (⋂ i, U i) := by
    apply dense_iInter_of_isOpen
    · intro i
      exact isOpen_tailSlopes _ _ _ _
    · intro i
      exact (hray i.1 _).mono (raySlopes_subset_tailSlopes (by positivity))
  apply hU.mono
  intro t ht d H w hw
  obtain ⟨m, hm⟩ := exists_nat_gt H
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw
  obtain ⟨z, hz, hlong, hwidth⟩ := mem_iInter.mp ht (d, m, n)
  exact ⟨z, hz, hm.trans hlong, hwidth.trans hn⟩

end BLBC.Cone
