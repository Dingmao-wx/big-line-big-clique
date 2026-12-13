import BLBC.Thin
import BLBC.LocalMatch
import BLBC.OrderCut
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Filter Finset
namespace BLBC

/-- An indexed cloud records multiplicities by using distinct indices at a site. -/
abbrev Sites := ℕ → Point

structure Regular (m : ℕ) (X : Sites) : Prop where
  local_fin : ∀ B : ℝ, {i | |(X i).1| ≤ B ∧ |(X i).2| ≤ B}.Finite
  cap : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∀ A : Finset ℕ,
    (∀ i ∈ A, a*(X i).1+b*(X i).2=c) → A.card ≤ m
  directions : ∀ (d : Fin 4) (H : ℝ), Dense (Cone.RaySlopes (Set.range X) d H)

/-- Central rectangle bounds are inclusive, both edges avoid every index. -/
structure Box (m : ℕ) (X : Sites) where
  t : ℝ
  R : ℝ
  w : ℝ
  length_pos : 0 < R
  width_pos : 0 < w
  long_edge : ∀ i, |V t (X i)| ≠ w
  short_edge : ∀ i, |U t (X i)| ≠ R
  four : Cone.FourTails (Set.range X) t
  count : ∃ A : Finset ℕ, (∀ i, i ∈ A ↔ |V t (X i)| ≤ w ∧ |U t (X i)| ≤ R) ∧
    m+1 ≤ A.card ∧ A.card ≤ 3*m

def Box.scale {m : ℕ} {X : Sites} (b : Box m X) (p : Point) : Point :=
  (U b.t p / b.R, V b.t p / b.w)

theorem Box.scale_zero {m : ℕ} {X : Sites} (b : Box m X) : b.scale 0 = 0 := by
  simp [scale,U,V]

theorem strip_infinite {X : Sites} {t w : ℝ} (hw : 0 < w)
    (ht : Cone.FourTails (Set.range X) t) :
    {i | |V t (X i)| ≤ w}.Infinite := by
  intro hf
  obtain ⟨H,hH⟩ := (hf.image (fun i => U t (X i))).bddAbove
  obtain ⟨z,⟨i,rfl⟩,hl,hv⟩ := ht 0 H w hw
  change H < (X i).1 * 1 + (X i).2 * t at hl
  change |(X i).1 * (-t) + (X i).2 * 1| < w at hv
  have hi : |V t (X i)| ≤ w := by
    rw [show V t (X i) = (X i).1 * (-t) + (X i).2 * 1 by unfold V; ring]
    exact hv.le
  have := hH (show U t (X i) ∈ (fun i => U t (X i)) '' {i | |V t (X i)| ≤ w}
    from ⟨i,hi,rfl⟩)
  unfold U at this
  linarith

theorem Regular.ties {m : ℕ} {X : Sites} (h : Regular m X) (t r : ℝ)
    (A : Finset ℕ) (ha : ∀ i ∈ A, |U t (X i)| = r) : A.card ≤ 2*m := by
  have h₁ := h.cap 1 t r (.inl one_ne_zero) (A.filter fun i => 0 ≤ U t (X i)) (by
    intro i hi
    obtain ⟨hi,hpos⟩ := mem_filter.mp hi
    simpa [U,abs_of_nonneg hpos] using (abs_of_nonneg hpos).symm.trans (ha i hi))
  have h₂ := h.cap 1 t (-r) (.inl one_ne_zero) (A.filter fun i => ¬0 ≤ U t (X i)) (by
    intro i hi
    obtain ⟨hi,hneg⟩ := mem_filter.mp hi
    have e := ha i hi
    rw [abs_of_neg (lt_of_not_ge hneg)] at e
    unfold U at e
    linarith)
  let B := A.filter fun i => 0 ≤ U t (X i)
  let C := A.filter fun i => ¬0 ≤ U t (X i)
  have hA : A ⊆ B ∪ C := by
    intro i hi
    by_cases h : 0 ≤ U t (X i)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  exact (card_le_card hA).trans ((card_union_le B C).trans (by
    rw [two_mul]; exact Nat.add_le_add h₁ h₂))

theorem Regular.near {m : ℕ} {X : Sites} (h : Regular m X) {p : Point}
    {s ε : ℝ} (hp : V s p = 0) (he : 0 < ε) :
    ∃ b : Box m X, |(b.scale p).1| < ε ∧ |(b.scale p).2| < ε := by
  let L := |U s p|/ε+1
  have hL : 0 < L := by unfold L; positivity
  have hLp : |U s p| < ε*L := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (lt_add_one _)
  obtain ⟨t,w,hw,ht,hl,hv,havoid,hsmall⟩ :=
    thin_slope h.local_fin hp he hL hLp (Cone.dense_four_tail_slopes h.directions)
  have hcap : ∀ A : Finset ℕ, (∀ i ∈ A, |V t (X i)| ≤ w ∧ |U t (X i)| ≤ L) →
      A.card ≤ m := by
    intro A ha
    apply h.cap (-s) 1 0 (.inr one_ne_zero)
    intro i hi
    have h0 := hsmall i (ha i hi).2 (ha i hi).1
    unfold V at h0
    linarith
  obtain ⟨R,hR,hedge,hcnt⟩ :=
    radial_cut (f := fun i => |U t (X i)|) (D := {i | |V t (X i)| ≤ w})
      (fun r => uv_finite h.local_fin t r w) (strip_infinite hw ht) (h.ties t) hcap
  have hR0 := hL.trans hR
  refine ⟨⟨t,R,w,hR0,hw,havoid,hedge,ht,hcnt⟩,?_⟩
  change |U t p / R| < ε ∧ |V t p / w| < ε
  rw [abs_div,abs_of_pos hR0,abs_div,abs_of_pos hw,div_lt_iff₀ hR0,div_lt_iff₀ hw]
  exact ⟨hl.trans (mul_lt_mul_of_pos_left hR he),hv⟩

/-- The local compactness / inheritance hypothesis. No assertion about multiplicity
or convergence to zero is part of it. The output only matches points in the unit box. -/
def Stable (m : ℕ) (F : Set Sites) : Prop :=
  ∀ X ∈ F, ∀ b : ℕ → Box m X, ∃ Y ∈ F, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    LocalMatch (fun n i => (b (φ n)).scale (X i)) Y

theorem Regular.off_axis {m : ℕ} {X : Sites} (h : Regular m X) :
    ∃ i s, X i ≠ 0 ∧ V s (X i) = 0 := by
  obtain ⟨t,r,hr,iz⟩ := (h.directions 0 0).nonempty
  obtain ⟨i,hi⟩ := iz
  refine ⟨i,t,?_,?_⟩
  · intro hz
    have he := congrArg Prod.fst (hz.symm.trans hi)
    change (0 : ℝ) = r*1 at he
    linarith
  · rw [hi]
    change r*t-t*(r*1)=0
    ring

theorem growth {F : Set Sites} {m : ℕ} (hreg : ∀ X ∈ F, Regular m X)
    (hstab : Stable m F) {X : Sites} (hX : X ∈ F) (A : Finset ℕ)
    (ha : ∀ i ∈ A, X i = 0) :
    ∃ Y ∈ F, ∃ B : Finset ℕ, B.card = A.card+1 ∧ ∀ i ∈ B, Y i = 0 := by
  obtain ⟨i,s,hne,hs⟩ := (hreg X hX).off_axis
  have hi : i ∉ A := fun h => hne (ha i h)
  have hb (n : ℕ) := (hreg X hX).near hs (show 0 < 1/((n:ℝ)+1) by positivity)
  choose b h₁ h₂ using hb
  obtain ⟨Y,hY,φ,hφ,hm⟩ := hstab X hX b
  refine ⟨Y,hY,?_⟩
  rw [← card_insert_of_not_mem hi]
  apply match_zero hm ((hreg Y hY).local_fin 1)
  intro ε he
  have hlim : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn
  intro j hj
  rcases mem_insert.mp hj with rfl|hj'
  · exact ⟨(h₁ _).trans hn,(h₂ _).trans hn⟩
  · simp [ha j hj',Box.scale_zero,he]

theorem no_regular_stable_family {F : Set Sites} {m : ℕ}
    (hne : F.Nonempty) (hreg : ∀ X ∈ F, Regular m X) (hstab : Stable m F) : False := by
  have attain (q : ℕ) : ∃ X ∈ F, ∃ A : Finset ℕ, A.card=q ∧ ∀ i ∈ A, X i = 0 := by
    induction q with
    | zero =>
      obtain ⟨X,hX⟩ := hne
      exact ⟨X,hX,∅,rfl,by simp⟩
    | succ q ih =>
      obtain ⟨X,hX,A,ha,h0⟩ := ih
      rw [← ha]
      exact growth hreg hstab hX A h0
  obtain ⟨X,hX,A,ha,h0⟩ := attain (m+1)
  have hc := (hreg X hX).cap 1 0 0 (.inl one_ne_zero) A (by
    intro i hi; simp [h0 i hi])
  omega

end BLBC

