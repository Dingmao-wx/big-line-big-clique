import BLBC.BoxBound

noncomputable section

open Finset

namespace BLBC

/-- An injective affine coordinate can refine any given strict affine ordering
on a finite cloud. -/
theorem refine_order (P : Cloud) {x : Point → ℝ} (hx : AffCoord x) :
    ∃ f, AffCoord f ∧ Set.InjOn f (P : Set Point) ∧
      ∀ p ∈ P, ∀ q ∈ P, x p < x q → f p < f q := by
  obtain ⟨u, hu, huinj⟩ := generic P
  let ratio (pq : Point × Point) : ℝ := (u pq.1 - u pq.2) / (x pq.2 - x pq.1)
  obtain ⟨B, hB⟩ := ((P ×ˢ P).finite_toSet.image ratio).bddAbove
  let L := max B 0 + 1
  have hL : B < L := (le_max_left B 0).trans_lt (lt_add_one _)
  let f (p : Point) := L * x p + u p
  have hf : AffCoord f := by
    intro p q a b hab
    simp only [f, hx p q a b hab, hu p q a b hab]
    ring
  have horder : ∀ p ∈ P, ∀ q ∈ P, x p < x q → f p < f q := by
    intro p hp q hq hpq
    have hr : ratio (p, q) ≤ B := hB ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, rfl⟩
    have hmul := (div_lt_iff₀ (sub_pos.mpr hpq)).mp (hr.trans_lt hL)
    dsimp [ratio] at hmul
    dsimp [f]
    nlinarith only [hmul]
  refine ⟨f, hf, ?_, horder⟩
  intro p hp q hq hfpq
  have hxEq : x p = x q := by
    apply le_antisymm
    · exact le_of_not_gt fun h => (horder q hq p hp h).ne hfpq.symm
    · exact le_of_not_gt fun h => (horder p hp q hq h).ne hfpq
  apply huinj hp hq
  dsimp [f] at hfpq
  rw [hxEq] at hfpq
  exact add_left_cancel hfpq

/-- A closed slab containing two different refined coordinate values is
also a closed slab of the refined coordinate, with distinct endpoints. -/
theorem refine_slabs {P : Cloud} {x f : Point → ℝ}
    (h : ∀ p ∈ P, ∀ q ∈ P, x p < x q → f p < f q)
    {a b : ℝ} {p q : Point} (hp : p ∈ slab P x a b) (hq : q ∈ slab P x a b)
    (hne : f p ≠ f q) : ∃ a' b' : ℝ, a' < b' ∧ slab P f a' b' = slab P x a b := by
  let D := slab P x a b
  obtain ⟨l, hl, hmin⟩ := exists_min_image D f ⟨p, hp⟩
  obtain ⟨r, hr, hmax⟩ := exists_max_image D f ⟨p, hp⟩
  have hlt : f l < f r := by
    apply lt_of_not_ge
    intro hle
    exact hne (le_antisymm
      ((hmax p hp).trans (hle.trans (hmin q hq)))
      ((hmax q hq).trans (hle.trans (hmin p hp))))
  obtain ⟨hlP, hla, _⟩ := mem_filter.mp hl
  obtain ⟨hrP, _, hrb⟩ := mem_filter.mp hr
  refine ⟨f l, f r, hlt, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨hzP, hzl, hzr⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hzP, ?_, ?_⟩
    · apply le_of_not_gt
      intro hza
      exact (not_lt_of_ge hzl) (h z hzP l hlP (hza.trans_le hla))
    · apply le_of_not_gt
      intro hzb
      exact (not_lt_of_ge hzr) (h r hrP z hzP (hrb.trans_lt hzb))
  · intro hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1, hmin z hz, hmax z hz⟩

end BLBC
