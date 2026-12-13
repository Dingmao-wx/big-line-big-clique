import BLBC.Small
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

noncomputable section

open Finset

namespace BLBC

/-- The possible third points on the line determined by two distinct points. -/
def collinearThirds (P : Cloud) (x y : Point) : Cloud :=
  P.filter fun z => z ≠ x ∧ z ≠ y ∧ area x y z = 0

@[simp] theorem mem_collinearThirds {P : Cloud} {x y z : Point} :
    z ∈ collinearThirds P x y ↔ z ∈ P ∧ z ≠ x ∧ z ≠ y ∧ area x y z = 0 := by
  simp [collinearThirds]

/-- The two fixed points already occupy two of the at most ℓ - 1 line positions. -/
theorem collinearThirds_card_le {P : Cloud} {ℓ : ℕ} (hline : ¬ BigLine P ℓ)
    {x y : Point} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) :
    (collinearThirds P x y).card ≤ ℓ - 3 := by
  let S := collinearThirds P x y
  have hxS : x ∉ S := by simp [S]
  have hyS : y ∉ S := by simp [S]
  have hxyS : x ∉ insert y S := by simp [hxy, hxS]
  have hsub : insert x (insert y S) ⊆ P :=
    insert_subset hx (insert_subset hy (filter_subset _ _))
  have hall : ∀ z ∈ insert x (insert y S), area x y z = 0 := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · simp [area]
    · simp [area]
    · exact (mem_collinearThirds.mp hz).2.2.2
  have hcard := line_of_area hsub hxy hall
  rw [card_insert_of_not_mem hxyS, card_insert_of_not_mem hyS] at hcard
  have hlt : S.card + 1 + 1 < ℓ := lt_of_not_ge fun h => hline (hcard.mono h)
  change S.card ≤ ℓ - 3
  omega

abbrev PointTriple := Point × Point × Point

/-- Select one of the three roles of an ordered point triple. -/
def triplePoint (t : PointTriple) (i : Fin 3) : Point :=
  match i.val with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

/-- Three distinct collinear points from the ambient cloud. -/
structure CollinearTripleIn (P : Cloud) (t : PointTriple) : Prop where
  mem : ∀ i, triplePoint t i ∈ P
  injective : Function.Injective (triplePoint t)
  area_zero : area t.1 t.2.1 t.2.2 = 0

private theorem area_swap (x y z : Point) : area y x z = -area x y z := by
  unfold area
  ring

theorem CollinearTripleIn.area_zero_roles {P : Cloud} {t : PointTriple}
    (ht : CollinearTripleIn P t) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : area (triplePoint t i) (triplePoint t j) (triplePoint t k) = 0 := by
  have hxyz : area t.1 t.2.1 t.2.2 = 0 := ht.area_zero
  have hyzx := (area_cycle t.1 t.2.1 t.2.2).symm.trans hxyz
  have hzxy := (area_cycle t.2.1 t.2.2 t.1).symm.trans hyzx
  have hyxz : area t.2.1 t.1 t.2.2 = 0 := by rw [area_swap, hxyz, neg_zero]
  have hxzy : area t.1 t.2.2 t.2.1 = 0 := by rw [area_swap, hzxy, neg_zero]
  have hzyx : area t.2.2 t.2.1 t.1 = 0 := by rw [area_swap, hyzx, neg_zero]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [triplePoint]

/-- A geometric blocker gives a collinear triple in endpoint, endpoint, blocker order. -/
theorem collinearTripleIn_of_blocker {P : Cloud} {x y z : Point}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hxy : x ≠ y)
    (hbetween : z ∈ openSegment ℝ x y) : CollinearTripleIn P (x, y, z) := by
  have hxz : x ≠ z := by
    intro h
    subst z
    exact hxy (left_mem_openSegment_iff.mp hbetween)
  have hyz : y ≠ z := by
    intro h
    subst z
    exact hxy (right_mem_openSegment_iff.mp hbetween)
  constructor
  · intro i
    fin_cases i <;> assumption
  · intro i j heq
    fin_cases i <;> fin_cases j <;>
      simp_all [triplePoint, Ne.symm hxy, Ne.symm hxz, Ne.symm hyz]
  · rw [openSegment_symm] at hbetween
    obtain ⟨a, b, _, _, hab, rfl⟩ := hbetween
    rw [area_cycle x y, area_mix y x _ _ _ hab]
    simp [area]

private theorem exists_remaining_role :
    ∀ i j : Fin 3, i ≠ j →
      ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by
  decide

/-- Fixing the points in any two distinct roles bounds the number of selected
triples by the number of possible third points on their common line. -/
theorem triple_fiber_card_le {P : Cloud} {T : Finset PointTriple} {ℓ : ℕ}
    (hline : ¬ BigLine P ℓ) (hT : ∀ t ∈ T, CollinearTripleIn P t)
    {i j : Fin 3} (hij : i ≠ j) (x y : Point) :
    (T.filter fun t => (triplePoint t i, triplePoint t j) = (x, y)).card ≤ ℓ - 3 := by
  let F := T.filter fun t => (triplePoint t i, triplePoint t j) = (x, y)
  change F.card ≤ ℓ - 3
  by_cases hF : F.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hF
    obtain ⟨ht₀T, ht₀eq⟩ := mem_filter.mp ht₀
    obtain ⟨hx₀, hy₀⟩ := Prod.mk.inj ht₀eq
    have ht₀' := hT t₀ ht₀T
    have hx : x ∈ P := hx₀ ▸ ht₀'.mem i
    have hy : y ∈ P := hy₀ ▸ ht₀'.mem j
    have hxy : x ≠ y := hx₀ ▸ hy₀ ▸ ht₀'.injective.ne hij
    obtain ⟨k, hik, hjk, hcover⟩ := exists_remaining_role i j hij
    refine (card_le_card_of_injOn (triplePoint · k) ?_ ?_).trans
      (collinearThirds_card_le hline hx hy hxy)
    · intro t ht
      obtain ⟨htT, hteq⟩ := mem_filter.mp ht
      obtain ⟨hxi, hyj⟩ := Prod.mk.inj hteq
      have ht' := hT t htT
      refine mem_collinearThirds.mpr ⟨ht'.mem k, ?_, ?_, ?_⟩
      · exact hxi ▸ ht'.injective.ne hik.symm
      · exact hyj ▸ ht'.injective.ne hjk.symm
      · exact hxi ▸ hyj ▸ ht'.area_zero_roles hij hik hjk
    · intro t ht t' ht' hk
      obtain ⟨hxi, hyj⟩ := Prod.mk.inj (mem_filter.mp ht).2
      obtain ⟨hxi', hyj'⟩ := Prod.mk.inj (mem_filter.mp ht').2
      have hall r : triplePoint t r = triplePoint t' r := by
        rcases hcover r with rfl | rfl | rfl
        · exact hxi.trans hxi'.symm
        · exact hyj.trans hyj'.symm
        · exact hk
      exact Prod.ext (hall 0) (Prod.ext (hall 1) (hall 2))
  · rw [not_nonempty_iff_eq_empty.mp hF, card_empty]
    exact Nat.zero_le _

/-- The finite pair marginal on a rectangle A × B, for any two distinct roles. -/
theorem triple_marginal_card_le {P : Cloud} {T : Finset PointTriple} {ℓ : ℕ}
    (hline : ¬ BigLine P ℓ) (hT : ∀ t ∈ T, CollinearTripleIn P t)
    {i j : Fin 3} (hij : i ≠ j) (A B : Cloud) :
    (T.filter fun t => triplePoint t i ∈ A ∧ triplePoint t j ∈ B).card ≤
      (ℓ - 3) * A.card * B.card := by
  let U := T.filter fun t => triplePoint t i ∈ A ∧ triplePoint t j ∈ B
  have hU : U.card ≤ (ℓ - 3) * (A ×ˢ B).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun t => (triplePoint t i, triplePoint t j))
    · intro t ht
      exact mem_product.mpr (mem_filter.mp ht).2
    · rintro ⟨x, y⟩ _
      refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
      exact triple_fiber_card_le hline hT hij x y
  simpa only [card_product, Nat.mul_assoc] using hU

end BLBC
