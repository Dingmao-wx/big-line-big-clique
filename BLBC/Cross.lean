import BLBC.Triples

noncomputable section

open Finset

namespace BLBC

/-- Each initial point contributes at least one blocked endpoint pair per
N-point block of B. Choose a single blocker for each pair. -/
theorem cross_block {P A B : Cloud} {k l N : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (ha : A ⊆ P) (hB : ClosedIn B P) (hab : Disjoint A B) :
    ∃ T : Finset PointTriple, A.card * (B.card / N) ≤ T.card ∧
      (∀ t ∈ T, CollinearTripleIn P t ∧ t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ P ∧
        t.2.2 ∈ openSegment ℝ t.1 t.2.1) ∧
      Set.InjOn (fun t : PointTriple => (t.1, t.2.1)) (T : Set PointTriple) := by
  classical
  let M := B.card / N
  let E := (A ×ˢ B).filter (fun pq => ¬ Sees P pq.1 pq.2)
  have hE (pq : Point × Point) (hpq : pq ∈ E) :
      pq.1 ∈ A ∧ pq.2 ∈ B ∧ ¬ Sees P pq.1 pq.2 := by
    obtain ⟨hprod, hblock⟩ := mem_filter.mp hpq
    exact ⟨(mem_product.mp hprod).1, (mem_product.mp hprod).2, hblock⟩
  have hrow (p : Point) (hp : p ∈ A) : M ≤ (E.filter (fun pq => pq.1 = p)).card := by
    have hpB : p ∉ B := fun h => (disjoint_left.mp hab) hp h
    obtain ⟨F, hF, hFc, hblocked⟩ :=
      exterior_blocks ih hb (ha hp) M B hB hpB (Nat.div_mul_le_self B.card N)
    rw [← hFc]
    refine card_le_card_of_injOn (fun q => (p, q)) ?_ ?_
    · intro q hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp, hF hq⟩, hblocked q hq⟩, rfl⟩
    · intro q _ q' _ he
      exact congrArg Prod.snd he
  have hcount : A.card * M ≤ E.card := calc
    _ = ∑ _p ∈ A, M := by simp [nsmul_eq_mul]
    _ ≤ ∑ p ∈ A, (E.filter (fun pq => pq.1 = p)).card := sum_le_sum hrow
    _ = _ := (card_eq_sum_card_fiberwise (fun pq hpq => (hE pq hpq).1)).symm
  have hex (pq : Point × Point) (hpq : pq ∈ E) : ∃ z ∈ P, z ∈ openSegment ℝ pq.1 pq.2 := by
    by_contra! h
    exact (hE pq hpq).2.2 h
  let pick (pq : Point × Point) : Point :=
    if h : pq ∈ E then Classical.choose (hex pq h) else 0
  let triple (pq : Point × Point) : PointTriple := (pq.1, pq.2, pick pq)
  let T := E.image triple
  have hTcard : T.card = E.card :=
    card_image_of_injective _ (fun _ _ he => congrArg (fun t : PointTriple => (t.1, t.2.1)) he)
  refine ⟨T, hcount.trans_eq hTcard.symm, ?_, ?_⟩
  · intro t ht
    obtain ⟨pq, hpq, rfl⟩ := mem_image.mp ht
    obtain ⟨hp, hq, _⟩ := hE pq hpq
    have hne : pq.1 ≠ pq.2 := fun he => disjoint_left.mp hab hp (he.symm ▸ hq)
    have ⟨hz, hs⟩ : pick pq ∈ P ∧ pick pq ∈ openSegment ℝ pq.1 pq.2 := by
      simpa only [pick, dif_pos hpq] using Classical.choose_spec (hex pq hpq)
    exact ⟨collinearTripleIn_of_blocker (ha hp) (hB.sub hq) hz hne hs, hp, hq, hz, hs⟩
  · intro t ht t' ht' he
    obtain ⟨pq, _, rfl⟩ := mem_image.mp ht
    obtain ⟨pq', _, rfl⟩ := mem_image.mp ht'
    exact congrArg triple he

/-- A family of collinear triples has at most l triples per allowed pair of
points in two specified roles. -/
theorem pair_maps_to_bound {P : Cloud} {T : Finset PointTriple} {l : ℕ}
    (hline : ¬ BigLine P l) (hT : ∀ t ∈ T, CollinearTripleIn P t)
    {i j : Fin 3} (hij : i ≠ j) (D : Finset (Point × Point))
    (hD : ∀ t ∈ T, (triplePoint t i, triplePoint t j) ∈ D) :
    T.card ≤ l * D.card := by
  have h : T.card ≤ (l - 3) * D.card := by
    apply card_le_mul_card_image_of_maps_to (f := fun t => (triplePoint t i, triplePoint t j)) hD
    rintro ⟨x, y⟩ _
    exact triple_fiber_card_le hline hT hij x y
  exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le l 3))

theorem pair_filter_bound {P : Cloud} {T : Finset PointTriple} {l : ℕ}
    (hline : ¬ BigLine P l) (hT : ∀ t ∈ T, CollinearTripleIn P t)
    {i j : Fin 3} (hij : i ≠ j) (D : Finset (Point × Point)) :
    (T.filter (fun t => (triplePoint t i, triplePoint t j) ∈ D)).card ≤ l * D.card :=
  pair_maps_to_bound hline (fun t ht => hT t (mem_filter.mp ht).1) hij D
    (fun _ ht => (mem_filter.mp ht).2)

theorem pair_image_bound {P : Cloud} {T : Finset PointTriple} {l : ℕ}
    (hline : ¬ BigLine P l) (hT : ∀ t ∈ T, CollinearTripleIn P t)
    {i j : Fin 3} (hij : i ≠ j) :
    T.card ≤ l * (T.image (fun t => (triplePoint t i, triplePoint t j))).card :=
  pair_maps_to_bound hline hT hij _ (fun _ ht => mem_image_of_mem _ ht)

end BLBC
