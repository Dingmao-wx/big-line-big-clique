import BLBC.Cross

noncomputable section

open Finset

namespace BLBC

/-- Select far blocker edges and bound both degrees by the endpoint cloud size. -/
theorem fan_edges {P A Q Z C : Cloud} {X : Point → ℝ} {k l N L : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (ha : A ⊆ P) (hq : ClosedIn Q P) (hx : AffCoord X)
    (ho : ∀ p ∈ A, ∀ q ∈ Q, X p < X q)
    (hz : ∀ p ∈ A, ∀ q ∈ Q, ∀ z ∈ P, z ∈ openSegment ℝ p q → z ∈ Z ∨ z ∈ C)
    (hnear : ∀ p ∈ P, (P.filter fun z => X p ≤ X z ∧ X z ≤ 4 * X p).card ≤ L) :
    ∃ E : Finset (Point × Point),
      (∀ e ∈ E, e.1 ∈ A ∧ e.2 ∈ P ∧ e.2 ∈ Z ∧ 4 * X e.1 < X e.2 ∧
        ∃ q ∈ Q, e.2 ∈ openSegment ℝ e.1 q) ∧
      A.card * (Q.card / N) ≤ l * E.card + l * Q.card * C.card + l * P.card * L ∧
      (∀ p : Point, (E.filter fun e => e.1 = p).card ≤ l * Q.card) ∧
      (∀ z : Point, (E.filter fun e => e.2 = z).card ≤ l * Q.card) := by
  classical
  have hdis : Disjoint A Q := disjoint_left.mpr fun p hp hqp => lt_irrefl _ (ho p hp p hqp)
  obtain ⟨T, hcount, hT, _⟩ := cross_block ih hb ha hq hdis
  let G := T.filter fun t => t.2.2 ∉ C ∧ 4 * X t.1 < X t.2.2
  let TC := T.filter fun t => t.2.2 ∈ C
  let TN := T.filter fun t => X t.2.2 ≤ 4 * X t.1
  let pr (t : PointTriple) : Point × Point := (t.1, t.2.2)
  let E := G.image pr
  have hcol (S : Finset PointTriple) (hS : S ⊆ T) :
      ∀ t ∈ S, CollinearTripleIn P t := fun t ht => (hT t (hS ht)).1
  have hGsub : G ⊆ T := filter_subset _ _
  have hTC : TC.card ≤ l * Q.card * C.card := by
    have h := pair_maps_to_bound hb.1 (hcol TC (filter_subset _ _)) (i := 1) (j := 2)
      (by decide) (Q ×ˢ C) (fun t ht =>
        mem_product.mpr ⟨(hT t (mem_filter.mp ht).1).2.2.1, (mem_filter.mp ht).2⟩)
    simpa only [card_product, Nat.mul_assoc] using h
  let F (p : Point) : Cloud := P.filter fun z => X p ≤ X z ∧ X z ≤ 4 * X p
  let D := P.biUnion fun p => ({p} : Cloud) ×ˢ F p
  have hD : D.card ≤ P.card * L := calc
    _ ≤ ∑ p ∈ P, (F p).card := by
      simpa only [D, card_product, card_singleton, one_mul] using
        (card_biUnion_le (s := P) (t := fun p => ({p} : Cloud) ×ˢ F p))
    _ ≤ ∑ _p ∈ P, L := sum_le_sum hnear
    _ = _ := by simp [nsmul_eq_mul]
  have hTN : TN.card ≤ l * P.card * L := by
    have h := pair_maps_to_bound hb.1 (hcol TN (filter_subset _ _)) (i := 0) (j := 2)
      (by decide) D (by
        intro t ht
        obtain ⟨htT, htN⟩ := mem_filter.mp ht
        obtain ⟨_, hp, hq, hz, hs⟩ := hT t htT
        have hh := (coord_strict hx hs (ho _ hp _ hq)).1.le
        exact mem_biUnion.mpr ⟨t.1, ha hp,
          mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨hz, hh, htN⟩⟩⟩)
    exact h.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left l hD)
  have hG : G.card ≤ l * E.card :=
    pair_maps_to_bound hb.1 (hcol G hGsub) (i := 0) (j := 2) (by decide) E
      (fun t ht => mem_image_of_mem pr ht)
  have hpart : T.card ≤ G.card + TC.card + TN.card := by
    have hsub : T ⊆ G ∪ TC ∪ TN := by
      intro t ht
      by_cases hC : t.2.2 ∈ C
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, hC⟩))
      by_cases hX : X t.2.2 ≤ 4 * X t.1
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, hX⟩)
      · exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨ht, hC, lt_of_not_ge hX⟩))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  refine ⟨E, ?_, hcount.trans (hpart.trans (Nat.add_le_add (Nat.add_le_add hG hTC) hTN)), ?_, ?_⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    obtain ⟨_, hp, hq, hzP, hs⟩ := hT t (hGsub ht)
    obtain ⟨_, hC, hX⟩ := mem_filter.mp ht
    exact ⟨hp, hzP, (hz _ hp _ hq _ hzP hs).resolve_right hC, hX, t.2.1, hq, hs⟩
  · intro p
    let H := G.filter fun t => t.1 = p
    have hE : (E.filter fun e => e.1 = p).card ≤ H.card := by
      rw [show E = G.image pr from rfl, filter_image]
      exact card_image_le
    refine hE.trans ?_
    have h := pair_maps_to_bound hb.1 (hcol H ((filter_subset _ _).trans hGsub))
      (i := 0) (j := 1) (by decide) (({p} : Cloud) ×ˢ Q) (by
        intro t ht
        obtain ⟨hg, hp⟩ := mem_filter.mp ht
        exact mem_product.mpr ⟨mem_singleton.mpr hp, (hT t (hGsub hg)).2.2.1⟩)
    simpa only [card_product, card_singleton, one_mul] using h
  · intro z
    let H := G.filter fun t => t.2.2 = z
    have hE : (E.filter fun e => e.2 = z).card ≤ H.card := by
      rw [show E = G.image pr from rfl, filter_image]
      exact card_image_le
    refine hE.trans ?_
    have h := pair_maps_to_bound hb.1 (hcol H ((filter_subset _ _).trans hGsub))
      (i := 2) (j := 1) (by decide) (({z} : Cloud) ×ˢ Q) (by
        intro t ht
        obtain ⟨hg, hz⟩ := mem_filter.mp ht
        exact mem_product.mpr ⟨mem_singleton.mpr hz, (hT t (hGsub hg)).2.2.1⟩)
    simpa only [card_product, card_singleton, one_mul] using h

end BLBC
