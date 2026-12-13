import BLBC.NearPairs

noncomputable section

open Finset

namespace BLBC

/-- The number of blocked endpoint pairs with a blocker separated from both
endpoints in rank is at least the number of initial points times n. -/
theorem fan_count_many {P A B : Cloud} {k l N n : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (ha : A ⊆ P) (hB : ClosedIn B P) (hn : 1 ≤ n)
    (hsize : A.card = B.card) (hbig : (10 * l + 10) * n * N ≤ A.card)
    (r : Point → ℕ) (hr : Set.InjOn r (P : Set Point))
    (hbefore : ∀ p ∈ A, ∀ q ∈ B, r p < r q)
    (hbet : ∀ p ∈ A, ∀ q ∈ B, ∀ z ∈ P, z ∈ openSegment ℝ p q → r p < r z ∧ r z < r q) :
    ∃ T : Finset PointTriple, A.card * n ≤ T.card ∧
      (∀ t ∈ T, t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ P ∧ t.2.2 ∈ openSegment ℝ t.1 t.2.1 ∧
        r t.1 + n ≤ r t.2.2 ∧ r t.2.2 + n ≤ r t.2.1) ∧
      Set.InjOn (fun t : PointTriple => (t.1, t.2.1)) (T : Set PointTriple) := by
  classical
  let count := (10 * l + 10) * n
  let E := (A ×ˢ B).filter (fun pq => ¬ Sees P pq.1 pq.2)
  have hE (pq : Point × Point) (hpq : pq ∈ E) :
      pq.1 ∈ A ∧ pq.2 ∈ B ∧ ¬ Sees P pq.1 pq.2 := by
    obtain ⟨hprod, hblock⟩ := mem_filter.mp hpq
    obtain ⟨hp, hq⟩ := mem_product.mp hprod
    exact ⟨hp, hq, hblock⟩
  have hrow (p : Point) (hp : p ∈ A) :
      count ≤ (E.filter (fun pq => pq.1 = p)).card := by
    have hpB : p ∉ B := fun hpB => (lt_irrefl _) (hbefore p hp p hpB)
    obtain ⟨F, hF, hFc, hblocked⟩ :=
      exterior_blocks ih hb (ha hp) count B hB hpB (hbig.trans_eq hsize)
    rw [← hFc]
    refine card_le_card_of_injOn (fun q => (p, q)) ?_ ?_
    · intro q hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp, hF hq⟩, hblocked q hq⟩, rfl⟩
    · intro x _ y _ hxy
      exact congrArg Prod.snd hxy
  have hcount : A.card * count ≤ E.card := calc
    _ = ∑ p ∈ A, count := by simp [nsmul_eq_mul]
    _ ≤ ∑ p ∈ A, (E.filter (fun pq => pq.1 = p)).card := Finset.sum_le_sum hrow
    _ = _ := (card_eq_sum_card_fiberwise (fun pq hpq => (hE pq hpq).1)).symm
  have hex (pq : Point × Point) (hpq : pq ∈ E) :
      ∃ z ∈ P, z ∈ openSegment ℝ pq.1 pq.2 := by
    by_contra! h
    exact (hE pq hpq).2.2 h
  let pick (pq : Point × Point) : Point :=
    if hpq : pq ∈ E then Classical.choose (hex pq hpq) else 0
  have hpick (pq : Point × Point) (hpq : pq ∈ E) :
      pick pq ∈ P ∧ pick pq ∈ openSegment ℝ pq.1 pq.2 := by
    simpa only [pick, dif_pos hpq] using Classical.choose_spec (hex pq hpq)
  let triple (pq : Point × Point) : PointTriple := (pq.1, pq.2, pick pq)
  let T := E.image triple
  have hTcard : T.card = E.card := card_image_of_injective _ (fun _ _ he =>
    Prod.ext (congrArg (fun t : PointTriple => t.1) he) (congrArg (fun t : PointTriple => t.2.1) he))
  have hTgeom (t : PointTriple) (ht : t ∈ T) :
      t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ P ∧ t.2.2 ∈ openSegment ℝ t.1 t.2.1 := by
    obtain ⟨pq, hpq, rfl⟩ := mem_image.mp ht
    exact ⟨(hE pq hpq).1, (hE pq hpq).2.1, hpick pq hpq⟩
  have hT (t : PointTriple) (ht : t ∈ T) : CollinearTripleIn P t := by
    obtain ⟨hp, hq, hz, hseg⟩ := hTgeom t ht
    exact collinearTripleIn_of_blocker (ha hp) (hB.sub hq) hz
      (fun he => (hbefore _ hp _ hq).ne (congrArg r he)) hseg
  have hTrank (t : PointTriple) (ht : t ∈ T) : r t.1 < r t.2.2 ∧ r t.2.2 < r t.2.1 := by
    obtain ⟨hp, hq, hz, hseg⟩ := hTgeom t ht
    exact hbet _ hp _ hq _ hz hseg
  let L := T.filter (fun t => r t.2.2 < r t.1 + n)
  let R := T.filter (fun t => r t.2.1 < r t.2.2 + n)
  let G := T \ (L ∪ R)
  have hL : L.card ≤ (l - 3) * A.card * (2 * n + 1) := by
    refine (card_le_card (t := T.filter fun t => triplePoint t 0 ∈ A ∧
      r (triplePoint t 0) ≤ r (triplePoint t 2) + n ∧
      r (triplePoint t 2) ≤ r (triplePoint t 0) + n) ?_).trans
      (near_cost hb.1 hT (show (0 : Fin 3) ≠ 2 by decide) hr A n)
    intro t ht
    obtain ⟨htT, hclose⟩ := mem_filter.mp ht
    have hlt := (hTrank t htT).1
    exact mem_filter.mpr ⟨htT, (hTgeom t htT).1, by change r t.1 ≤ r t.2.2 + n; omega, hclose.le⟩
  have hR : R.card ≤ (l - 3) * A.card * (2 * n + 1) := by
    rw [hsize]
    refine (card_le_card (t := T.filter fun t => triplePoint t 1 ∈ B ∧
      r (triplePoint t 1) ≤ r (triplePoint t 2) + n ∧
      r (triplePoint t 2) ≤ r (triplePoint t 1) + n) ?_).trans
      (near_cost hb.1 hT (show (1 : Fin 3) ≠ 2 by decide) hr B n)
    intro t ht
    obtain ⟨htT, hclose⟩ := mem_filter.mp ht
    have hlt := (hTrank t htT).2
    exact mem_filter.mpr ⟨htT, (hTgeom t htT).2.1, hclose.le, by change r t.2.2 ≤ r t.2.1 + n; omega⟩
  have hcost : (l - 3) * A.card * (2 * n + 1) ≤ 3 * l * n * A.card := calc
    _ ≤ l * A.card * (3 * n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (by omega)
    _ = _ := by ring
  have hbudget : A.card * n + 3 * l * n * A.card + 3 * l * n * A.card ≤ A.card * count := calc
    _ = (1 + 3 * l + 3 * l) * n * A.card := by ring
    _ ≤ (10 * l + 10) * n * A.card :=
      Nat.mul_le_mul_right A.card (Nat.mul_le_mul_right n (by omega))
    _ = _ := by dsimp [count]; ring
  have hsplit : T.card ≤ G.card + (L.card + R.card) :=
    (card_le_card_sdiff_add_card (s := T) (t := L ∪ R)).trans
      (Nat.add_le_add_left (card_union_le _ _) _)
  have hgood : A.card * n ≤ G.card := by
    rw [hTcard] at hsplit
    have hLc := hL.trans hcost
    have hRc := hR.trans hcost
    omega
  have hGsub : G ⊆ T := fun _ ht => (mem_sdiff.mp ht).1
  refine ⟨G, hgood, ?_, ?_⟩
  · intro t ht
    obtain ⟨htT, hout⟩ := mem_sdiff.mp ht
    obtain ⟨hp, hq, hz, hseg⟩ := hTgeom t htT
    have hnL : ¬ r t.2.2 < r t.1 + n :=
      fun h => hout (mem_union_left _ (mem_filter.mpr ⟨htT, h⟩))
    have hnR : ¬ r t.2.1 < r t.2.2 + n :=
      fun h => hout (mem_union_right _ (mem_filter.mpr ⟨htT, h⟩))
    exact ⟨hp, hq, hz, hseg, le_of_not_gt hnL, le_of_not_gt hnR⟩
  · intro t ht t' ht' hends
    obtain ⟨pq, _, rfl⟩ := mem_image.mp (hGsub ht)
    obtain ⟨pq', _, rfl⟩ := mem_image.mp (hGsub ht')
    exact congrArg triple hends

/-- Some point in A has at least n distinct blocked targets in B whose blockers
are separated in rank from both endpoints. -/
theorem fan_count {P A B : Cloud} {k l N n : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (ha : A ⊆ P) (hB : ClosedIn B P) (hn : 1 ≤ n)
    (hsize : A.card = B.card) (hbig : (10 * l + 10) * n * N ≤ A.card)
    (hapos : 0 < A.card) (r : Point → ℕ) (hr : Set.InjOn r (P : Set Point))
    (hbefore : ∀ p ∈ A, ∀ q ∈ B, r p < r q)
    (hbet : ∀ p ∈ A, ∀ q ∈ B, ∀ z ∈ P, z ∈ openSegment ℝ p q → r p < r z ∧ r z < r q) :
    ∃ p ∈ A, ∃ Q : Cloud, Q ⊆ B ∧ n ≤ Q.card ∧
      ∀ q ∈ Q, ∃ z ∈ P, z ∈ openSegment ℝ p q ∧ r p + n ≤ r z ∧ r z + n ≤ r q := by
  classical
  obtain ⟨G, hgood, hGeom, hEnds⟩ := fan_count_many ih hb ha hB hn hsize hbig r hr hbefore hbet
  let size (p : Point) := (G.filter (fun t => t.1 = p)).card
  obtain ⟨p, hp, hmax⟩ := A.exists_max_image size (card_pos.mp hapos)
  have hmaxcount : G.card ≤ A.card * size p := calc
    _ = ∑ x ∈ A, size x :=
      card_eq_sum_card_fiberwise (fun t ht => (hGeom t ht).1)
    _ ≤ ∑ _x ∈ A, size p := Finset.sum_le_sum hmax
    _ = _ := by simp [nsmul_eq_mul]
  have hpn : n ≤ size p := Nat.le_of_mul_le_mul_left (hgood.trans hmaxcount) hapos
  let F := G.filter (fun t => t.1 = p)
  let Q := F.image (fun t => t.2.1)
  have hQcard : Q.card = size p := by
    apply card_image_of_injOn
    intro t ht t' ht' hsecond
    obtain ⟨htG, ht₁⟩ := mem_filter.mp ht
    obtain ⟨ht'G, ht'₁⟩ := mem_filter.mp ht'
    exact hEnds htG ht'G (Prod.ext (ht₁.trans ht'₁.symm) hsecond)
  refine ⟨p, hp, Q, ?_, hpn.trans_eq hQcard.symm, ?_⟩
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
    exact (hGeom t (mem_filter.mp ht).1).2.1
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
    obtain ⟨htG, he⟩ := mem_filter.mp ht
    obtain ⟨_, _, hz, hseg, hleft, hright⟩ := hGeom t htG
    exact ⟨t.2.2, hz, he ▸ hseg, he ▸ hleft, hright⟩

end BLBC
