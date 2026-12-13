import BLBC.Cross

noncomputable section

open Finset

namespace BLBC

/-- Outside a controlled exceptional set, nearby blockers allow a cover by
height neighborhoods whose centers are pairwise separated. -/
theorem height_cover {P A Q C : Cloud} {Y : Point → ℝ} {k l N : ℕ} {r : ℝ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (ha : A ⊆ P) (hq : ClosedIn Q P) (hd : Disjoint A Q)
    (_hl : 1 ≤ l) (hn : 1 ≤ N) (hsize : 2 * N ≤ Q.card) (hr : 0 < r)
    (hc : ∀ p ∈ A, ∀ q ∈ Q, ∀ z ∈ P, z ∈ openSegment ℝ p q →
      z ∈ C ∨ |Y z - Y p| ≤ r) :
    ∃ B V : Cloud, B ⊆ A ∧ V ⊆ A ∧ B.card ≤ 4 * N * l * C.card ∧
      V.card * Q.card ≤ 4 * N * l * P.card ∧
      ∀ p ∈ A, p ∉ B → ∃ v ∈ V, |Y p - Y v| ≤ 2 * r := by
  classical
  let K := 4 * N * l
  let W (p : Point) := P.filter fun z => |Y z - Y p| ≤ r
  let B := A.filter fun p => K * (W p).card < Q.card
  have hB : B ⊆ A := filter_subset _ _
  obtain ⟨T, hcard, hT, _⟩ := cross_block ih hb (hB.trans ha) hq (hd.mono_left hB)
  let TC := T.filter fun t => t.2.2 ∈ C
  let TW := T.filter fun t => t.2.2 ∈ W t.1
  let D := B.biUnion fun p => ({p} : Cloud) ×ˢ W p
  have hcol (S : Finset PointTriple) (hS : S ⊆ T) :
      ∀ t ∈ S, CollinearTripleIn P t := fun t ht => (hT t (hS ht)).1
  have hTC : TC.card ≤ l * Q.card * C.card := by
    have h := pair_maps_to_bound hb.1 (hcol TC (filter_subset _ _)) (i := 1) (j := 2)
      (by decide) (Q ×ˢ C) (fun t ht =>
        mem_product.mpr ⟨(hT t (mem_filter.mp ht).1).2.2.1, (mem_filter.mp ht).2⟩)
    simpa only [card_product, Nat.mul_assoc] using h
  have hTW : TW.card ≤ l * D.card :=
    pair_maps_to_bound hb.1 (hcol TW (filter_subset _ _)) (i := 0) (j := 2)
      (by decide) D (fun t ht => mem_biUnion.mpr ⟨t.1, (hT t (mem_filter.mp ht).1).2.1,
        mem_product.mpr ⟨mem_singleton_self _, (mem_filter.mp ht).2⟩⟩)
  have hpart : T.card ≤ TC.card + TW.card := by
    have hsub : T ⊆ TC ∪ TW := by
      intro t ht
      obtain ⟨_, hp, hq, hz, hs⟩ := hT t ht
      rcases hc _ (hB hp) _ hq _ hz hs with he | he
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, mem_filter.mpr ⟨hz, he⟩⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hD : K * D.card ≤ B.card * Q.card := calc
    _ ≤ K * ∑ p ∈ B, (W p).card := Nat.mul_le_mul_left _ (by
      simpa only [D, card_product, card_singleton, one_mul] using
        (card_biUnion_le (s := B) (t := fun p => ({p} : Cloud) ×ˢ W p)))
    _ = ∑ p ∈ B, K * (W p).card := mul_sum ..
    _ ≤ ∑ _p ∈ B, Q.card := sum_le_sum (fun p hp => (mem_filter.mp hp).2.le)
    _ = _ := by simp [nsmul_eq_mul]
  have hqpos : 0 < Q.card := by omega
  have hm : 1 ≤ Q.card / N := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hQ : Q.card ≤ (2 * N) * (Q.card / N) := calc
    _ ≤ N * (Q.card / N + 1) := (Nat.lt_mul_div_succ _ hn).le
    _ ≤ N * (2 * (Q.card / N)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hbcount : B.card * Q.card ≤ (2 * N) * T.card := calc
    _ ≤ B.card * ((2 * N) * (Q.card / N)) := Nat.mul_le_mul_left _ hQ
    _ = (2 * N) * (B.card * (Q.card / N)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard
  have hscaled : 2 * (B.card * Q.card) ≤ (K * C.card) * Q.card + B.card * Q.card := calc
    _ ≤ 2 * ((2 * N) * T.card) := Nat.mul_le_mul_left _ hbcount
    _ ≤ 2 * ((2 * N) * (l * Q.card * C.card + l * D.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (hpart.trans (Nat.add_le_add hTC hTW)))
    _ = (K * C.card) * Q.card + K * D.card := by dsimp only [K]; ring
    _ ≤ _ := Nat.add_le_add_left hD _
  have hBcard : B.card ≤ K * C.card := by
    apply Nat.le_of_mul_le_mul_right _ hqpos
    omega
  let Sep (S : Cloud) : Prop :=
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r < |Y p - Y q|
  let family := (A \ B).powerset.filter Sep
  have hfamily : family.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Sep]⟩⟩
  obtain ⟨V, hV, hmax⟩ := exists_max_image family card hfamily
  have hVsub : V ⊆ A \ B := mem_powerset.mp (mem_filter.mp hV).1
  have hsep : Sep V := (mem_filter.mp hV).2
  have hneighborhood : (V : Set Point).PairwiseDisjoint W := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro z hz hz'
    have hh := abs_add_le (Y p - Y z) (Y z - Y q)
    rw [show Y p - Y z + (Y z - Y q) = Y p - Y q by ring, abs_sub_comm (Y p) (Y z)] at hh
    linarith only [hh, (mem_filter.mp hz).2, (mem_filter.mp hz').2, hsep p hp q hq hpq]
  have hvcount : V.card * Q.card ≤ K * P.card := calc
    _ = ∑ _p ∈ V, Q.card := by simp [nsmul_eq_mul]
    _ ≤ ∑ p ∈ V, K * (W p).card := by
      apply sum_le_sum
      intro p hp
      exact le_of_not_gt fun hlt => (mem_sdiff.mp (hVsub hp)).2
        (mem_filter.mpr ⟨(mem_sdiff.mp (hVsub hp)).1, hlt⟩)
    _ = K * (V.biUnion W).card := by rw [card_biUnion hneighborhood, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card fun p hp => by
      obtain ⟨q, _, hq⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hq).1)
  refine ⟨B, V, hB, hVsub.trans sdiff_subset, hBcard, hvcount, ?_⟩
  intro p hp hpB
  by_contra! hnone
  have hpV : p ∉ V := by
    intro hm
    have hh := hnone p hm
    rw [sub_self, abs_zero] at hh
    linarith only [hh, hr]
  have hmem : insert p V ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mpr ⟨hp, hpB⟩) hVsub), ?_⟩
    intro a ha b hb hab
    rcases mem_insert.mp ha with he | ha
    · rcases mem_insert.mp hb with he' | hb
      · exact (hab (he.trans he'.symm)).elim
      · rw [he]
        exact hnone b hb
    · rcases mem_insert.mp hb with he | hb
      · rw [he, abs_sub_comm]
        exact hnone a ha
      · exact hsep a ha b hb hab
  have hh := hmax _ hmem
  rw [card_insert_of_not_mem hpV] at hh
  omega

end BLBC
