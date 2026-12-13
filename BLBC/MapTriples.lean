import BLBC.TripleBulk
import BLBC.Horizontal

noncomputable section

open Filter Finset

namespace BLBC

private theorem blocker_count_map_le {A B C : Cloud} {F : Frame}
    (hinj : Set.InjOn F.map {p | 0 < F.w.ev p})
    (ha : ∀ p ∈ A, 0 < F.w.ev p) (hb : ∀ p ∈ B, 0 < F.w.ev p)
    (hc : ∀ p ∈ C, 0 < F.w.ev p) :
    blockerTripleCount A B C ≤ blockerTripleCount (A.image F.map) (B.image F.map) (C.image F.map) := by
  classical
  let T := (A ×ˢ B ×ˢ C).filter (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)
  have hmem (t : PointTriple) (ht : t ∈ T) :
      t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ C ∧ t.2.1 ∈ openSegment ℝ t.1 t.2.2 := by
    obtain ⟨hprod, hs⟩ := mem_filter.mp ht
    obtain ⟨hA, hBC⟩ := mem_product.mp hprod
    obtain ⟨hB, hC⟩ := mem_product.mp hBC
    exact ⟨hA, hB, hC, hs⟩
  change T.card ≤ _
  unfold blockerTripleCount
  refine card_le_card_of_injOn (fun t : PointTriple => (F.map t.1, F.map t.2.1, F.map t.2.2)) ?_ ?_
  · intro t ht
    obtain ⟨htA, htB, htC, hs⟩ := hmem t ht
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ htA, mem_product.mpr
      ⟨mem_image_of_mem _ htB, mem_image_of_mem _ htC⟩⟩, Frame.segment (ha _ htA) (hc _ htC) hs⟩
  · intro t ht t' ht' he
    obtain ⟨htA, htB, htC, _⟩ := hmem t ht
    obtain ⟨ht'A, ht'B, ht'C, _⟩ := hmem t' ht'
    exact Prod.ext
      (hinj (ha _ htA) (ha _ ht'A) (congrArg (fun t : PointTriple => t.1) he))
      (Prod.ext (hinj (hb _ htB) (hb _ ht'B) (congrArg (fun t : PointTriple => t.2.1) he))
        (hinj (hc _ htC) (hc _ ht'C) (congrArg (fun t : PointTriple => t.2.2) he)))

/-- A projective frame preserves the blocker count on its positive half-space
and maps the three clouds into a bounded union with the same line bound. -/
theorem map_triples {U : Ultrafilter ℕ} {P A B C : Clouds} {F : Frames} {l : ℕ}
    (hl : 0 < l) (hd : DenseTriples U A B C) (hp : BoundedSize U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), ¬ BigLine (P n) l)
    (ha : Subcloud U A P) (hz : Subcloud U B P) (hc : Subcloud U C P)
    (hinj : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (F n).map {p | 0 < (F n).w.ev p})
    (hpa : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, 0 < (F n).w.ev p)
    (hpb : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ B n, 0 < (F n).w.ev p)
    (hpc : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ C n, 0 < (F n).w.ev p) :
    DenseTriples U (mapped F A) (mapped F B) (mapped F C) ∧
      ∃ Q : Clouds, BoundedSize U Q ∧ (∀ᶠ n in (U : Filter ℕ), ¬ BigLine (Q n) l) ∧
        Subcloud U (mapped F A) Q ∧ Subcloud U (mapped F B) Q ∧ Subcloud U (mapped F C) Q := by
  classical
  constructor
  · obtain ⟨c, hd⟩ := hd
    refine ⟨c, ?_⟩
    filter_upwards [hd, hinj, hpa, hpb, hpc] with n hn hf hA hB hC
    exact hn.trans (Nat.mul_le_mul_left c (blocker_count_map_le hf hA hB hC))
  · let D (n : ℕ) := (P n).filter (fun p => 0 < (F n).w.ev p)
    let Q := mapped F D
    have hDsub (n : ℕ) : D n ⊆ P n := filter_subset _ _
    have sub_image (E : Clouds) (hE : Subcloud U E P)
        (hpos : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ E n, 0 < (F n).w.ev p) :
        Subcloud U (mapped F E) Q := by
      filter_upwards [hE, hpos] with n hn hEn
      exact image_subset_image (fun p hp => mem_filter.mpr ⟨hn hp, hEn p hp⟩)
    refine ⟨Q, ?_, ?_, sub_image A ha hpa, sub_image B hz hpb, sub_image C hc hpc⟩
    · obtain ⟨c, hc⟩ := hp
      refine ⟨c, hc.mono (fun n hn => ?_)⟩
      have hcount : (Q n).card ≤ (P n).card := card_image_le.trans (card_le_card (hDsub n))
      exact hcount.trans hn
    · filter_upwards [hb] with n hn
      intro hline
      obtain ⟨a, b, c, S, hab, hS, hcard, he⟩ := Frame.line_back (P := D n) (F := F n)
        hl (fun p hp => (mem_filter.mp hp).2) hline
      exact hn ⟨a, b, c, S, hab, hS.trans (hDsub n), hcard, he⟩

end BLBC
