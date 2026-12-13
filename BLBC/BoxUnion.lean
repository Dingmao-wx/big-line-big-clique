import BLBC.TripleMass
import Mathlib.Algebra.BigOperators.Field

noncomputable section

open Filter Finset Topology Classical

namespace BLBC

private theorem blocker_count_cover {ι : Type*} {A B C : Cloud} (S : Finset ι)
    (D E F : ι → Cloud)
    (hcover : ∀ p ∈ A, ∀ z ∈ B, ∀ q ∈ C, z ∈ openSegment ℝ p q →
      ∃ i ∈ S, p ∈ D i ∧ z ∈ E i ∧ q ∈ F i) :
    blockerTripleCount A B C ≤ ∑ i ∈ S, blockerTripleCount (D i) (E i) (F i) := by
  let T := (A ×ˢ B ×ˢ C).filter (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)
  let boxes (i : ι) :=
    (D i ×ˢ E i ×ˢ F i).filter (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)
  have hsubset : T ⊆ S.biUnion boxes := by
    intro t ht
    obtain ⟨hprod, hseg⟩ := mem_filter.mp ht
    obtain ⟨hp, hrest⟩ := mem_product.mp hprod
    obtain ⟨hz, hq⟩ := mem_product.mp hrest
    obtain ⟨i, hi, hp', hz', hq'⟩ := hcover _ hp _ hz _ hq hseg
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr
      ⟨mem_product.mpr ⟨hp', mem_product.mpr ⟨hz', hq'⟩⟩, hseg⟩⟩
  exact (card_le_card hsubset).trans card_biUnion_le

/-- A finite cover of the blocker triples bounds the total mass by the
sum of the masses in the covering boxes. -/
theorem triMass_cover {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) {ι : Type*} (S : Finset ι) (D E F : ι → Clouds)
    (hsub : ∀ i ∈ S, Subcloud U (D i) A ∧ Subcloud U (E i) B ∧ Subcloud U (F i) C)
    (hcov : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ B n, ∀ q ∈ C n,
      z ∈ openSegment ℝ p q → ∃ i ∈ S, p ∈ D i n ∧ z ∈ E i n ∧ q ∈ F i n) :
    triMass U A B C ≤ ∑ i ∈ S, triMass U (D i) (E i) (F i) := by
  have hbox (i : ι) (hi : i ∈ S) : Triad U l (D i) (E i) (F i) :=
    ht.mono (hsub i hi).1 (hsub i hi).2.1 (hsub i hi).2.2
  have hlim := tendsto_finset_sum S (fun i hi => triMass_tendsto (hbox i hi))
  apply le_of_tendsto_of_tendsto (triMass_tendsto ht) hlim
  filter_upwards [hcov] with n hn
  have h := blocker_count_cover S (fun i => D i n) (fun i => E i n) (fun i => F i n) hn
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)

/-- Two finite families covering all blocker triples give the sum of the
two corresponding mass bounds. -/
theorem triMass_cover_two {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) {ι κ : Type*} (S : Finset ι) (S' : Finset κ)
    (D E F : ι → Clouds) (D' E' F' : κ → Clouds)
    (hsub : ∀ i ∈ S, Subcloud U (D i) A ∧ Subcloud U (E i) B ∧ Subcloud U (F i) C)
    (hsub' : ∀ j ∈ S', Subcloud U (D' j) A ∧ Subcloud U (E' j) B ∧ Subcloud U (F' j) C)
    (hcov : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ B n, ∀ q ∈ C n,
      z ∈ openSegment ℝ p q →
        (∃ i ∈ S, p ∈ D i n ∧ z ∈ E i n ∧ q ∈ F i n) ∨
        (∃ j ∈ S', p ∈ D' j n ∧ z ∈ E' j n ∧ q ∈ F' j n)) :
    triMass U A B C ≤ (∑ i ∈ S, triMass U (D i) (E i) (F i)) +
      ∑ j ∈ S', triMass U (D' j) (E' j) (F' j) := by
  let Ds := Sum.elim D D'
  let Es := Sum.elim E E'
  let Fs := Sum.elim F F'
  have hsubsum (i : ι ⊕ κ) (hi : i ∈ S.disjSum S') :
      Subcloud U (Ds i) A ∧ Subcloud U (Es i) B ∧ Subcloud U (Fs i) C := by
    cases i with
    | inl i => exact hsub i (inl_mem_disjSum.mp hi)
    | inr j => exact hsub' j (inr_mem_disjSum.mp hi)
  have hcovsum : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ B n, ∀ q ∈ C n,
      z ∈ openSegment ℝ p q →
        ∃ i ∈ S.disjSum S', p ∈ Ds i n ∧ z ∈ Es i n ∧ q ∈ Fs i n := by
    filter_upwards [hcov] with n h
    intro p hp z hz q hq hseg
    rcases h p hp z hz q hq hseg with ⟨i, hi, hbox⟩ | ⟨j, hj, hbox⟩
    · exact ⟨Sum.inl i, inl_mem_disjSum.mpr hi, hbox⟩
    · exact ⟨Sum.inr j, inr_mem_disjSum.mpr hj, hbox⟩
  simpa only [sum_disj_sum, Ds, Es, Fs, Sum.elim_inl, Sum.elim_inr] using
    triMass_cover ht (S.disjSum S') Ds Es Fs hsubsum hcovsum

end BLBC
