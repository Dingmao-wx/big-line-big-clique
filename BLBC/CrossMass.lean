import BLBC.Cross
import BLBC.TripleMass
import Mathlib.Analysis.SpecificLimits.Basic

namespace BLBC
open Filter Topology

private theorem blocker_count_swap (A B C : Cloud) :
    blockerTripleCount A B C = blockerTripleCount C B A := by
  classical
  have hle (A B C : Cloud) : blockerTripleCount A B C ≤ blockerTripleCount C B A := by
    unfold blockerTripleCount
    let rev (p : PointTriple) : PointTriple := (p.2.2, p.2.1, p.1)
    apply Finset.card_le_card_of_injOn rev
    · intro t ht
      obtain ⟨hprod, hseg⟩ := Finset.mem_filter.mp ht
      obtain ⟨hp, hrest⟩ := Finset.mem_product.mp hprod
      obtain ⟨hz, hq⟩ := Finset.mem_product.mp hrest
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, Finset.mem_product.mpr ⟨hz, hp⟩⟩,
        by rw [openSegment_symm]; exact hseg⟩
    · intro p _ q _ h
      exact congrArg rev h
  exact le_antisymm (hle A B C) (hle C B A)

theorem triMass_swap (U : Ultrafilter ℕ) (A B C : Clouds) :
    triMass U A B C = triMass U C B A := by
  unfold triMass
  congr 1
  funext n
  rw [blocker_count_swap (A n) (B n) (C n)]

private theorem cross_count {A B P : Cloud} {k l N : ℕ} (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k + 1) l) (ha : A ⊆ P) (hc : ClosedIn B P) (hdis : Disjoint A B) :
    A.card * B.card ≤ N * blockerTripleCount A P B + N * A.card := by
  classical
  obtain ⟨T, hT, hGeom, _⟩ := cross_block ih hb ha hc hdis
  have hcard : T.card ≤ blockerTripleCount A P B := by
    unfold blockerTripleCount
    let reorder (p : PointTriple) : PointTriple := (p.1, p.2.2, p.2.1)
    apply Finset.card_le_card_of_injOn reorder
    · intro t ht
      obtain ⟨_, hp, hq, hz, hseg⟩ := hGeom t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hz, hq⟩⟩, hseg⟩
    · intro p _ q _ h
      exact congrArg reorder h
  have hrem : B.card ≤ N * (B.card / N) + N := by
    have h := Nat.mod_add_div B.card N
    have hlt := Nat.mod_lt B.card (show 0 < N by omega)
    omega
  calc
    _ ≤ A.card * (N * (B.card / N) + N) := Nat.mul_le_mul_left _ hrem
    _ = N * (A.card * (B.card / N)) + N * A.card := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (hT.trans hcard)) _

/-- Endpoint mass in disjoint clouds forces the stated mass of crossing
blockers, since division into `N`-point blocks loses only a linear remainder. -/
theorem cross_mass {U : Ultrafilter ℕ} {A B P : Clouds} {k l N : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hp : BoundedSize U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k + 1) l)
    (ha : Subcloud U A P) (hc : ∀ᶠ n in (U : Filter ℕ), ClosedIn (B n) (P n))
    (hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n)) :
    mass U A * mass U B ≤ (N : ℝ) * triMass U A P B := by
  classical
  have hBP : Subcloud U B P := hc.mono (fun _ h => h.sub)
  have hbA := hp.mono ha
  have hbB := hp.mono hBP
  have ht : Triad U l A P B := by
    refine ⟨hbA, hp, hbB, hdis, ?_⟩
    filter_upwards [hb, ha, hBP] with n hn hAn hBn
    rintro ⟨a, b, c, S, hab, hsub, hsize, hS⟩
    exact hn.1 ⟨a, b, c, S, hab,
      hsub.trans (Finset.union_subset (Finset.union_subset hAn Finset.Subset.rfl) hBn), hsize, hS⟩
  have hzero : Tendsto (fun n : ℕ => 1 / (n : ℝ)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.mono_left hU
  have hA := mass_tendsto hbA
  have hB := mass_tendsto hbB
  have hT := (triMass_tendsto ht).const_mul (N : ℝ)
  have herror := (hA.const_mul (N : ℝ)).mul hzero
  have hsum := hT.add herror
  rw [mul_zero, add_zero] at hsum
  apply le_of_tendsto_of_tendsto (hA.mul hB) hsum
  have hindex : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := (eventually_ge_atTop 1).filter_mono hU
  filter_upwards [hb, ha, hc, hdis, hindex] with n hbn han hcn hdn hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfinite := cross_count hN ih hbn han hcn hdn
  have hreal : ((A n).card : ℝ) * ((B n).card : ℝ) ≤
      (N : ℝ) * (blockerTripleCount (A n) (P n) (B n) : ℝ) + (N : ℝ) * ((A n).card : ℝ) := by
    exact_mod_cast hfinite
  change (((A n).card : ℝ) / n) * (((B n).card : ℝ) / n) ≤
    (N : ℝ) * ((blockerTripleCount (A n) (P n) (B n) : ℝ) / (n : ℝ) ^ 2) +
      (N : ℝ) * (((A n).card : ℝ) / n) * (1 / (n : ℝ))
  calc
    _ = (((A n).card : ℝ) * ((B n).card : ℝ)) / (n : ℝ) ^ 2 := by field_simp [hn', pow_two]
    _ ≤ ((N : ℝ) * (blockerTripleCount (A n) (P n) (B n) : ℝ) + (N : ℝ) * ((A n).card : ℝ)) /
        (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hreal (sq_nonneg _)
    _ = _ := by field_simp [hn', pow_two]

end BLBC
