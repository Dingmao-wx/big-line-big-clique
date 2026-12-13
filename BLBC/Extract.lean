import BLBC.Sequence

noncomputable section

open Filter Finset Topology

namespace BLBC

/-- A local tail with at least i+1 points bounds the ith site in radial order. -/
theorem Sample.eventually_rad_bounded {m M : ℕ} {K : ℝ} {N : ℕ → ℕ} {X : ℕ → Sites}
    (h : Sample m K M N X) (ht : LocalTails N X) (i : ℕ) :
    ∃ R : ℝ, ∀ᶠ n in atTop, rad (X n i) ≤ R := by
  classical
  obtain ⟨R, hR⟩ := ht 0 (i + 1)
  refine ⟨R, ?_⟩
  filter_upwards [hR] with n hn
  let D := (tailIndices (N n) (X n) 0).filter (fun j => rad (X n j) ≤ R)
  have hcard : i + 1 ≤ D.card := hn
  have hlarge : ∃ j ∈ D, i ≤ j := by
    by_contra! hnone
    have hsub : D ⊆ Finset.range i := fun j hj => mem_range.mpr (hnone j hj)
    exact (Nat.not_succ_le_self i) (hcard.trans (by simpa using card_le_card hsub))
  obtain ⟨j, hj, hij⟩ := hlarge
  obtain ⟨hjtail, hjR⟩ := mem_filter.mp hj
  have hjN : j < N n := mem_range.mp (mem_filter.mp hjtail).1
  exact (h.sorted n i j hij hjN).trans hjR

/-- Local tails and radial ordering let a sequence of samples converge along
one subsequence simultaneously at every fixed index. -/
theorem Sample.extract {m M : ℕ} {K : ℝ} {N : ℕ → ℕ} {X : ℕ → Sites}
    (h : Sample m K M N X) (ht : LocalTails N X) :
    ∃ Y : Sites, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => X (φ n) i) atTop (𝓝 (Y i)) := by
  classical
  have hbound (i : ℕ) : ∃ B : ℝ, ∀ n, rad (X n i) ≤ B := by
    obtain ⟨R, hR⟩ := h.eventually_rad_bounded ht i
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hR
    obtain ⟨B, hB⟩ := (((Finset.range n₀).finite_toSet).image (fun n => rad (X n i))).bddAbove
    refine ⟨max R B, fun n => ?_⟩
    by_cases hn : n₀ ≤ n
    · exact (hn₀ n hn).trans (le_max_left _ _)
    · exact (hB ⟨n, mem_range.mpr (lt_of_not_ge hn), rfl⟩).trans (le_max_right _ _)
  choose B hB using hbound
  let box (i : ℕ) : Set Point :=
    Set.Icc (-B i) (B i) ×ˢ Set.Icc (-B i) (B i)
  have hcompact : IsCompact (Set.pi Set.univ box) :=
    isCompact_univ_pi (fun _ => isCompact_Icc.prod isCompact_Icc)
  have hboxes (n : ℕ) : X n ∈ Set.pi Set.univ box := by
    apply Set.mem_pi.mpr
    intro i _
    have hi : |(X n i).1| ≤ B i ∧ |(X n i).2| ≤ B i := max_le_iff.mp (hB i n)
    exact ⟨abs_le.mp hi.1, abs_le.mp hi.2⟩
  obtain ⟨Y, _, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hboxes
  exact ⟨Y, φ, hφ, tendsto_pi_nhds.mp hconv⟩

end BLBC
