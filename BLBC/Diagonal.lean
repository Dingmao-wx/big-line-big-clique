import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

namespace BLBC
open Filter Topology

/-- A sequence of eventual tests admits a slowly growing index that passes
the test at its selected index eventually. -/
theorem slow_index {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {R : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in (U : Filter ℕ), R n j) :
    ∃ s : ℕ → ℕ, Tendsto s (U : Filter ℕ) atTop ∧ ∀ᶠ n in (U : Filter ℕ), R n (s n) := by
  classical
  let passes (n j : ℕ) := ∀ k ∈ Finset.range (j + 1), R n k
  let admissible (n : ℕ) := @Finset.filter ℕ (passes n) (Classical.decPred _) (Finset.range (n + 1))
  have hadm (n j : ℕ) : j ∈ admissible n ↔ j ∈ Finset.range (n + 1) ∧ passes n j :=
    @Finset.mem_filter ℕ (passes n) (Classical.decPred _) (Finset.range (n + 1)) j
  let s (n : ℕ) := if hn : (admissible n).Nonempty then (admissible n).max' hn else 0
  have hgood (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), j ∈ admissible n := by
    have hj := (eventually_ge_atTop j).filter_mono hU
    have hp : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range (j + 1), R n k :=
      (eventually_all_finset _).mpr (fun k _ => h k)
    filter_upwards [hj, hp] with n hnj hnp
    exact (hadm n j).mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnj), hnp⟩
  refine ⟨s, tendsto_atTop.mpr ?_, ?_⟩
  · intro j
    filter_upwards [hgood j] with n hn
    have hne : (admissible n).Nonempty := ⟨j, hn⟩
    rw [show s n = (admissible n).max' hne from dif_pos hne]
    exact (admissible n).le_max' j hn
  · filter_upwards [hgood 0] with n hn
    have hne : (admissible n).Nonempty := ⟨0, hn⟩
    have hmax : s n ∈ admissible n := by
      rw [show s n = (admissible n).max' hne from dif_pos hne]
      exact Finset.max'_mem _ _
    exact ((hadm n (s n)).mp hmax).2 (s n) (Finset.mem_range.mpr (Nat.lt_succ_self _))

/-- A real function eventually in a bounded closed interval has an
ultrafilter limit in the same interval. -/
theorem ultra_converge {U : Ultrafilter ℕ} {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ᶠ n in (U : Filter ℕ), a ≤ f n ∧ f n ≤ b) :
    ∃ x : ℝ, a ≤ x ∧ x ≤ b ∧ Tendsto f (U : Filter ℕ) (𝓝 x) := by
  have hmem : Set.Icc a b ∈ U.map f := h
  obtain ⟨x, hx, hlimit⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) hmem
  exact ⟨x, hx.1, hx.2, hlimit⟩

/-- The natural-number tail filter extends to an ultrafilter. -/
theorem exists_ultrafilter_atTop : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop :=
  Filter.exists_ultrafilter_le atTop

end BLBC
