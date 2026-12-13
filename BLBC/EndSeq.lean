import BLBC.Bulk
import BLBC.Diagonal
import BLBC.Fifths

namespace BLBC
open Filter

/-- Failure of a uniform end bound gives an ultrafilter sequence indexed by
its cloud cardinality, with both end fractions in shrinking intervals. -/
theorem end_seq {k l : ℕ} (h : ¬ EndBound k l) :
    ∃ (U : Ultrafilter ℕ) (P : Clouds) (f : Heights) (s : ℕ → ℕ),
      (U : Filter ℕ) ≤ atTop ∧ Tendsto s (U : Filter ℕ) atTop ∧
        ∀ᶠ n in (U : Filter ℕ), (P n).card = n ∧ Bad (P n) k l ∧ AffCoord (f n) ∧
          SplitEnds (P n) (f n) (1 / ((s n : ℝ) + 2)^2) := by
  classical
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)^2
  unfold EndBound at h
  push_neg at h
  have hpick (j : ℕ) : ∃ (Q : Cloud) (g : Point → ℝ),
      j ≤ Q.card ∧ Bad Q k l ∧ AffCoord g ∧ SplitEnds Q g (δ j) := by
    have hδ : 0 < δ j := by unfold δ; positivity
    obtain ⟨Q, hbad, hsize, g, hcoord, hends⟩ := h j (δ j) hδ
    exact ⟨Q, g, hsize, hbad, hcoord, hends⟩
  choose Q g hsize hbad hcoord hends using hpick
  obtain ⟨V, hV⟩ := exists_ultrafilter_atTop
  let size (j : ℕ) := (Q j).card
  let U := V.map size
  have hU : (U : Filter ℕ) ≤ atTop := by
    change Tendsto size (V : Filter ℕ) atTop
    apply tendsto_atTop.mpr
    intro j
    exact ((eventually_ge_atTop j).filter_mono hV).mono (fun i hi => hi.trans (hsize i))
  let source (n : ℕ) := (Finset.range (n + 1)).filter (fun j => size j = n)
  let s (n : ℕ) := if hn : (source n).Nonempty then (source n).max' hn else 0
  have hselect (i : ℕ) : i ≤ s (size i) ∧ size (s (size i)) = size i := by
    have hi : i ∈ source (size i) := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hsize i)), rfl⟩
    have hne : (source (size i)).Nonempty := ⟨i, hi⟩
    rw [show s (size i) = (source (size i)).max' hne from dif_pos hne]
    exact ⟨(source (size i)).le_max' i hi, (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2⟩
  have hs : Tendsto s (U : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro j
    change ∀ᶠ i in (V : Filter ℕ), j ≤ s (size i)
    exact ((eventually_ge_atTop j).filter_mono hV).mono (fun i hi => hi.trans (hselect i).1)
  refine ⟨U, fun n => Q (s n), fun n => g (s n), s, hU, hs, ?_⟩
  change ∀ᶠ i in (V : Filter ℕ), size (s (size i)) = size i ∧ Bad (Q (s (size i))) k l ∧
    AffCoord (g (s (size i))) ∧ SplitEnds (Q (s (size i))) (g (s (size i))) (δ (s (size i)))
  exact Eventually.of_forall (fun i => ⟨(hselect i).2, hbad _, hcoord _, hends _⟩)

end BLBC
