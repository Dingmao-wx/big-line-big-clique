import BLBC.CloudRank
import Mathlib.Combinatorics.Pigeonhole

namespace BLBC

private theorem card_few_predecessors {α β : Type*} [LinearOrder β]
    (E : Finset α) (x : α → β) (hx : Set.InjOn x (E : Set α)) (T : ℕ) :
    (E.filter (fun p => (E.filter (fun q => x q < x p)).card < T)).card ≤ T := by
  classical
  let L := E.filter (fun p => (E.filter (fun q => x q < x p)).card < T)
  change L.card ≤ T
  by_cases hL : L.Nonempty
  · obtain ⟨p, hp, hpmax⟩ := L.exists_max_image x hL
    have hpE := (Finset.mem_filter.mp hp).1
    have hpT := (Finset.mem_filter.mp hp).2
    have hsub : L.erase p ⊆ E.filter (fun q => x q < x p) := by
      intro q hq
      obtain ⟨hqp, hqL⟩ := Finset.mem_erase.mp hq
      have hqE := (Finset.mem_filter.mp hqL).1
      refine Finset.mem_filter.mpr ⟨hqE, lt_of_le_of_ne (hpmax q hqL) ?_⟩
      exact fun heq => hqp (hx hqE hpE heq)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp] at hcard
    have hpos := hL.card_pos
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL]
    simp

/-- If a bounded height strip contains enough points, it contains a point
with at least `T` points to each side within height distance `ε`. -/
theorem pigeon_middle (B ε : ℝ) (he : 0 < ε) (T : ℕ) :
    ∃ H : ℕ, ∀ D : Cloud, H ≤ D.card → ∀ x y : Point → ℝ,
      Set.InjOn x (D : Set Point) → (∀ p ∈ D, |y p| ≤ B) →
      ∃ p ∈ D, T ≤ (D.filter (fun q => x q < x p ∧ |y q - y p| ≤ ε)).card ∧
        T ≤ (D.filter (fun q => x p < x q ∧ |y q - y p| ≤ ε)).card := by
  classical
  let bins := Finset.range (⌊(2 * B) / ε⌋₊ + 1)
  refine ⟨bins.card * (2 * T) + 1, ?_⟩
  intro D hD x y hx hy
  let height (p : Point) : ℝ := (y p + B) / ε
  let bin (p : Point) : ℕ := ⌊height p⌋₊
  have hheight (p : Point) (hp : p ∈ D) : 0 ≤ height p :=
    div_nonneg (by linarith [(abs_le.mp (hy p hp)).1]) he.le
  have hbin (p : Point) (hp : p ∈ D) : bin p ∈ bins := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp (hy p hp)).2]) he.le))
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hbin
    (show bins.card * (2 * T) < D.card by omega)
  let E := D.filter (fun p => bin p = b)
  have hE : 2 * T < E.card := hb
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hxE : Set.InjOn x (E : Set Point) := fun _ hp _ hq heq => hx (hED hp) (hED hq) heq
  have hband (p : Point) (hp : p ∈ E) : (b : ℝ) ≤ height p ∧ height p < (b : ℝ) + 1 := by
    have hpbin : bin p = b := (Finset.mem_filter.mp hp).2
    exact ⟨by simpa only [← hpbin] using Nat.floor_le (hheight p (hED hp)),
      by simpa only [← hpbin] using Nat.lt_floor_add_one (height p)⟩
  have hnear (p q : Point) (hp : p ∈ E) (hq : q ∈ E) : |y q - y p| ≤ ε := by
    have hdiff : height q - height p = (y q - y p) / ε := by
      unfold height
      rw [← sub_div]
      congr 1
      ring
    obtain ⟨hplo, hphi⟩ := hband p hp
    obtain ⟨hqlo, hqhi⟩ := hband q hq
    have hlo : -1 ≤ (y q - y p) / ε := by rw [← hdiff]; linarith
    have hhi : (y q - y p) / ε ≤ 1 := by rw [← hdiff]; linarith
    exact abs_le.mpr ⟨by simpa using (le_div_iff₀ he).mp hlo, by simpa using (div_le_iff₀ he).mp hhi⟩
  let L := E.filter (fun p => (E.filter (fun q => x q < x p)).card < T)
  let U := E.filter (fun p => (E.filter (fun q => x p < x q)).card < T)
  have hL : L.card ≤ T := card_few_predecessors E x hxE T
  have hU : U.card ≤ T := card_few_predecessors (β := ℝᵒᵈ) E (fun p => OrderDual.toDual (x p)) hxE T
  have hex : ∃ p ∈ E, p ∉ L ∪ U := by
    by_contra! h
    have hsub : E ⊆ L ∪ U := h
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le L U)
    omega
  obtain ⟨p, hp, hnot⟩ := hex
  refine ⟨p, hED hp, ?_, ?_⟩
  · have hT : T ≤ (E.filter (fun q => x q < x p)).card :=
      le_of_not_gt (fun h => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)))
    refine hT.trans (Finset.card_le_card ?_)
    intro q hq
    obtain ⟨hqE, hqx⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hED hqE, hqx, hnear p q hp hqE⟩
  · have hT : T ≤ (E.filter (fun q => x p < x q)).card :=
      le_of_not_gt (fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)))
    refine hT.trans (Finset.card_le_card ?_)
    intro q hq
    obtain ⟨hqE, hqx⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hED hqE, hqx, hnear p q hp hqE⟩

end BLBC
