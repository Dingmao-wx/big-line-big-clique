import BLBC.CloudRank

namespace BLBC
open scoped BigOperators

/-- Pairs at bounded heights and separated by `d` admit separators at a
fixed finite set of heights. One separator serves at least a `1 / |J|`
fraction of their horizontal levels. -/
theorem pair_bins (B d : ℝ) (hd : 0 < d) :
    ∃ J : Finset ℝ, 0 < J.card ∧ ∀ (P : Cloud) (x y : Point → ℝ) (S : Finset ℝ),
      (∀ p ∈ P, |y p| ≤ B) →
      (∀ t ∈ S, ∃ p ∈ P, ∃ q ∈ P, x p = t ∧ x q = t ∧ d ≤ y q - y p) →
      ∃ a ∈ J, ∃ R : Finset ℝ, S.card ≤ J.card * R.card ∧ R ⊆ S ∧
        ∀ t ∈ R, (∃ p ∈ P, x p = t ∧ y p ≤ a) ∧ (∃ p ∈ P, x p = t ∧ a + d / 2 ≤ y p) := by
  classical
  let s : ℝ := d / 2
  have hs : 0 < s := by unfold s; positivity
  let grid (j : ℕ) : ℝ := ((j : ℝ) + 1) * s - B
  let bins := Finset.range (⌊(2 * B) / s⌋₊ + 1)
  let J := bins.image grid
  have hJ : J.Nonempty := ⟨grid 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  refine ⟨J, hJ.card_pos, ?_⟩
  intro P x y S hy hpair
  let separates (t a : ℝ) : Prop :=
    (∃ p ∈ P, x p = t ∧ y p ≤ a) ∧ (∃ p ∈ P, x p = t ∧ a + d / 2 ≤ y p)
  have hex (t : ℝ) (ht : t ∈ S) : ∃ a ∈ J, separates t a := by
    obtain ⟨p, hp, q, hq, hpx, hqx, hdif⟩ := hpair t ht
    let r : ℝ := (y p + B) / s
    let j : ℕ := ⌊r⌋₊
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hy p hp)
    have hr : 0 ≤ r := div_nonneg (by linarith) hs.le
    have hj : j ∈ bins := Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hs.le)
    have hgridLower : y p ≤ grid j := by
      have h := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one r)
      change y p + B < ((j : ℝ) + 1) * s at h
      unfold grid
      linarith
    have hgridUpper : grid j ≤ y p + s := by
      have h := (le_div_iff₀ hs).mp (Nat.floor_le hr)
      change (j : ℝ) * s ≤ y p + B at h
      rw [show grid j = (j : ℝ) * s + s - B by unfold grid; rw [add_mul, one_mul]]
      linarith
    refine ⟨grid j, Finset.mem_image_of_mem _ hj, ⟨p, hp, hpx, hgridLower⟩, q, hq, hqx, ?_⟩
    change grid j + s ≤ y q
    have hdouble : s + s = d := by unfold s; ring
    linarith
  let pick (t : ℝ) : ℝ := if ht : t ∈ S then Classical.choose (hex t ht) else grid 0
  have hpick (t : ℝ) (ht : t ∈ S) : pick t ∈ J ∧ separates t (pick t) := by
    simpa only [pick, dif_pos ht] using Classical.choose_spec (hex t ht)
  let size (a : ℝ) : ℕ := (S.filter (fun t => pick t = a)).card
  obtain ⟨a, ha, hamax⟩ := J.exists_max_image size hJ
  let R := S.filter (fun t => pick t = a)
  have hcount : S.card ≤ J.card * R.card := calc
    _ = ∑ b ∈ J, size b := Finset.card_eq_sum_card_fiberwise (fun t ht => (hpick t ht).1)
    _ ≤ ∑ _b ∈ J, size a := Finset.sum_le_sum hamax
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, size, R]
  refine ⟨a, ha, R, hcount, Finset.filter_subset _ _, ?_⟩
  intro t ht
  obtain ⟨htS, hta⟩ := Finset.mem_filter.mp ht
  exact hta ▸ (hpick t htS).2

end BLBC
