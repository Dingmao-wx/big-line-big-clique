import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Cardinality
import Mathlib.Data.Set.Finite.Basic

namespace BLBC

/-- A locally finite radial order with at most `2 * m` points at each radius
admits a cut beyond `L` containing between `m + 1` and `3 * m` points of `D`. -/
theorem radial_cut {f : ℕ → ℝ} {D : Set ℕ} {m : ℕ} {L : ℝ}
    (hfin : ∀ R : ℝ, {i | i ∈ D ∧ f i ≤ R}.Finite)
    (hinf : D.Infinite)
    (htie : ∀ r : ℝ, ∀ A : Finset ℕ, (∀ i ∈ A, f i = r) → A.card ≤ 2 * m)
    (hsmall : ∀ A : Finset ℕ, (∀ i ∈ A, i ∈ D ∧ f i ≤ L) → A.card ≤ m) :
    ∃ R : ℝ, L < R ∧ (∀ i, f i ≠ R) ∧ ∃ A : Finset ℕ,
      (∀ i, i ∈ A ↔ i ∈ D ∧ f i ≤ R) ∧ m + 1 ≤ A.card ∧ A.card ≤ 3 * m := by
  classical
  let below (r : ℝ) : Finset ℕ := (hfin r).toFinset
  have hbelow (r : ℝ) (i : ℕ) : i ∈ below r ↔ i ∈ D ∧ f i ≤ r :=
    (hfin r).mem_toFinset
  -- Minimize the size of a sublevel set among those that contain enough points.
  have hex : ∃ n, m + 1 ≤ n ∧ ∃ r, (below r).card = n := by
    obtain ⟨Q, hQD, hQcard⟩ := hinf.exists_subset_card_eq (m + 1)
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, _, hqmax⟩ := Q.exists_max_image f hQne
    have hsub : Q ⊆ below (f q) := fun i hi => (hbelow _ _).mpr ⟨hQD hi, hqmax i hi⟩
    exact ⟨_, hQcard ▸ Finset.card_le_card hsub, _, rfl⟩
  obtain ⟨hmin, r₀, hr₀⟩ := Nat.find_spec hex
  let A := below r₀
  have hAmin : m + 1 ≤ A.card := hr₀ ▸ hmin
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hamax⟩ := A.exists_max_image f hAne
  let r := f a
  have hA (i : ℕ) : i ∈ A ↔ i ∈ D ∧ f i ≤ r := by
    refine ⟨fun hi => ⟨((hbelow r₀ i).mp hi).1, hamax i hi⟩, ?_⟩
    intro hi
    exact (hbelow r₀ i).mpr ⟨hi.1, hi.2.trans ((hbelow r₀ a).mp ha).2⟩
  have hL : L < r := by
    by_contra! h
    have hsmallA := hsmall A fun i hi => ⟨((hA i).mp hi).1, ((hA i).mp hi).2.trans h⟩
    omega
  let B := A.filter (fun i => f i ≠ r)
  let T := A.filter (fun i => f i = r)
  have hparts : T.card + B.card = A.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := A) (fun i => f i = r)
  have hTpos : 0 < T.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hBlt : B.card < A.card := by omega
  have hB (i : ℕ) (hi : i ∈ B) : i ∈ D ∧ f i < r := by
    obtain ⟨hiA, hine⟩ := Finset.mem_filter.mp hi
    exact ⟨((hA i).mp hiA).1, lt_of_le_of_ne ((hA i).mp hiA).2 hine⟩
  have hBsmall : B.card ≤ m := by
    by_contra! hBlarge
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hb, hbmax⟩ := B.exists_max_image f hBne
    have hsub : B ⊆ below (f b) := fun i hi => (hbelow _ _).mpr ⟨(hB i hi).1, hbmax i hi⟩
    have hsub' : below (f b) ⊆ B := by
      intro i hi
      obtain ⟨hiD, hif⟩ := (hbelow _ _).mp hi
      have hlt := hif.trans_lt (hB b hb).2
      exact Finset.mem_filter.mpr ⟨(hA i).mpr ⟨hiD, hlt.le⟩, hlt.ne⟩
    have hmin' := Nat.find_min' hex
      (show m + 1 ≤ (below (f b)).card ∧ ∃ s, (below s).card = (below (f b)).card from
        ⟨(Nat.succ_le_of_lt hBlarge).trans (Finset.card_le_card hsub), _, rfl⟩)
    have hcard' := Finset.card_le_card hsub'
    change (below r₀).card = Nat.find hex at hr₀
    change B.card < (below r₀).card at hBlt
    omega
  have hTsmall : T.card ≤ 2 * m := htie r T (fun _ hi => (Finset.mem_filter.mp hi).2)
  have hAmax : A.card ≤ 3 * m := by omega
  -- The next radius in `D` leaves an open interval on which the sublevel set is constant.
  have hnext : ∃ j ∈ D, r < f j := by
    by_contra! h
    exact hinf ((hfin r).subset fun j hj => ⟨hj, h j hj⟩)
  obtain ⟨j, hjD, hjr⟩ := hnext
  let U := (below (f j)).filter (fun i => r < f i)
  have hUne : U.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨(hbelow _ _).mpr ⟨hjD, le_rfl⟩, hjr⟩⟩
  obtain ⟨k, hk, hkmin⟩ := U.exists_min_image f hUne
  have hrk : r < f k := (Finset.mem_filter.mp hk).2
  have havoid : ∃ R ∈ Set.Ioo r (f k), R ∉ Set.range f := by
    by_contra! h
    have hc := Cardinal.le_aleph0_iff_set_countable.mpr ((Set.countable_range f).mono h)
    rw [Cardinal.mk_Ioo_real hrk] at hc
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hc
  obtain ⟨R, hR, hRrange⟩ := havoid
  refine ⟨R, hL.trans hR.1, fun i hi => hRrange ⟨i, hi⟩, A, ?_, hAmin, hAmax⟩
  intro i
  rw [hA i]
  refine ⟨fun hi => ⟨hi.1, hi.2.trans hR.1.le⟩, ?_⟩
  intro hi
  refine ⟨hi.1, le_of_not_gt fun hir => ?_⟩
  have hkj : f k ≤ f j :=
    ((hbelow _ _).mp (Finset.mem_filter.mp hk).1).2
  have hiU : i ∈ U := Finset.mem_filter.mpr
    ⟨(hbelow _ _).mpr ⟨hi.1, hi.2.trans (hR.2.le.trans hkj)⟩, hir⟩
  exact (not_le_of_gt hR.2) ((hkmin i hiU).trans hi.2)

end BLBC
