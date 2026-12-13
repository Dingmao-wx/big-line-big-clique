import BLBC.Sequence

namespace BLBC
open Filter

/-- Once the count in a square is bounded, the radial ordering places every
entry in that square among a fixed finite set of indices. -/
theorem Sample.cutoff {m M : ℕ} {K : ℝ} {N : ℕ → ℕ} {X : ℕ → Sites}
    (h : Sample m K M N X) (hu : LocalUpper N X) (R : ℝ) :
    ∃ B : ℕ, ∀ᶠ n in atTop, ∀ i, i < N n → rad (X n i) ≤ R → i < B := by
  obtain ⟨B, hB⟩ := hu R
  refine ⟨B, ?_⟩
  filter_upwards [hB] with n hn i hiN hiR
  have hsub : Finset.range (i + 1) ⊆ (Finset.range (N n)).filter (fun j => rad (X n j) ≤ R) := by
    intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hji.trans_lt hiN),
      (h.sorted n j i hji hiN).trans hiR⟩
  have hcard := (Finset.card_le_card hsub).trans hn
  rw [Finset.card_range] at hcard
  omega

private theorem rad_axis (p : Point) (d : Fin 4) :
    rad p = max |Cone.dot p (Cone.axis d 0)| |Cone.dot p (Cone.normal (Cone.axis d 0))| := by
  fin_cases d <;> simp [rad, Cone.axis, Cone.dot, Cone.normal, max_comm]

private theorem continuous_dot_left (p : Point) : Continuous (fun q : Point => Cone.dot q p) :=
  (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)

/-- A tail with arbitrarily many bounded witnesses in the finite samples
remains unbounded in the coordinatewise limit. -/
theorem Sample.limit_tails {m M : ℕ} {K : ℝ} {N : ℕ → ℕ} {X : ℕ → Sites} {Y : Sites}
    (h : Sample m K M N X) (hu : LocalUpper N X) (ht : LocalTails N X)
    (hy : ∀ i, Tendsto (fun n => X n i) atTop (nhds (Y i))) : Tails Y := by
  intro d H
  let S := max (H + 1) 1
  have hHS : H < S := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hS₁ : 1 ≤ S := le_max_right _ _
  obtain ⟨B, hB⟩ := hu S
  obtain ⟨R, hR⟩ := ht d (B + 1)
  obtain ⟨C, hC⟩ := h.cutoff hu R
  let W : Set Point := {p | S ≤ Cone.dot p (Cone.axis d 0) ∧
    |Cone.dot p (Cone.normal (Cone.axis d 0))| ≤ 1}
  have hWclosed : IsClosed W :=
    (isClosed_le continuous_const (continuous_dot_left _)).inter
      (isClosed_le (continuous_dot_left _).abs continuous_const)
  have hwitness : ∀ᶠ n in atTop, ∃ i ∈ Finset.range C, X n i ∈ W := by
    filter_upwards [hB, hR, hC] with n hnB hnR hnC
    let T := (tailIndices (N n) (X n) d).filter (fun i => rad (X n i) ≤ R)
    have hex : ∃ i ∈ T, S < rad (X n i) := by
      by_contra! hnone
      have hsub : T ⊆ (Finset.range (N n)).filter (fun i => rad (X n i) ≤ S) := by
        intro i hi
        have hiN := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
        exact Finset.mem_filter.mpr ⟨hiN, hnone i hi⟩
      have hcard := (Finset.card_le_card hsub).trans hnB
      change B + 1 ≤ T.card at hnR
      omega
    obtain ⟨i, hi, hrad⟩ := hex
    obtain ⟨hiTail, hiR⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiN, hlong, hwide⟩ := Finset.mem_filter.mp hiTail
    have hiC := hnC i (Finset.mem_range.mp hiN) hiR
    rw [rad_axis _ d, abs_of_pos (zero_lt_one.trans hlong)] at hrad
    have hlongS := (lt_max_iff.mp hrad).resolve_right (not_lt_of_ge (hwide.trans hS₁))
    exact ⟨i, Finset.mem_range.mpr hiC, hlongS.le, hwide⟩
  have hfrequent : ∃ i ∈ Finset.range C, ∃ᶠ n in atTop, X n i ∈ W := by
    by_contra hnone
    have hall : ∀ᶠ n in atTop, ∀ i ∈ Finset.range C, X n i ∉ W :=
      (eventually_all_finset _).mpr fun i hi => not_frequently.mp (fun hf => hnone ⟨i, hi, hf⟩)
    have hfalse : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hwitness, hall] with n hn hn'
      obtain ⟨i, hi, hw⟩ := hn
      exact hn' i hi hw
    exact hfalse.exists.choose_spec
  obtain ⟨i, _, hi⟩ := hfrequent
  have hY : Y i ∈ W := hWclosed.mem_of_frequently_of_tendsto hi (hy i)
  exact ⟨i, hHS.trans_le hY.1, hY.2⟩

end BLBC
