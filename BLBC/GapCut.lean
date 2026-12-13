import BLBC.Window

namespace BLBC

/-- In a convex window whose affine coordinate lies in `[-R,-g] ∪ [g,R]`,
one side of zero has bounded cardinality when `R ≤ A * g`. -/
theorem gap_cut {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hK : 1 ≤ K) (A : ℝ) :
    ∃ M : ℕ, ∀ X ∈ FrameClass m K, ∀ D : Finset ℕ, Window X D →
      ∀ f : Point → ℝ, AffCoord f → ∀ R g : ℝ, 0 < g → R ≤ A * g →
      (∀ i ∈ D, g ≤ |f (X i)| ∧ |f (X i)| ≤ R) →
        (D.filter (fun i => f (X i) < 0)).card ≤ M ∨
          (D.filter (fun i => 0 < f (X i))).card ≤ M := by
  have hm' : 1 ≤ (m : ℤ) := by exact_mod_cast hm
  obtain ⟨M, hgapBound⟩ := Rank.window_gap_near_boundary (A := A) hm' hK
  refine ⟨M + 1, ?_⟩
  intro X hX D hD f hf R g hg hR hvalues
  let N := D.filter (fun j => f (X j) < 0)
  let P := D.filter (fun j => 0 < f (X j))
  change N.card ≤ M + 1 ∨ P.card ≤ M + 1
  by_contra! hside
  obtain ⟨hN, hP⟩ := hside
  have hp (j : ℕ) (hj : j ∈ D) (hjnonneg : 0 ≤ f (X j)) : g ≤ f (X j) := by
    simpa only [abs_of_nonneg hjnonneg] using (hvalues j hj).1
  have hn (j : ℕ) (hj : j ∈ D) (hjneg : f (X j) < 0) : f (X j) ≤ -g := by
    have h := (hvalues j hj).1
    rw [abs_of_neg hjneg] at h
    linarith
  have hP_eq : D.filter (fun j => ¬ f (X j) < 0) = P := by
    ext j
    change (j ∈ D.filter (fun j => ¬ f (X j) < 0)) ↔
      (j ∈ D.filter (fun j => 0 < f (X j)))
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1, hg.trans_le (hp j h.1 h.2)⟩, fun h => ⟨h.1, h.2.le⟩⟩
  have hparts : N.card + P.card = D.card := by
    rw [← hP_eq]
    exact Finset.filter_card_add_filter_neg_card_eq_card (s := D) (fun j => f (X j) < 0)
  have hN_le : D.filter (fun j => f (X j) ≤ -g) = N := by
    ext j
    change (j ∈ D.filter (fun j => f (X j) ≤ -g)) ↔
      (j ∈ D.filter (fun j => f (X j) < 0))
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.trans_lt (neg_neg_of_pos hg)⟩, fun h => ⟨h.1, hn j h.1 h.2⟩⟩
  have hN_lt : D.filter (fun j => f (X j) < g) = N := by
    ext j
    change (j ∈ D.filter (fun j => f (X j) < g)) ↔
      (j ∈ D.filter (fun j => f (X j) < 0))
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, lt_of_not_ge (fun hj => (not_le_of_gt h.2) (hp j h.1 hj))⟩,
      fun h => ⟨h.1, h.2.trans hg⟩⟩
  have hOrdered : OrderedWindows m K X := hX.2.2
  obtain ⟨u, hu, hcomp⟩ := hOrdered D hD f hf
  let k : ℤ := N.card
  let n : ℤ := D.card
  have hkn : k + (P.card : ℤ) = n := by
    dsimp only [k, n]
    exact_mod_cast hparts
  have hkone : 1 ≤ k := by dsimp [k]; omega
  have hkn' : k + 1 ≤ n := by omega
  have hn₁ : 1 ≤ n := by omega
  have huk : u k ≤ -g := by
    apply (hu.lecut k hkone (by omega) (-g)).mpr
    rw [hN_le]
  have huk' : g ≤ u (k + 1) := by
    apply le_of_not_gt
    intro h
    have h' := (hu.ltcut (k + 1) (by omega) hkn' g).mp h
    rw [hN_lt] at h'
    change k + 1 ≤ k at h'
    omega
  have hwidthSeed : g + g ≤ Rank.span u k 1 := by
    unfold Rank.span
    linarith
  have hmin : -R ≤ u 1 := by
    apply le_of_not_gt
    intro h
    have hempty : D.filter (fun j => f (X j) < -R) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj hjval
      have habs := (hvalues j hj).2
      have hneg := neg_le_abs (f (X j))
      linarith
    have h' := (hu.ltcut 1 le_rfl hn₁ (-R)).mp h
    rw [hempty] at h'
    simp at h'
  have hmax : u n ≤ R := by
    apply (hu.lecut n hn₁ le_rfl R).mpr
    have hfull : D.filter (fun j => f (X j) ≤ R) = D :=
      Finset.filter_eq_self.mpr (fun j hj => (le_abs_self _).trans (hvalues j hj).2)
    rw [hfull]
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hDne
  have hA : 0 ≤ A := by
    have hAg : 0 < A * g := hg.trans_le (((hvalues j hj).1.trans (hvalues j hj).2).trans hR)
    exact (pos_of_mul_pos_left hAg hg.le).le
  have hwidth : u n - u 1 ≤ A * Rank.span u k 1 := calc
    _ ≤ 2 * R := by linarith
    _ ≤ 2 * (A * g) := by linarith
    _ = A * (g + g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwidthSeed hA
  have hgap : 0 < Rank.span u k 1 := by linarith
  rcases hgapBound u 1 n k hu.mono hcomp hgap hwidth with h | h
  · dsimp [k] at h
    omega
  · omega

end BLBC
