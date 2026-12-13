import BLBC.BoxBound

noncomputable section

open Finset

namespace BLBC

private theorem affine_coordinate_formula {f : Point → ℝ} (hf : AffCoord f) (p : Point) :
    f p = (f (1, 0) - f 0) * p.1 + (f (0, 1) - f 0) * p.2 + f 0 := by
  have hsmul (s : ℝ) (q : Point) : f (s • q) = s * f q + (1 - s) * f 0 := by
    simpa only [smul_zero, add_zero] using hf q 0 s (1 - s) (by ring)
  have hadd (q r : Point) : f (q + r) = f q + f r - f 0 := by
    have hhalf := hf q r (1 / 2) (1 / 2) (by norm_num)
    rw [← smul_add, hsmul] at hhalf
    linarith
  have hp : p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point) = p := by
    apply Prod.ext <;> simp [smul_eq_mul]
  calc
    f p = f (p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point)) := congrArg f hp.symm
    _ = _ := by rw [hadd, hsmul, hsmul]; ring

private theorem slab_cut_count (P : Cloud) (f : Point → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ((P.filter (fun p => f p < a)).card : ℤ) + ((slab P f a b).card : ℤ) =
      ((P.filter (fun p => f p ≤ b)).card : ℤ) := by
  have hstrict : ((P.filter (fun p => f p ≤ b)).filter (fun p => f p < a)) =
      P.filter (fun p => f p < a) := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hab⟩, h.2⟩⟩
  have hslab : ((P.filter (fun p => f p ≤ b)).filter (fun p => ¬ f p < a)) =
      slab P f a b := by
    ext p
    simp only [slab, mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  have h := filter_card_add_filter_neg_card_eq_card (s := P.filter (fun p => f p ≤ b))
    (fun p => f p < a)
  rw [hstrict, hslab] at h
  exact_mod_cast h

private theorem ranked_cut_sizes {P : Cloud} {f : Point → ℝ} {u : ℤ → ℝ}
    (hr : Listed P f u) {i : ℤ} (hi : 1 ≤ i) (hiP : i ≤ (P.card : ℤ)) :
    ((P.filter (fun p => f p < u i)).card : ℤ) < i ∧
      i ≤ ((P.filter (fun p => f p ≤ u i)).card : ℤ) :=
  ⟨lt_of_not_ge (fun h => (lt_irrefl (u i)) ((hr.ltcut i hi hiP (u i)).mpr h)),
    (hr.lecut i hi hiP (u i)).mp le_rfl⟩

/-- The closed slab from rank a to a+3m has at least m points, and its
first and last m-rank blocks each account for at least a fifth of it. -/
theorem listed_slab {P : Cloud} {k l : ℕ} {f : Point → ℝ} {u : ℤ → ℝ}
    (hb : Bad P k l) (hf : AffCoord f) (hr : Listed P f u) {a m : ℤ}
    (ha : 1 ≤ a) (hm : (l : ℤ) ≤ m) (hpos : 1 ≤ m) (hend : a + 3 * m ≤ P.card)
    (hne : u a < u (a + 3 * m)) :
    ∃ D : Cloud, ClosedIn D P ∧ m ≤ (D.card : ℤ) ∧
      (∀ p ∈ D, u a ≤ f p ∧ f p ≤ u (a + 3 * m)) ∧
      D.card ≤ 5 * (D.filter fun p => f p ≤ u (a + m)).card ∧
      D.card ≤ 5 * (D.filter fun p => u (a + 2 * m) ≤ f p).card := by
  let α := f (1, 0) - f 0
  let β := f (0, 1) - f 0
  have hformula (p : Point) : f p = α * p.1 + β * p.2 + f 0 :=
    affine_coordinate_formula hf p
  have hnonzero : α ≠ 0 ∨ β ≠ 0 := by
    by_contra! hz
    have hconst (p : Point) : f p = f 0 := by simp [hformula p, hz.1, hz.2]
    have hu (i : ℤ) (hi : 1 ≤ i) (hiP : i ≤ (P.card : ℤ)) : u i = f 0 := by
      apply le_antisymm
      · exact (hr.lecut i hi hiP (f 0)).mpr (by simpa [hconst] using hiP)
      · apply le_of_not_gt
        intro hlt
        have h := (hr.ltcut i hi hiP (f 0)).mp hlt
        simp [hconst] at h
        omega
    rw [hu a ha (by omega), hu (a + 3 * m) (by omega) hend] at hne
    exact (lt_irrefl _) hne
  have hlevel (c : ℝ) : (slab P f c c).card < l := by
    apply lt_of_not_ge
    intro h
    apply hb.1
    refine ⟨α, β, c - f 0, slab P f c c, hnonzero, filter_subset _ _, h, ?_⟩
    intro p hp
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hp
    linarith only [hformula p, h₁, h₂]
  have haP : a ≤ (P.card : ℤ) := by omega
  have hcuts₀ := ranked_cut_sizes hr ha haP
  have hcuts₃ := ranked_cut_sizes hr (i := a + 3 * m) (by omega) hend
  have hcuts₁ := ranked_cut_sizes hr (i := a + m) (by omega) (by omega)
  have hcuts₂ := ranked_cut_sizes hr (i := a + 2 * m) (by omega) (by omega)
  let D := slab P f (u a) (u (a + 3 * m))
  have hD := slab_cut_count P f hne.le
  have hLo := slab_cut_count P f (a := u a) (b := u a) le_rfl
  have hHi := slab_cut_count P f (a := u (a + 3 * m)) (b := u (a + 3 * m)) le_rfl
  have hLcap := hlevel (u a)
  have hRcap := hlevel (u (a + 3 * m))
  have hDmin : m ≤ (D.card : ℤ) := by dsimp only [D]; omega
  have hDmax : (D.card : ℤ) ≤ 5 * m := by dsimp only [D]; omega
  have hLcount := slab_cut_count P f (hr.mono (show a ≤ a + m by omega))
  have hRcount := slab_cut_count P f (hr.mono (show a + 2 * m ≤ a + 3 * m by omega))
  have hLeft : (D.filter fun p => f p ≤ u (a + m)) = slab P f (u a) (u (a + m)) := by
    ext p
    simp only [D, slab, mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, ?_⟩, h.2.2⟩⟩
    exact h.2.2.trans (hr.mono (by omega))
  have hRight : (D.filter fun p => u (a + 2 * m) ≤ f p) =
      slab P f (u (a + 2 * m)) (u (a + 3 * m)) := by
    ext p
    simp only [D, slab, mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, ?_, h.2.2⟩, h.2.1⟩⟩
    exact (hr.mono (by omega)).trans h.2.1
  refine ⟨D, slab_closed P hf _ _, hDmin, fun p hp => (mem_filter.mp hp).2, ?_, ?_⟩
  · rw [hLeft]
    omega
  · rw [hRight]
    omega

end BLBC

