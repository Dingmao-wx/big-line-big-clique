import BLBC.ListExists

namespace BLBC

private theorem affine_formula {f : Point → ℝ} (hf : AffCoord f) (p : Point) :
    f p = (f (1, 0) - f 0) * p.1 + (f (0, 1) - f 0) * p.2 + f 0 := by
  have hscale (a : ℝ) (q : Point) : f (a • q) = a * f q + (1 - a) * f 0 := by
    simpa only [smul_zero, add_zero] using hf q 0 a (1 - a) (by ring)
  have hadd (q r : Point) : f (q + r) = f q + f r - f 0 := by
    have hmid := hf q r (1 / 2) (1 / 2) (by norm_num)
    have h := hscale 2 ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • r)
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_smul, one_smul] at h
    linarith
  have hp : p = p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point) := by
    apply Prod.ext <;> simp [smul_eq_mul]
  calc
    _ = f (p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point)) := congrArg f hp
    _ = _ := by rw [hadd, hscale, hscale]; ring

/-- A nonconstant affine coordinate has fewer than `l` points in any one
level when the cloud has no line of size `l`. -/
theorem level_bound {P : Cloud} {f : Point → ℝ} {k l : ℕ}
    (hb : Bad P k l) (hf : AffCoord f) (hnc : ∃ p q : Point, f p ≠ f q) (x : ℝ) :
    (P.filter (fun p => f p = x)).card < l := by
  let a := f (1, 0) - f 0
  let b := f (0, 1) - f 0
  have hformula (p : Point) : f p = a * p.1 + b * p.2 + f 0 := affine_formula hf p
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    obtain ⟨p, q, hpq⟩ := hnc
    exact hpq (by rw [hformula p, hformula q, h.1, h.2]; simp)
  by_contra! hlarge
  apply hb.1
  refine ⟨a, b, x - f 0, P.filter (fun p => f p = x), hne,
    Finset.filter_subset _ _, hlarge, ?_⟩
  intro p hp
  linarith only [hformula p, (Finset.mem_filter.mp hp).2]

/-- An absolute level lies in the union of two affine levels. -/
theorem abs_level_bound {P : Cloud} {f : Point → ℝ} {k l : ℕ}
    (hb : Bad P k l) (hf : AffCoord f) (hnc : ∃ p q : Point, f p ≠ f q) (x : ℝ) :
    (P.filter (fun p => |f p| = x)).card ≤ 2 * l := by
  classical
  let A := P.filter (fun p => f p = x)
  let B := P.filter (fun p => f p = -x)
  have hsub : P.filter (fun p => |f p| = x) ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
    by_cases h : 0 ≤ f p
    · rw [abs_of_nonneg h] at hpx
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hpx⟩)
    · rw [abs_of_neg (lt_of_not_ge h)] at hpx
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, by linarith⟩)
  have hA : A.card < l := level_bound hb hf hnc x
  have hB : B.card < l := level_bound hb hf hnc (-x)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  omega

/-- The `m`-th absolute value is a positive threshold once `m` exceeds the
maximum size of an absolute level. Its closed cut overshoots by at most
the size of that level. -/
theorem cut_absolute {P : Cloud} {f : Point → ℝ} {k l : ℕ}
    (hb : Bad P k l) (hf : AffCoord f) (hnc : ∃ p q : Point, f p ≠ f q)
    {m : ℕ} (hm : 2 * l < m) (hsize : m ≤ P.card) :
    ∃ d : ℝ, 0 < d ∧ (P.filter (fun p => |f p| < d)).card < m ∧
      m ≤ (P.filter (fun p => |f p| ≤ d)).card ∧ (P.filter (fun p => |f p| ≤ d)).card ≤ m + 2 * l := by
  obtain ⟨u, hu⟩ := listed_exists P (fun p => |f p|)
  let d := u m
  let A := P.filter (fun p => |f p| < d)
  let B := P.filter (fun p => |f p| ≤ d)
  let E := P.filter (fun p => |f p| = d)
  have hm₁ : 1 ≤ (m : ℤ) := by omega
  have hmP : (m : ℤ) ≤ P.card := by exact_mod_cast hsize
  have hA : A.card < m := by
    apply lt_of_not_ge
    intro h
    have h' : (m : ℤ) ≤ A.card := by exact_mod_cast h
    exact (lt_irrefl d) ((hu.ltcut m hm₁ hmP d).mpr h')
  have hB : m ≤ B.card := by
    have h : (m : ℤ) ≤ B.card := (hu.lecut m hm₁ hmP d).mp le_rfl
    exact_mod_cast h
  have hd : 0 < d := by
    by_contra! h
    have hsub : B ⊆ P.filter (fun p => |f p| = 0) := by
      intro p hp
      obtain ⟨hpP, hpB⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpP, le_antisymm (hpB.trans h) (abs_nonneg _)⟩
    exact (not_le_of_gt hm) (hB.trans ((Finset.card_le_card hsub).trans (abs_level_bound hb hf hnc 0)))
  have hright : B.filter (fun p => ¬ |f p| < d) = E := by
    ext p
    simp only [B, E, Finset.mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ge⟩⟩
  have hleft : B.filter (fun p => |f p| < d) = A := by
    ext p
    simp only [B, A, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  have hparts := Finset.filter_card_add_filter_neg_card_eq_card (s := B) (fun p => |f p| < d)
  rw [hleft, hright] at hparts
  have hE : E.card ≤ 2 * l := abs_level_bound hb hf hnc d
  refine ⟨d, hd, hA, hB, ?_⟩
  change B.card ≤ m + 2 * l
  omega

end BLBC
