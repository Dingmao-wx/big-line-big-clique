import BLBC.Normal

noncomputable section

open Finset

namespace BLBC

private theorem tilt_point_bound {t L : ℝ} {p : Point} (hL : 1 ≤ L)
    (hu : |U t p| ≤ L) (hv : |V t p| ≤ 1) :
    |p.1| ≤ L + 1 ∧ |p.2| ≤ L + 1 := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hsq : (U t p) ^ 2 + (V t p) ^ 2 = (1 + t ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
    unfold U V
    ring
  have hsum : p.1 ^ 2 + p.2 ^ 2 ≤ (U t p) ^ 2 + (V t p) ^ 2 := by
    rw [hsq]
    nlinarith only [mul_nonneg (sq_nonneg t) (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))]
  have husq : (U t p) ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hL₀] using hu)
  have hvsq : (V t p) ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa only [abs_one] using hv)
  have hbox : p.1 ^ 2 + p.2 ^ 2 ≤ (L + 1) ^ 2 := by
    nlinarith only [hsum, husq, hvsq, hL₀]
  have hrad : 0 ≤ L + 1 := by positivity
  exact ⟨abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg p.2)).trans hbox) hrad,
    abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg p.1)).trans hbox) hrad⟩

/-- A uniform bound on the surrounding box gives a uniformly thin tilted
rectangle containing at most m indices. -/
theorem tilt_floor {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) (L : ℝ)
    (hL : 1 ≤ L) (M : ℕ) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ {X : Sites}, Normal m K X →
      (∀ A : Finset ℕ, (∀ i ∈ A, |(X i).1| ≤ L + 1 ∧ |(X i).2| ≤ L + 1) → A.card ≤ M) →
      ∀ t : ℝ, Cone.FourTails (Set.range X) t → ∀ A : Finset ℕ,
        (∀ i ∈ A, |U t (X i)| ≤ L ∧ |V t (X i)| ≤ w) → A.card ≤ m := by
  classical
  obtain ⟨δ, hδ, hfloor⟩ := span_floor hm hk M
  let w := min δ 1
  have hw : w ≤ 1 := min_le_right _ _
  have hwδ : w ≤ δ := min_le_left _ _
  refine ⟨w, lt_min hδ zero_lt_one, hw, ?_⟩
  intro X hnormal hcap t ht A hA
  have hfin : LocFin X := hnormal.1.1
  have horder : OrderedWindows m K X := hnormal.1.2.2
  have hU : AffCoord (U t) := by
    intro p q a b _
    simp only [U, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hV : AffCoord (V t) := by
    intro p q a b _
    simp only [V, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hn (R : ℝ) : {i | |U t (X i)| ≤ L ∧ |V t (X i)| ≤ R}.Finite := by
    simpa only [and_comm] using uv_finite hfin t L R
  obtain ⟨hl, hr⟩ := tails_uv ht (zero_lt_one.trans_le hL)
  obtain ⟨D, hwindow, hstrip, hcenter, hleft, hright⟩ :=
    strip_crop hfin hV hU L w hn hl hr (4 * m + M + 10)
  obtain ⟨u, hu, hcomp⟩ := horder D hwindow (V t) hV
  have hunit : (D.filter (fun i => |V t (X i)| ≤ 1)).card ≤ M := by
    apply hcap
    intro i hi
    obtain ⟨hiD, hiV⟩ := mem_filter.mp hi
    exact tilt_point_bound hL (hstrip i hiD) hiV
  have hsmall := hfloor D (fun i => V t (X i)) u hu hcomp hunit hleft hright
  refine (card_le_card ?_).trans hsmall
  intro i hi
  obtain ⟨hiU, hiV⟩ := hA i hi
  exact mem_filter.mpr ⟨hcenter i hiU hiV, hiV.trans hwδ⟩

end BLBC
