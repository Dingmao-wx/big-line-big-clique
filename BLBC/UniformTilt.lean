import BLBC.Normal

noncomputable section

open Set

namespace BLBC

private theorem abs_U_le (t : ℝ) (p : Point) :
    |U t p| ≤ |p.1| + |t| * |p.2| := by
  simpa only [U, abs_mul] using abs_add_le p.1 (t * p.2)

private theorem abs_V_le (t : ℝ) (p : Point) :
    |V t p| ≤ |p.2| + |t| * |p.1| := by
  simpa only [V, sub_eq_add_neg, abs_neg, abs_mul] using abs_add_le p.2 (-(t * p.1))

/-- A single length bound and a uniform neighborhood of the origin work for
all allowed points and all clouds with a dense set of four-tail slopes. -/
theorem tilt_control {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ w : ℝ, 0 < w → ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
      ∀ (X : Sites) (p : Point), δ < |p.1| → |p.1| ≤ 1 → |p.2| ≤ 1 →
        Dense {t : ℝ | Cone.FourTails (Set.range X) t} →
        ∃ t : ℝ, Cone.FourTails (Set.range X) t ∧ |U t p| < ε * L ∧
          |V t p| < ε * (w / 2) ∧ ∀ q : Point, |q.1| < η → |q.2| < η →
            |U t q| < ε * L ∧ |V t q| < ε * (w / 2) := by
  let T := 1 + 1 / δ
  let C := 1 + T
  have hC : 0 < C := by dsimp [C, T]; positivity
  let L := C / ε + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (div_nonneg hC.le he.le)
  have hCL : C < ε * L := by
    rw [mul_comm ε L]
    exact (div_lt_iff₀ he).mp (lt_add_one (C / ε))
  refine ⟨L, hL, ?_⟩
  intro w hw
  let η := min δ (min (ε * L / C) (ε * (w / 2) / C))
  have hη : 0 < η := by
    change 0 < min δ (min (ε * L / C) (ε * (w / 2) / C))
    exact lt_min hd (lt_min (by positivity) (by positivity))
  have hηU : C * η ≤ ε * L := by
    rw [mul_comm]
    apply (le_div_iff₀ hC).mp
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hηV : C * η ≤ ε * (w / 2) := by
    rw [mul_comm]
    apply (le_div_iff₀ hC).mp
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  intro X p hp hpx hpy hDense
  let s := p.2 / p.1
  have hp0 : p.1 ≠ 0 := abs_pos.mp (hd.trans hp)
  have hs : |s| ≤ 1 / δ := calc
    _ = |p.2| / |p.1| := abs_div _ _
    _ ≤ 1 / |p.1| := div_le_div_of_nonneg_right hpy (abs_nonneg _)
    _ ≤ 1 / δ := one_div_le_one_div_of_le hd hp.le
  let r := min 1 (ε * (w / 2))
  have hr : 0 < r := lt_min zero_lt_one (mul_pos he (half_pos hw))
  let D := {t : ℝ | |t - s| < r}
  have hD : IsOpen D := isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
  have hsD : s ∈ D := by simpa [D] using hr
  obtain ⟨t, htD, ht⟩ := hDense.inter_open_nonempty D hD ⟨s, hsD⟩
  have hts : |t - s| < r := htD
  have htT : |t| ≤ T := calc
    _ = |t - s + s| := by rw [sub_add_cancel]
    _ ≤ |t - s| + |s| := abs_add_le _ _
    _ ≤ T := add_le_add (hts.le.trans (min_le_left _ _)) hs
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · refine ((abs_U_le t p).trans ?_).trans_lt hCL
    calc
      |p.1| + |t| * |p.2| ≤ 1 + |t| := by
        simpa only [mul_one] using add_le_add hpx
          (mul_le_mul_of_nonneg_left hpy (abs_nonneg t))
      _ ≤ C := add_le_add_left htT _
  · have hVeq : V t p = (s - t) * p.1 := by
      rw [sub_mul, div_mul_cancel₀ _ hp0]
      rfl
    calc
      |V t p| = |t - s| * |p.1| := by rw [hVeq, abs_mul, abs_sub_comm]
      _ ≤ |t - s| := mul_le_of_le_one_right (abs_nonneg _) hpx
      _ < ε * (w / 2) := hts.trans_le (min_le_right _ _)
  · intro q hqx hqy
    have hsmall {a b : ℝ} (ha : |a| < η) (hb : |b| < η) :
        |a| + |t| * |b| < C * η := calc
      _ < η + |t| * η := add_lt_add_of_lt_of_le ha
        (mul_le_mul_of_nonneg_left hb.le (abs_nonneg t))
      _ ≤ η + T * η := add_le_add_left (mul_le_mul_of_nonneg_right htT hη.le) _
      _ = C * η := by unfold C; ring
    exact ⟨((abs_U_le t q).trans_lt (hsmall hqx hqy)).trans_le hηU,
      ((abs_V_le t q).trans_lt (hsmall hqy hqx)).trans_le hηV⟩

end BLBC
