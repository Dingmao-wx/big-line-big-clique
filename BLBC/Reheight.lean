import BLBC.SplitMass

noncomputable section

open Filter Finset

namespace BLBC

/-- A bounded majority subcloud admits a height in the open unit interval
that leaves positive mass outside every affine band of a fixed width. -/
theorem reheight {U : Ultrafilter ℕ} {P T : Clouds} {X H : Heights} {M : ℝ}
    (hp : BoundedSize U P) (ht : Subcloud U T P) (hm : 0 < M)
    (hbig : mass U P / 2 < mass U T)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (H n) ∧ ∀ p ∈ T n, |H n p| ≤ M)
    (hline : ∀ s t : ℝ, mass U (fun n =>
      (P n).filter (fun p => |H n p - s * X n p - t| < 1 / 4)) ≤ mass U P / 2) :
    ∃ Y : Heights, (∀ᶠ n in (U : Filter ℕ), AffCoord (Y n) ∧ ∀ p ∈ T n, 0 < Y n p ∧ Y n p < 1) ∧
      ∃ β : ℝ, 0 < β ∧ ∀ s t : ℝ,
        0 < mass U (fun n => (T n).filter fun p => β ≤ |Y n p - s * X n p - t|) := by
  classical
  let L := 2 * (M + 1)
  have hL : 0 < L := by dsimp [L]; positivity
  let Y : Heights := fun n p => (H n p + M + 1) / L
  let β := (1 / 4 : ℝ) / L
  have hβ : 0 < β := by dsimp only [β]; positivity
  refine ⟨Y, ?_, β, hβ, ?_⟩
  · filter_upwards [hf] with n hn
    constructor
    · intro p q a b hab
      dsimp only [Y]
      rw [hn.1 _ _ _ _ hab, show a = 1 - b by linarith only [hab]]
      simp only [div_eq_mul_inv]
      ring
    · intro p hp'
      have hbound := abs_le.mp (hn.2 p hp')
      refine ⟨div_pos (by linarith only [hbound.1]) hL, (div_lt_iff₀ hL).mpr ?_⟩
      dsimp only [L]
      linarith only [hbound.2]
  · intro s t
    let a := L * s
    let b := L * t - (M + 1)
    let E : Clouds := fun n => (T n).filter (fun p => |Y n p - s * X n p - t| < β)
    let W : Clouds := fun n => (P n).filter (fun p => |H n p - a * X n p - b| < 1 / 4)
    have hEW : Subcloud U E W := by
      filter_upwards [ht] with n hn
      intro p hp'
      obtain ⟨hpT, hlt⟩ := mem_filter.mp hp'
      have heq : Y n p - s * X n p - t = (H n p - a * X n p - b) / L := by
        dsimp only [Y, a, b]
        field_simp [hL.ne']
        ring
      rw [heq, abs_div, abs_of_pos hL] at hlt
      exact mem_filter.mpr ⟨hn hpT, (div_lt_div_iff_of_pos_right hL).mp hlt⟩
    have hWP : Subcloud U W P := Eventually.of_forall fun _ => filter_subset _ _
    have hEmass : mass U E ≤ mass U P / 2 := (mass_mono hEW (hp.mono hWP)).trans (hline a b)
    have hET : Subcloud U E T := Eventually.of_forall fun _ => filter_subset _ _
    have he : (fun n => (T n).filter (fun p => β ≤ |Y n p - s * X n p - t|)) =
        fun n => T n \ E n := by
      funext n
      ext p
      simp only [E, mem_filter, mem_sdiff, not_and, not_lt]
      tauto
    rw [he, mass_sdiff (hp.mono ht) hET]
    linarith only [hbig, hEmass]

end BLBC
