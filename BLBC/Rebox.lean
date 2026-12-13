import BLBC.Window

noncomputable section

namespace BLBC

private theorem Box.scale_combo {X : Sites} {m : ℕ} (b : Box m X)
    (p q : Point) (r s : ℝ) :
    b.scale (r • p + s • q) = r • b.scale p + s • b.scale q := by
  apply Prod.ext <;> simp [scale, U, V, smul_eq_mul, div_eq_mul_inv] <;> ring

/-- Aligning and rescaling the strip coordinates preserves the frame class. -/
theorem Box.rebox {X : Sites} {m : ℕ} {K : ℝ} (b : Box m X)
    (hx : X ∈ FrameClass m K) : (fun i => b.scale (X i)) ∈ FrameClass m K := by
  obtain ⟨hfin, _, hordered⟩ := hx
  refine ⟨?_, b.tails, ?_⟩
  · intro B
    refine (uv_finite hfin b.t (B * b.R) (B * b.w)).subset ?_
    intro i hi
    change |U b.t (X i) / b.R| ≤ B ∧ |V b.t (X i) / b.w| ≤ B at hi
    rw [abs_div, abs_of_pos b.length_pos, div_le_iff₀ b.length_pos,
      abs_div, abs_of_pos b.width_pos, div_le_iff₀ b.width_pos] at hi
    exact hi.symm
  · intro A hA f hf
    obtain ⟨W, hW, hmem⟩ := hA
    have hpre : Window X A := by
      refine ⟨b.scale ⁻¹' W, ?_, hmem⟩
      intro p hp q hq r s hr hs hrs
      change b.scale (r • p + s • q) ∈ W
      rw [b.scale_combo]
      exact hW hp hq hr hs hrs
    have hcoord : AffCoord (f ∘ b.scale) := by
      intro p q r s hrs
      change f (b.scale (r • p + s • q)) = r * f (b.scale p) + s * f (b.scale q)
      rw [b.scale_combo, hf _ _ _ _ hrs]
    exact hordered A hpre (f ∘ b.scale) hcoord

/-- Intersect a convex window with a closed affine half-space. -/
theorem Window.upper {X : Sites} {A : Finset ℕ} (ha : Window X A)
    {f : Point → ℝ} (hf : AffCoord f) (c : ℝ) :
    Window X (A.filter (fun i => c ≤ f (X i))) := by
  obtain ⟨W, hW, hmem⟩ := ha
  have hhalf : Convex ℝ {p | c ≤ f p} := by
    intro p hp q hq r s hr hs hrs
    change c ≤ f (r • p + s • q)
    rw [hf _ _ _ _ hrs]
    calc
      c = r * c + s * c := by rw [← add_mul, hrs, one_mul]
      _ ≤ r * f p + s * f q :=
        add_le_add (mul_le_mul_of_nonneg_left hp hr) (mul_le_mul_of_nonneg_left hq hs)
  refine ⟨W ∩ {p | c ≤ f p}, hW.inter hhalf, fun i => ?_⟩
  simp only [Finset.mem_filter, hmem, Set.mem_inter_iff, Set.mem_setOf_eq]

end BLBC
