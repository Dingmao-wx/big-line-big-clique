import BLBC.PairSample
import BLBC.ForestSample
import BLBC.CollisionSample

namespace BLBC
open scoped Classical

/-- Uniform degree, collision and separation bounds on `4*s` edge classes
cannot hold simultaneously. -/
theorem sample_limit {s : ℕ} (hs : 1 ≤ s) {P : Cloud} (hp : P.Nonempty)
    (E : ℕ → Finset (Point × Point)) (D : ℕ) (Y : Point → ℝ)
    (R : Point → Point → Prop) [DecidableRel R]
    (hR : ∀ z ∈ P, 8 * s^2 * (P.filter (fun w => R z w)).card ≤ P.card)
    (hbound : ∀ i ∈ Finset.range (4*s), E i ⊆ P ×ˢ P ∧ (E i).Nonempty ∧
      (∀ p : Point, ((E i).filter (fun e => e.1 = p)).card ≤ D) ∧
      (∀ z : Point, ((E i).filter (fun e => e.2 = z)).card ≤ D) ∧
      8 * (P.card + 2*s*D) * P.card ≤ s^2 * (E i).card)
    (hsep : ∀ i ∈ Finset.range (4*s), ∀ j ∈ Finset.range (4*s), i ≠ j →
      ∀ e ∈ E i, ∀ f ∈ E j, (e.2 = f.2 ∨ ¬ R e.2 f.2) →
        Forest.Separated (Y e.1 - Y e.2) (Y f.1 - Y f.2)) : False := by
  classical
  let S := Fintype.piFinset (fun _ : Bool × Fin s => P)
  let collision (x : Bool × Fin s → Point) := ∃ i j : Fin s, i ≠ j ∧ R (x (true, i)) (x (true, j))
  let hit (i : ℕ) (x : Bool × Fin s → Point) := ∃ a b : Fin s, (x (false, a), x (true, b)) ∈ E i
  have hS : S.Nonempty := Fintype.piFinset_nonempty.mpr (fun _ => hp)
  have hcollision : Sampling.prob S collision ≤ 1/8 := Sampling.collision_small hs hp R hR
  have hmiss (i : ℕ) (hi : i ∈ Finset.range (4*s)) : Sampling.prob S (fun x => ¬ hit i x) ≤ 1/8 := by
    obtain ⟨hsub, hne, hl, hr, hsize⟩ := hbound i hi
    have hP : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hp.card_pos
    have hsi : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    have hEi : 0 < ((E i).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hsize' : (8 : ℝ) * ((P.card : ℝ) + 2 * (s : ℝ) * (D : ℝ)) * (P.card : ℝ) ≤
        (s : ℝ)^2 * ((E i).card : ℝ) := by exact_mod_cast hsize
    have hμ : 0 < (s : ℝ)^2 * (E i).card / (P.card : ℝ)^2 := by positivity
    refine (Sampling.pair_miss hs hp (E i) hsub hne D hl hr).trans ((div_le_iff₀ hμ).mpr ?_)
    calc
      _ = (((P.card : ℝ) + 2 * (s : ℝ) * D) * P.card) / (P.card : ℝ)^2 := by
        field_simp [hP.ne', pow_two]
        ring
      _ ≤ ((1 / 8 : ℝ) * ((s : ℝ)^2 * (E i).card)) / (P.card : ℝ)^2 :=
        div_le_div_of_nonneg_right (by linarith only [hsize']) (sq_nonneg _)
      _ = _ := by rw [mul_div_assoc]
  obtain ⟨x, _, hsane, hmany⟩ := Sampling.many_without S hS hs collision hcollision hit hmiss
  have hsep' : ∀ i ∈ Finset.range (4*s), ∀ j ∈ Finset.range (4*s), i ≠ j →
      ∀ a b c d : Fin s, (x (false, a), x (true, b)) ∈ E i → (x (false, c), x (true, d)) ∈ E j →
        Forest.Separated (Y (x (false, a)) - Y (x (true, b)))
          (Y (x (false, c)) - Y (x (true, d))) := by
    intro i hi j hj hij a b c d hleft hright
    apply hsep i hi j hj hij _ hleft _ hright
    by_cases hbd : b = d
    · exact Or.inl (congrArg (fun t => x (true, t)) hbd)
    · exact Or.inr (fun hrel => hsane ⟨b, d, hbd, hrel⟩)
  exact (not_lt_of_ge (forest_sample x (Finset.range (4*s)) E Y hsep')) hmany

end BLBC
