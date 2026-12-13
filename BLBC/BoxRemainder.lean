import BLBC.BoxUnion
import BLBC.Extremum
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

open Filter Finset

namespace BLBC

private theorem frac_nonneg {U : Ultrafilter ℕ} {D A : Clouds}
    (hA : BoundedSize U A) (hD : Subcloud U D A) : 0 ≤ fracMass U D A :=
  div_nonneg (mass_nonneg (hA.mono hD)) (mass_nonneg hA)

private theorem frac_self {U : Ultrafilter ℕ} {A : Clouds} (hA : 0 < mass U A) :
    fracMass U A A = 1 := div_self hA.ne'

private theorem square_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ (2 : ℕ)) ^ (2 / 3 : ℝ)) = x ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_natCast_mul hx]
  norm_num

/-- Six exceptional cylinders cover the part of the triple system left out
of the main boxes, with the stated total mass bound. -/
theorem box_remainder {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds} {M η : ℝ}
    (ht : ExtremalBox U l A B C M η) {ρ ε : ℝ} (hr : 0 ≤ ρ) (he : 0 ≤ ε)
    (D E F X Y Z : Clouds)
    (hD : Subcloud U D A) (hE : Subcloud U E B) (hF : Subcloud U F C)
    (hX : Subcloud U X A) (hY : Subcloud U Y B) (hZ : Subcloud U Z C)
    (hDm : fracMass U D A ≤ ρ ^ (2 : ℕ)) (hEm : fracMass U E B ≤ ρ ^ (2 : ℕ))
    (hFm : fracMass U F C ≤ ρ ^ (2 : ℕ))
    (hXm : fracMass U X A ≤ ε) (hYm : fracMass U Y B ≤ ε) (hZm : fracMass U Z C ≤ ε)
    {ι : Type*} (S : Finset ι) (L N R : ι → Clouds)
    (hsub : ∀ i ∈ S, Subcloud U (L i) A ∧ Subcloud U (N i) B ∧ Subcloud U (R i) C)
    (hcov : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ B n, ∀ q ∈ C n,
      z ∈ openSegment ℝ p q →
        (∃ i ∈ S, p ∈ L i n ∧ z ∈ N i n ∧ q ∈ R i n) ∨
        p ∈ D n ∨ z ∈ E n ∨ q ∈ F n ∨
        (p ∈ X n ∧ z ∈ Y n) ∨ (p ∈ X n ∧ q ∈ Z n) ∨ (z ∈ Y n ∧ q ∈ Z n)) :
    triMass U A B C ≤ (∑ i ∈ S, triMass U (L i) (N i) (R i)) +
      M * (3 * ρ ^ (4 / 3 : ℝ) + 3 * ε ^ (4 / 3 : ℝ)) := by
  let d (i : Fin 6) : Clouds := match i.val with
    | 0 => D
    | 3 => X
    | 4 => X
    | _ => A
  let e (i : Fin 6) : Clouds := match i.val with
    | 1 => E
    | 3 => Y
    | 5 => Y
    | _ => B
  let f (i : Fin 6) : Clouds := match i.val with
    | 2 => F
    | 4 => Z
    | 5 => Z
    | _ => C
  let w (i : Fin 6) : ℝ := if i.val < 3 then ρ else ε
  have ha := sub_refl U A
  have hb := sub_refl U B
  have hc := sub_refl U C
  have hsub' (i : Fin 6) : Subcloud U (d i) A ∧ Subcloud U (e i) B ∧ Subcloud U (f i) C := by
    fin_cases i
    · exact ⟨hD, hb, hc⟩
    · exact ⟨ha, hE, hc⟩
    · exact ⟨ha, hb, hF⟩
    · exact ⟨hX, hY, hc⟩
    · exact ⟨hX, hb, hZ⟩
    · exact ⟨ha, hY, hZ⟩
  have hcov' : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ B n, ∀ q ∈ C n,
      z ∈ openSegment ℝ p q →
        (∃ i ∈ S, p ∈ L i n ∧ z ∈ N i n ∧ q ∈ R i n) ∨
        (∃ i ∈ (univ : Finset (Fin 6)), p ∈ d i n ∧ z ∈ e i n ∧ q ∈ f i n) := by
    filter_upwards [hcov] with n h
    intro p hp z hz q hq hseg
    rcases h p hp z hz q hq hseg with hmain | hpD | hzE | hqF | hpz | hpq | hzq
    · exact Or.inl hmain
    · exact Or.inr ⟨0, mem_univ _, hpD, hz, hq⟩
    · exact Or.inr ⟨1, mem_univ _, hp, hzE, hq⟩
    · exact Or.inr ⟨2, mem_univ _, hp, hz, hqF⟩
    · exact Or.inr ⟨3, mem_univ _, hpz.1, hpz.2, hq⟩
    · exact Or.inr ⟨4, mem_univ _, hpq.1, hz, hpq.2⟩
    · exact Or.inr ⟨5, mem_univ _, hp, hzq.1, hzq.2⟩
  have hbox := triMass_cover_two ht.toTriad S (univ : Finset (Fin 6)) L N R d e f
    hsub (fun i _ => hsub' i) hcov'
  have hfrac (i : Fin 6) :
      fracMass U (d i) A * fracMass U (e i) B * fracMass U (f i) C ≤ (w i) ^ (2 : ℕ) := by
    have hXY := mul_le_mul hXm hYm (frac_nonneg ht.hb hY) he
    have hXZ := mul_le_mul hXm hZm (frac_nonneg ht.hc hZ) he
    have hYZ := mul_le_mul hYm hZm (frac_nonneg ht.hc hZ) he
    have hA := frac_self ht.pa
    have hB := frac_self ht.pb
    have hC := frac_self ht.pc
    fin_cases i
    · simpa [d, e, f, w, hA, hB, hC] using hDm
    · simpa [d, e, f, w, hA, hB, hC] using hEm
    · simpa [d, e, f, w, hA, hB, hC] using hFm
    · simpa [d, e, f, w, hA, hB, hC, pow_two] using hXY
    · simpa [d, e, f, w, hA, hB, hC, pow_two] using hXZ
    · simpa [d, e, f, w, hA, hB, hC, pow_two] using hYZ
  have hterm (i : Fin 6) : triMass U (d i) (e i) (f i) ≤ M * (w i) ^ (4 / 3 : ℝ) := by
    have ⟨hdi, hei, hfi⟩ := hsub' i
    have hnonneg : 0 ≤ fracMass U (d i) A * fracMass U (e i) B * fracMass U (f i) C :=
      mul_nonneg (mul_nonneg (frac_nonneg ht.ha hdi) (frac_nonneg ht.hb hei)) (frac_nonneg ht.hc hfi)
    have hwi : 0 ≤ w i := by dsimp only [w]; split <;> assumption
    calc
      _ ≤ M * (fracMass U (d i) A * fracMass U (e i) B * fracMass U (f i) C) ^ (2 / 3 : ℝ) :=
        ht.box _ _ _ hdi hei hfi
      _ ≤ M * ((w i) ^ (2 : ℕ)) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnonneg (hfrac i) (by norm_num)) ht.pos.le
      _ = _ := by rw [square_two_thirds hwi]
  refine hbox.trans (add_le_add_left ?_ _)
  calc
    _ ≤ ∑ i : Fin 6, M * (w i) ^ (4 / 3 : ℝ) := sum_le_sum (fun i _ => hterm i)
    _ = _ := by simp [w, Fin.sum_univ_succ]; ring

end BLBC
