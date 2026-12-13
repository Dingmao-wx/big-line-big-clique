import BLBC.Incidence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Topology

namespace BLBC.Incidence

private noncomputable def phase (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I)

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_neg (x : ℝ) : phase (-x) = (starRingEnd ℂ) (phase x) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

private theorem characteristic_zero (a : ℝ → ℝ) (has : HasSum a 1) :
    discreteCharacteristic a 0 = 1 := by
  simp only [discreteCharacteristic, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_tsum, has.tsum_eq, Complex.ofReal_one]

private theorem norm_characteristic_neg (a : ℝ → ℝ) (t : ℝ) :
    ‖discreteCharacteristic a (-t)‖ = ‖discreteCharacteristic a t‖ := by
  have h : discreteCharacteristic a (-t) = (starRingEnd ℂ) (discreteCharacteristic a t) := by
    change (∑' x, (a x : ℂ) * phase ((-t) * x)) =
      (starRingEnd ℂ) (∑' x, (a x : ℂ) * phase (t * x))
    simp only [neg_mul, phase_neg, Complex.conj_tsum, map_mul, Complex.conj_ofReal]
  rw [h, ← Complex.star_def, norm_star]

private theorem pair_characteristic_hasSum (a b : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (has : HasSum a 1) (hbs : HasSum b 1)
    (u v : ℝ) :
    HasSum (fun p : ℝ × ℝ => (a p.1 * b p.2) • phase (u * p.1 + v * p.2))
      (discreteCharacteristic a u * discreteCharacteristic b v) := by
  let f (x : ℝ) : ℂ := (a x : ℂ) * phase (u * x)
  let g (x : ℝ) : ℂ := (b x : ℂ) * phase (v * x)
  have hf : Summable (‖f ·‖) := by
    simpa only [f, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg, ha] using has.summable
  have hg : Summable (‖g ·‖) := by
    simpa only [g, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg, hb] using hbs.summable
  have H : HasSum (fun p : ℝ × ℝ => f p.1 * g p.2)
      ((∑' x, f x) * (∑' x, g x)) :=
    hf.of_norm.hasSum.mul hg.of_norm.hasSum (summable_mul_of_summable_norm hf hg)
  have heq (p : ℝ × ℝ) : f p.1 * g p.2 = (a p.1 * b p.2) • phase (u * p.1 + v * p.2) := by
    simp only [f, g, Complex.real_smul, Complex.ofReal_mul, phase_add]
    ring
  change HasSum _ (discreteCharacteristic a u * discreteCharacteristic b v) at H
  simpa only [heq] using H

private theorem pair_law_hasSum (a b : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (has : HasSum a 1) (hbs : HasSum b 1) :
    HasSum (fun p : ℝ × ℝ => a p.1 * b p.2) 1 := by
  have H := pair_characteristic_hasSum a b ha hb has hbs 0 0
  simp only [zero_mul, add_zero, phase, Complex.ofReal_zero, Complex.exp_zero,
    Complex.real_smul, mul_one, characteristic_zero a has, characteristic_zero b hbs] at H
  simpa only [Complex.ofReal_re, Complex.one_re] using Complex.hasSum_re H

private def addCoordinate : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp [add_comm]

private theorem first_third_law_hasSum (a c : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hc : ∀ x, 0 ≤ c x) (has : HasSum a 1) (hcs : HasSum c 1) :
    HasSum (fun p : ℝ × ℝ => a p.1 * c (p.1 + p.2)) 1 :=
  addCoordinate.hasSum_iff.mpr (pair_law_hasSum a c ha hc has hcs)

/-- The additive three-way overlap, with the triples indexed by their first two coordinates. -/
noncomputable def additiveOverlap (a b c : ℝ → ℝ) : ℝ :=
  ∑' p : ℝ × ℝ, (a p.1 * b p.2 * c (p.1 + p.2)) ^ (2 / 3 : ℝ)

/-- The L1 distance between the (i,j) and (i,k) sampling laws on i+j=k. -/
noncomputable def pairLawDistance (a b c : ℝ → ℝ) : ℝ :=
  ∑' p : ℝ × ℝ, |a p.1 * b p.2 - a p.1 * c (p.1 + p.2)|

private theorem additive_overlap_swap (a b c : ℝ → ℝ) :
    additiveOverlap b a c = additiveOverlap a b c := by
  unfold additiveOverlap
  let f (p : ℝ × ℝ) := (a p.1 * b p.2 * c (p.1 + p.2)) ^ (2 / 3 : ℝ)
  simpa only [f, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    mul_comm (a _) (b _), add_comm] using (Equiv.prodComm ℝ ℝ).tsum_eq f

private theorem pair_law_distance_summable (a b c : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (has : HasSum a 1) (hbs : HasSum b 1) (hcs : HasSum c 1) :
    Summable (fun p : ℝ × ℝ => |a p.1 * b p.2 - a p.1 * c (p.1 + p.2)|) :=
by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((pair_law_hasSum a b ha hb has hbs).summable.add
      (first_third_law_hasSum a c ha hc has hcs).summable)
  intro p
  have hP := mul_nonneg (ha p.1) (hb p.2)
  have hQ := mul_nonneg (ha p.1) (hc (p.1 + p.2))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A three-way overlap close to one forces the corresponding pair laws close in L1. -/
theorem pair_law_distance_le (a b c : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (has : HasSum a 1) (hbs : HasSum b 1) (hcs : HasSum c 1) :
    pairLawDistance a b c ≤ 2 * Real.sqrt (2 - 2 * (additiveOverlap a b c) ^ (3 / 2 : ℝ)) := by
  let P (p : ℝ × ℝ) := a p.1 * b p.2
  let Q (p : ℝ × ℝ) := a p.1 * c (p.1 + p.2)
  let R (p : ℝ × ℝ) := b p.2 * c (p.1 + p.2)
  have hR : HasSum R 1 := by
    simpa only [R, Function.comp_def, Equiv.trans_apply, Equiv.prodComm_apply,
      addCoordinate, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, add_comm] using
      ((Equiv.prodComm ℝ ℝ).trans addCoordinate).hasSum_iff.mpr (pair_law_hasSum b c hb hc hbs hcs)
  have hterm (p : ℝ × ℝ) :
      (P p * Q p * R p) ^ (1 / 3 : ℝ) =
        (a p.1 * b p.2 * c (p.1 + p.2)) ^ (2 / 3 : ℝ) := by
    have hprod : P p * Q p * R p = (a p.1 * b p.2 * c (p.1 + p.2)) ^ (2 : ℕ) := by
      dsimp [P, Q, R]
      ring
    rw [hprod, ← Real.rpow_natCast_mul (mul_nonneg (mul_nonneg (ha p.1) (hb p.2)) (hc _))]
    norm_num
  simpa only [hterm, P, Q, additiveOverlap, pairLawDistance] using
    l1_le_three_overlap P Q R (fun p => mul_nonneg (ha p.1) (hb p.2))
      (fun p => mul_nonneg (ha p.1) (hc _)) (fun p => mul_nonneg (hb p.2) (hc _))
      (pair_law_hasSum a b ha hb has hbs) (first_third_law_hasSum a c ha hc has hcs) hR

/-- Testing the two pair laws on the j and k marginals bounds the two
corresponding approximate product identities for the characteristic moduli. -/
theorem characteristic_marginals (a b c : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (has : HasSum a 1) (hbs : HasSum b 1) (hcs : HasSum c 1) (t : ℝ) :
    |‖discreteCharacteristic b t‖ -
      ‖discreteCharacteristic a t‖ * ‖discreteCharacteristic c t‖| ≤ pairLawDistance a b c ∧
    |‖discreteCharacteristic c t‖ -
      ‖discreteCharacteristic a t‖ * ‖discreteCharacteristic b t‖| ≤ pairLawDistance a b c := by
  let P (p : ℝ × ℝ) := a p.1 * b p.2
  let Q (p : ℝ × ℝ) := a p.1 * c (p.1 + p.2)
  have htest (F : ℝ × ℝ → ℂ) (hF : ∀ p, ‖F p‖ ≤ 1) :
      |‖∑' p, P p • F p‖ - ‖∑' p, Q p • F p‖| ≤ pairLawDistance a b c :=
    norm_test_diff_le_l1 P Q F (fun p => mul_nonneg (ha p.1) (hb p.2))
      (fun p => mul_nonneg (ha p.1) (hc _)) (pair_law_hasSum a b ha hb has hbs).summable
      (first_third_law_hasSum a c ha hc has hcs).summable hF
      (pair_law_distance_summable a b c ha hb hc has hbs hcs)
  have hPj : HasSum (fun p : ℝ × ℝ => P p • phase (t * p.2)) (discreteCharacteristic b t) := by
    simpa only [P, zero_mul, zero_add, characteristic_zero a has, one_mul] using
      pair_characteristic_hasSum a b ha hb has hbs 0 t
  have hQj : HasSum (fun p : ℝ × ℝ => Q p • phase (t * p.2))
      (discreteCharacteristic a (-t) * discreteCharacteristic c t) := by
    have he (p : ℝ × ℝ) : (-t) * p.1 + t * (p.1 + p.2) = t * p.2 := by ring
    simpa only [Q, Function.comp_def, addCoordinate, Equiv.coe_fn_mk, he] using
      addCoordinate.hasSum_iff.mpr (pair_characteristic_hasSum a c ha hc has hcs (-t) t)
  have hPk : HasSum (fun p : ℝ × ℝ => P p • phase (t * (p.1 + p.2)))
      (discreteCharacteristic a t * discreteCharacteristic b t) := by
    simpa only [P, mul_add] using pair_characteristic_hasSum a b ha hb has hbs t t
  have hQk : HasSum (fun p : ℝ × ℝ => Q p • phase (t * (p.1 + p.2))) (discreteCharacteristic c t) := by
    simpa only [Q, Function.comp_def, addCoordinate, Equiv.coe_fn_mk, zero_mul, zero_add,
      characteristic_zero a has, one_mul] using
      addCoordinate.hasSum_iff.mpr (pair_characteristic_hasSum a c ha hc has hcs 0 t)
  constructor
  · simpa only [hPj.tsum_eq, hQj.tsum_eq, norm_mul, norm_characteristic_neg] using
      htest (fun p => phase (t * p.2)) (fun p => (norm_phase (t * p.2)).le)
  · have hk := htest (fun p => phase (t * (p.1 + p.2))) (fun p => (norm_phase _).le)
    simpa only [hPk.tsum_eq, hQk.tsum_eq, norm_mul, abs_sub_comm] using hk

/-- Quantitative stability for Lemma 9. If e bounds the L1 errors estimated
from the overlap and is small, compatible atoms have mass at least 1 - 4e. -/
theorem additive_overlap_stability (a b c : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (has : HasSum a 1) (hbs : HasSum b 1) (hcs : HasSum c 1) {e : ℝ}
    (herr : 2 * Real.sqrt (2 - 2 * (additiveOverlap a b c) ^ (3 / 2 : ℝ)) ≤ e)
    (he : e ≤ 1 / 16) :
    ∃ i j k, i + j = k ∧ 1 - 4 * e ≤ a i ∧ 1 - 4 * e ≤ b j ∧ 1 - 4 * e ≤ c k := by
  have he₀ : 0 ≤ e := le_trans (by positivity) herr
  have hab := (pair_law_distance_le a b c ha hb hc has hbs hcs).trans herr
  have hba : pairLawDistance b a c ≤ e := by
    refine (pair_law_distance_le b a c hb ha hc hbs has hcs).trans ?_
    rwa [additive_overlap_swap]
  obtain ⟨i, j, k, hi, hj, hk⟩ := large_atoms_of_characteristic_products a b c ha hb hc
    has hbs hcs he₀ (by linarith)
    (fun t => ((characteristic_marginals b a c hb ha hc hbs has hcs t).1).trans hba)
    (fun t => ((characteristic_marginals a b c ha hb hc has hbs hcs t).1).trans hab)
    (fun t => ((characteristic_marginals a b c ha hb hc has hbs hcs t).2).trans hab)
  have hS := pair_law_distance_summable a b c ha hb hc has hbs hcs
  have hpoint : |a i * b j - a i * c (i + j)| ≤ e :=
    (hS.le_tsum (i, j) (fun _ _ => abs_nonneg _)).trans hab
  have hprod : (3 / 8 : ℝ) ≤ a i * (b j + c k - 1) := by
    calc
      _ = (3 / 4) * (1 / 2) := by norm_num
      _ ≤ a i * (b j + c k - 1) := mul_le_mul (by linarith) (by linarith) (by norm_num) (ha i)
  exact ⟨i, j, k, heavy_atoms_compatible a b c i j k (ha i) hc hcs
    (hpoint.trans_lt (lt_of_lt_of_le (by linarith) hprod)), hi, hj, hk⟩

private theorem strict_max_of_mass_gt_half (a : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (has : HasSum a 1) {x : ℝ} (hx : 1 / 2 < a x) :
    ∀ y, y ≠ x → a y < a x := by
  classical
  intro y hne
  have htwo := has.summable.sum_le_tsum ({y, x} : Finset ℝ) (fun z _ => ha z)
  simp only [Finset.sum_insert, Finset.mem_singleton, hne, not_false_eq_true,
    Finset.sum_singleton, has.tsum_eq] at htwo
  linarith

/-- As the overlap tends to one, the unique largest atoms eventually satisfy
the additive equation and their masses approach one. -/
theorem eventually_largest_atoms_of_overlap_tendsto_one {ι : Type*} {l : Filter ι}
    (a b c : ι → ℝ → ℝ)
    (ha : ∀ n x, 0 ≤ a n x) (hb : ∀ n x, 0 ≤ b n x) (hc : ∀ n x, 0 ≤ c n x)
    (has : ∀ n, HasSum (a n) 1) (hbs : ∀ n, HasSum (b n) 1) (hcs : ∀ n, HasSum (c n) 1)
    (h : Tendsto (fun n => additiveOverlap (a n) (b n) (c n)) l (𝓝 1))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in l, ∃ i j k, i + j = k ∧
      (∀ x, x ≠ i → a n x < a n i) ∧ (∀ x, x ≠ j → b n x < b n j) ∧
      (∀ x, x ≠ k → c n x < c n k) ∧
      1 - η ≤ a n i ∧ 1 - η ≤ b n j ∧ 1 - η ≤ c n k := by
  let e : ℝ := min (1 / 16) (η / 4)
  have he : e ≤ 1 / 16 := min_le_left _ _
  have heη : 4 * e ≤ η := by linarith [min_le_right (1 / 16 : ℝ) (η / 4)]
  have he₀ : 0 < e := lt_min (by norm_num) (by positivity)
  have hec : ContinuousAt (fun H : ℝ => 2 * Real.sqrt (2 - 2 * H ^ (3 / 2 : ℝ))) 1 :=
    (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_rpow_const (by norm_num)))))).continuousAt
  have ht : Tendsto
      (fun n => 2 * Real.sqrt (2 - 2 * (additiveOverlap (a n) (b n) (c n)) ^ (3 / 2 : ℝ)))
      l (𝓝 0) := by
    simpa only [Function.comp_def, Real.one_rpow, mul_one, sub_self, Real.sqrt_zero, mul_zero] using
      hec.tendsto.comp h
  filter_upwards [(tendsto_order.1 ht).2 e he₀] with n hn
  obtain ⟨i, j, k, hijk, hi, hj, hk⟩ :=
    additive_overlap_stability (a n) (b n) (c n) (ha n) (hb n) (hc n)
      (has n) (hbs n) (hcs n) hn.le he
  exact ⟨i, j, k, hijk, strict_max_of_mass_gt_half (a n) (ha n) (has n) (by linarith),
    strict_max_of_mass_gt_half (b n) (hb n) (hbs n) (by linarith),
    strict_max_of_mass_gt_half (c n) (hc n) (hcs n) (by linarith),
    by linarith, by linarith, by linarith⟩

end BLBC.Incidence



