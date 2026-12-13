import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

open Filter Topology

namespace BLBC.Incidence

private theorem holder_two_two : (2 : ℝ).HolderConjugate 2 :=
  Real.holderConjugate_iff.mpr (by norm_num)

private theorem holder_three_halves_three : (3 / 2 : ℝ).HolderConjugate 3 :=
  Real.holderConjugate_iff.mpr (by norm_num)

private theorem sqrt_product {a b : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b :=
  Real.sqrt_mul ha b

/-- For two discrete probability laws the square-root affinity is summable and at most one. -/
theorem affinity_le_one {ι : Type*} (P Q : ι → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hPs : HasSum P 1) (hQs : HasSum Q 1) :
    (Summable fun i => Real.sqrt (P i * Q i)) ∧
    (∑' i, Real.sqrt (P i * Q i)) ≤ 1 := by
  have hP₂ : (fun i => (Real.sqrt (P i)) ^ (2 : ℝ)) = P := by
    funext i
    rw [Real.rpow_two, Real.sq_sqrt (hP i)]
  have hQ₂ : (fun i => (Real.sqrt (Q i)) ^ (2 : ℝ)) = Q := by
    funext i
    rw [Real.rpow_two, Real.sq_sqrt (hQ i)]
  have H := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg holder_two_two
    (fun i => Real.sqrt_nonneg (P i)) (fun i => Real.sqrt_nonneg (Q i))
    (hP₂.symm ▸ hPs.summable) (hQ₂.symm ▸ hQs.summable)
  simpa only [sqrt_product (hP _), hP₂, hQ₂, hPs.tsum_eq, hQs.tsum_eq,
    Real.one_rpow, mul_one] using H

/-- Lemma 9's Hölder estimate of the three-way overlap by any two-way affinity.
The indexing type can be the set of triples on the additive equation. -/
theorem three_overlap_le_affinity {ι : Type*} (P Q R : ι → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (hR : ∀ i, 0 ≤ R i)
    (hPs : HasSum P 1) (hQs : HasSum Q 1) (hRs : HasSum R 1) :
    (Summable fun i => (P i * Q i * R i) ^ (1 / 3 : ℝ)) ∧
    (∑' i, (P i * Q i * R i) ^ (1 / 3 : ℝ)) ≤
      (∑' i, Real.sqrt (P i * Q i)) ^ (2 / 3 : ℝ) := by
  let A : ι → ℝ := fun i => Real.sqrt (P i * Q i)
  have hA i : 0 ≤ A i := Real.sqrt_nonneg _
  have hAs : Summable A := (affinity_le_one P Q hP hQ hPs hQs).1
  have hAp : (fun i => (A i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ)) = A := by
    funext i
    rw [← Real.rpow_mul (hA i)]
    norm_num
  have hRp : (fun i => (R i ^ (1 / 3 : ℝ)) ^ (3 : ℝ)) = R := by
    funext i
    rw [← Real.rpow_mul (hR i)]
    norm_num
  have hprod i : A i ^ (2 / 3 : ℝ) * R i ^ (1 / 3 : ℝ) =
      (P i * Q i * R i) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg (hP i) (hQ i)) (hR i)]
    congr 1
    change (Real.sqrt (P i * Q i)) ^ (2 / 3 : ℝ) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (hP i) (hQ i))]
    norm_num
  have H := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg holder_three_halves_three
    (fun i => Real.rpow_nonneg (hA i) (2 / 3 : ℝ)) (fun i => Real.rpow_nonneg (hR i) (1 / 3 : ℝ))
    (hAp.symm ▸ hAs) (hRp.symm ▸ hRs.summable)
  have h_exp : (1 / (3 / 2) : ℝ) = 2 / 3 := by norm_num
  simpa only [hprod, hAp, hRp, hRs.tsum_eq, Real.one_rpow, mul_one, h_exp] using H

/-- Lemma 9's upper bound on the overlap of three discrete probability laws. -/
theorem three_overlap_le_one {ι : Type*} (P Q R : ι → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (hR : ∀ i, 0 ≤ R i)
    (hPs : HasSum P 1) (hQs : HasSum Q 1) (hRs : HasSum R 1) :
    (∑' i, (P i * Q i * R i) ^ (1 / 3 : ℝ)) ≤ 1 := by
  have hA₀ : 0 ≤ ∑' i, Real.sqrt (P i * Q i) := tsum_nonneg (fun _ => Real.sqrt_nonneg _)
  have hA₁ := (affinity_le_one P Q hP hQ hPs hQs).2
  calc
    _ ≤ (∑' i, Real.sqrt (P i * Q i)) ^ (2 / 3 : ℝ) :=
      (three_overlap_le_affinity P Q R hP hQ hR hPs hQs hRs).2
    _ ≤ (1 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hA₀ hA₁ (by norm_num)
    _ = 1 := Real.one_rpow _


/-- The square-root affinity controls the L1 distance of discrete probability laws. -/
theorem l1_le_affinity {ι : Type*} (P Q : ι → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hPs : HasSum P 1) (hQs : HasSum Q 1) :
    (Summable fun i => |P i - Q i|) ∧
    (∑' i, |P i - Q i|) ≤ 2 * Real.sqrt (2 - 2 * ∑' i, Real.sqrt (P i * Q i)) := by
  let F : ι → ℝ := fun i => Real.sqrt (P i * Q i)
  let A : ℝ := ∑' i, F i
  obtain ⟨hFs, hA₁⟩ := affinity_le_one P Q hP hQ hPs hQs
  have hA₀ : 0 ≤ A := tsum_nonneg (fun _ => Real.sqrt_nonneg _)
  have hA : HasSum F A := hFs.hasSum
  let f : ι → ℝ := fun i => |Real.sqrt (P i) - Real.sqrt (Q i)|
  let g : ι → ℝ := fun i => Real.sqrt (P i) + Real.sqrt (Q i)
  have hf i : 0 ≤ f i := abs_nonneg _
  have hg i : 0 ≤ g i := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hf_eq : (fun i => (f i) ^ (2 : ℝ)) = fun i => P i + Q i - 2 * F i := by
    funext i
    rw [Real.rpow_two]
    change |Real.sqrt (P i) - Real.sqrt (Q i)| ^ 2 = P i + Q i - 2 * Real.sqrt (P i * Q i)
    rw [sq_abs, sqrt_product (hP i)]
    nlinarith [Real.sq_sqrt (hP i), Real.sq_sqrt (hQ i)]
  have hg_eq : (fun i => (g i) ^ (2 : ℝ)) = fun i => P i + Q i + 2 * F i := by
    funext i
    rw [Real.rpow_two]
    change (Real.sqrt (P i) + Real.sqrt (Q i)) ^ 2 = P i + Q i + 2 * Real.sqrt (P i * Q i)
    rw [sqrt_product (hP i)]
    nlinarith [Real.sq_sqrt (hP i), Real.sq_sqrt (hQ i)]
  have hfg i : f i * g i = |P i - Q i| := by
    change |Real.sqrt (P i) - Real.sqrt (Q i)| * g i = _
    rw [← abs_of_nonneg (hg i), ← abs_mul]
    congr 1
    change (Real.sqrt (P i) - Real.sqrt (Q i)) * (Real.sqrt (P i) + Real.sqrt (Q i)) = _
    nlinarith [Real.sq_sqrt (hP i), Real.sq_sqrt (hQ i)]
  have hneg : 0 ≤ 2 - 2 * A := by linarith
  have hpos : 0 ≤ 2 + 2 * A := by linarith
  have hf_sum : HasSum (fun i => (f i) ^ (2 : ℝ)) (Real.sqrt (2 - 2 * A) ^ (2 : ℝ)) := by
    rw [hf_eq, Real.rpow_two, Real.sq_sqrt hneg]
    simpa only [one_add_one_eq_two] using (hPs.add hQs).sub (hA.mul_left 2)
  have hg_sum : HasSum (fun i => (g i) ^ (2 : ℝ)) (Real.sqrt (2 + 2 * A) ^ (2 : ℝ)) := by
    rw [hg_eq, Real.rpow_two, Real.sq_sqrt hpos]
    simpa only [one_add_one_eq_two] using (hPs.add hQs).add (hA.mul_left 2)
  obtain ⟨B, -, hB, hBs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg holder_two_two
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hf hg hf_sum hg_sum
  simp only [hfg] at hBs
  have hB' : Real.sqrt (2 + 2 * A) ≤ 2 := by
    calc
      _ ≤ Real.sqrt ((2 : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        change A ≤ 1 at hA₁
        nlinarith
      _ = 2 := Real.sqrt_sq (by norm_num)
  refine ⟨hBs.summable, ?_⟩
  rw [hBs.tsum_eq, mul_comm (2 : ℝ)]
  exact hB.trans (mul_le_mul_of_nonneg_left hB' (Real.sqrt_nonneg _))

/-- Changing the law changes the norm of the expectation of a bounded test by at most L1. -/
theorem norm_test_diff_le_l1 {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P Q : ι → ℝ) (F : ι → E)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hPs : Summable P) (hQs : Summable Q) (hF : ∀ i, ‖F i‖ ≤ 1)
    (hD : Summable fun i => |P i - Q i|) :
    |‖∑' i, P i • F i‖ - ‖∑' i, Q i • F i‖| ≤ ∑' i, |P i - Q i| := by
  have h_smul (r : ℝ) i : ‖r • F i‖ ≤ |r| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF i)
  have hPF : Summable fun i => P i • F i :=
    Summable.of_norm_bounded P hPs fun i => (h_smul (P i) i).trans_eq (abs_of_nonneg (hP i))
  have hQF : Summable fun i => Q i • F i :=
    Summable.of_norm_bounded Q hQs fun i => (h_smul (Q i) i).trans_eq (abs_of_nonneg (hQ i))
  calc
    _ ≤ ‖(∑' i, P i • F i) - (∑' i, Q i • F i)‖ := abs_norm_sub_norm_le _ _
    _ = ‖∑' i, (P i - Q i) • F i‖ := by
      simp only [sub_smul, hPF.tsum_sub hQF]
    _ ≤ _ := tsum_of_norm_bounded hD.hasSum fun i => h_smul (P i - Q i) i

/-- High three-way overlap gives a uniform bound for the L1 error between two laws. -/
theorem l1_le_three_overlap {ι : Type*} (P Q R : ι → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i) (hR : ∀ i, 0 ≤ R i)
    (hPs : HasSum P 1) (hQs : HasSum Q 1) (hRs : HasSum R 1) :
    (∑' i, |P i - Q i|) ≤
      2 * Real.sqrt (2 - 2 * (∑' i, (P i * Q i * R i) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ)) := by
  have hA : 0 ≤ ∑' i, Real.sqrt (P i * Q i) := tsum_nonneg (fun _ => Real.sqrt_nonneg _)
  have h := (three_overlap_le_affinity P Q R hP hQ hR hPs hQs hRs).2
  have hp := Real.rpow_le_rpow
    (tsum_nonneg fun i => Real.rpow_nonneg (mul_nonneg (mul_nonneg (hP i) (hQ i)) (hR i)) (1 / 3 : ℝ))
    h (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  rw [← Real.rpow_mul hA] at hp
  norm_num at hp
  refine (l1_le_affinity P Q hP hQ hPs hQs).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.sqrt_le_sqrt (by linarith)

private theorem pair_mass_hasSum {ι κ : Type*} {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (has : HasSum a 1) (hbs : HasSum b 1) :
    HasSum (fun p : ι × κ => a p.1 * b p.2) 1 := by
  have hsa : Summable fun i => ‖a i‖ := by simpa [Real.norm_eq_abs, abs_of_nonneg, ha] using has.summable
  have hsb : Summable fun i => ‖b i‖ := by simpa [Real.norm_eq_abs, abs_of_nonneg, hb] using hbs.summable
  simpa only [mul_one] using has.mul hbs (summable_mul_of_summable_norm hsa hsb)

private def addSecond : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by ext <;> simp [add_sub_cancel_left]
  right_inv p := by ext <;> simp [add_comm]

/-- Lemma 9 on the equation `i + j = k`, indexed by the pair `(i,j)`. -/
theorem additive_overlap_le_one (a b c : ℝ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (has : HasSum a 1) (hbs : HasSum b 1) (hcs : HasSum c 1) :
    (∑' p : ℝ × ℝ, (a p.1 * b p.2 * c (p.1 + p.2)) ^ (2 / 3 : ℝ)) ≤ 1 := by
  let P : ℝ × ℝ → ℝ := fun p => a p.1 * b p.2
  let Q : ℝ × ℝ → ℝ := fun p => a p.1 * c (p.1 + p.2)
  let R : ℝ × ℝ → ℝ := fun p => b p.2 * c (p.1 + p.2)
  have hP : HasSum P 1 := pair_mass_hasSum ha hb has hbs
  have hQ : HasSum Q 1 := addSecond.hasSum_iff.mpr (pair_mass_hasSum ha hc has hcs)
  have hR : HasSum R 1 := by
    simpa only [R, Function.comp_def, Equiv.trans_apply, Equiv.prodComm_apply,
      addSecond, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, add_comm] using
      ((Equiv.prodComm ℝ ℝ).trans addSecond).hasSum_iff.mpr (pair_mass_hasSum hb hc hbs hcs)
  have hterm p : (P p * Q p * R p) ^ (1 / 3 : ℝ) =
      (a p.1 * b p.2 * c (p.1 + p.2)) ^ (2 / 3 : ℝ) := by
    have hprod : P p * Q p * R p = (a p.1 * b p.2 * c (p.1 + p.2)) ^ (2 : ℕ) := by
      dsimp [P, Q, R]
      ring
    rw [hprod, ← Real.rpow_natCast_mul (mul_nonneg (mul_nonneg (ha p.1) (hb p.2)) (hc _))]
    norm_num
  simpa only [hterm] using
    three_overlap_le_one P Q R (fun p => mul_nonneg (ha p.1) (hb p.2))
      (fun p => mul_nonneg (ha p.1) (hc _)) (fun p => mul_nonneg (hb p.2) (hc _)) hP hQ hR

/-- Heavy atoms of the three laws are compatible once the pair laws are close
at the coordinate determined by the first two principal atoms. -/
theorem heavy_atoms_compatible (a b c : ℝ → ℝ) (i j k : ℝ)
    (ha : 0 ≤ a i) (hc : ∀ x, 0 ≤ c x) (hcs : HasSum c 1)
    (hclose : |a i * b j - a i * c (i + j)| < a i * (b j + c k - 1)) :
    i + j = k := by
  classical
  by_contra hne
  have htwo := hcs.summable.sum_le_tsum ({i + j, k} : Finset ℝ) (fun x _ => hc x)
  simp only [Finset.sum_insert, Finset.mem_singleton, hne, not_false_eq_true,
    Finset.sum_singleton, hcs.tsum_eq] at htwo
  have hbound : a i * (b j + c k - 1) ≤ a i * b j - a i * c (i + j) := by
    calc
      _ ≤ a i * (b j - c (i + j)) :=
        mul_le_mul_of_nonneg_left (by linarith) ha
      _ = _ := mul_sub _ _ _
  exact (not_lt_of_ge (hbound.trans (le_abs_self _))) hclose

private theorem no_half {x y z e : ℝ}
    (he₀ : 0 ≤ e) (he : e < 1 / 4)
    (hx : x = 1 / 2) (hz₀ : 0 ≤ z)
    (hxy : x ≤ y * z + e) (hyz : y ≤ x * z + e) (hzx : z ≤ x * y + e) :
    False := by
  rw [hx] at hxy hyz hzx
  have hy : y ≤ 2 * e := by linarith
  have hz : z ≤ 2 * e := by linarith
  have hp := mul_le_mul hy hz hz₀ (show 0 ≤ 2 * e by positivity)
  have he' : 4 * e ^ 2 ≤ e := by
    nlinarith [mul_nonneg he₀ (sub_nonneg.mpr he.le)]
  nlinarith

private theorem one_sub_four_mul_le_sq {x y z e : ℝ}
    (he : 0 ≤ e) (hx : 1 / 2 < x) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hxy : x ≤ y * z + e) (hyz : y ≤ x * z + e) :
    1 - 4 * e ≤ z ^ 2 := by
  have hzsq : 0 ≤ 1 - z ^ 2 := by
    nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr hz₁)]
  have hp := mul_le_mul_of_nonneg_right hyz hz₀
  have hq := mul_le_mul_of_nonneg_left hz₁ he
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) hzsq]

/-- Lemma 9: continuous moduli starting at one cannot cross one half.
The three approximate product identities give a uniform lower bound on their squares. -/
theorem characteristic_moduli_sq {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    (x y z : α → ℝ) (t₀ : α) {e : ℝ} (he₀ : 0 ≤ e) (he : e < 1 / 4)
    (hxc : Continuous x) (hyc : Continuous y) (hzc : Continuous z)
    (hx₀ : x t₀ = 1) (hy₀ : y t₀ = 1) (hz₀ : z t₀ = 1)
    (hxb : ∀ t, x t ∈ Set.Icc (0 : ℝ) 1)
    (hyb : ∀ t, y t ∈ Set.Icc (0 : ℝ) 1)
    (hzb : ∀ t, z t ∈ Set.Icc (0 : ℝ) 1)
    (hxy : ∀ t, |x t - y t * z t| ≤ e)
    (hyz : ∀ t, |y t - x t * z t| ≤ e)
    (hzx : ∀ t, |z t - x t * y t| ≤ e) (t : α) :
    1 - 4 * e ≤ (x t) ^ 2 ∧ 1 - 4 * e ≤ (y t) ^ 2 ∧ 1 - 4 * e ≤ (z t) ^ 2 := by
  have hx t : x t ≤ y t * z t + e := by linarith [(abs_le.mp (hxy t)).2]
  have hy t : y t ≤ z t * x t + e := by
    rw [mul_comm (z t)]
    linarith [(abs_le.mp (hyz t)).2]
  have hz t : z t ≤ x t * y t + e := by linarith [(abs_le.mp (hzx t)).2]
  let m : α → ℝ := fun s => min (x s) (min (y s) (z s))
  have hm₀ : m t₀ = 1 := by simp [m, hx₀, hy₀, hz₀]
  classical
  have hm : 1 / 2 < m t := by
    by_contra! ht
    have hmc : Continuous m := hxc.min (hyc.min hzc)
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (m t) (m t₀) := ⟨ht, by rw [hm₀]; norm_num⟩
    obtain ⟨s, -, hs⟩ :=
      isPreconnected_univ.intermediate_value (Set.mem_univ t) (Set.mem_univ t₀)
        hmc.continuousOn hhalf
    change min (x s) (min (y s) (z s)) = 1 / 2 at hs
    rcases min_choice (x s) (min (y s) (z s)) with h | h
    · exact no_half he₀ he (h.symm.trans hs) (hzb s).1 (hx s)
        (by simpa only [mul_comm (z s) (x s)] using hy s) (hz s)
    · rcases min_choice (y s) (z s) with h' | h'
      · exact no_half he₀ he ((h.trans h').symm.trans hs) (hxb s).1 (hy s)
          (by simpa only [mul_comm (x s) (y s)] using hz s) (hx s)
      · exact no_half he₀ he ((h.trans h').symm.trans hs) (hyb s).1 (hz s)
          (by simpa only [mul_comm (y s) (z s)] using hx s) (hy s)
  have hxt : 1 / 2 < x t := hm.trans_le (min_le_left _ _)
  have hyt : 1 / 2 < y t := hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzt : 1 / 2 < z t := hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨one_sub_four_mul_le_sq he₀ hyt (hxb t).1 (hxb t).2 (hy t)
    (by simpa only [mul_comm (x t) (y t)] using hz t),
    one_sub_four_mul_le_sq he₀ hzt (hyb t).1 (hyb t).2 (hz t)
      (by simpa only [mul_comm (y t) (z t)] using hx t),
    one_sub_four_mul_le_sq he₀ hxt (hzb t).1 (hzb t).2 (hx t)
      (by simpa only [mul_comm (z t) (x t)] using hy t)⟩

/-- The characteristic function of a discrete law on the real line. -/
noncomputable def discreteCharacteristic (a : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∑' x, (a x : ℂ) * Complex.exp ((↑(t * x) : ℂ) * Complex.I)

private noncomputable def shiftAverage : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, t => f t
  | s :: shifts, f, t => (shiftAverage shifts f t + shiftAverage shifts f (t + s)) / 2

private theorem shiftAverage_ge (shifts : List ℝ) {f : ℝ → ℝ} {l : ℝ}
    (h : ∀ t, l ≤ f t) (t : ℝ) : l ≤ shiftAverage shifts f t := by
  induction shifts generalizing t with
  | nil => exact h t
  | cons s shifts ih =>
    rw [shiftAverage]
    linarith [ih t, ih (t + s)]

private theorem shiftAverage_le (shifts : List ℝ) {f : ℝ → ℝ} {u : ℝ}
    (h : ∀ t, f t ≤ u) (t : ℝ) : shiftAverage shifts f t ≤ u := by
  induction shifts generalizing t with
  | nil => exact h t
  | cons s shifts ih =>
    rw [shiftAverage]
    linarith [ih t, ih (t + s)]

private theorem shiftAverage_hasSum {ι : Type*} (shifts : List ℝ)
    (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (h : ∀ t, HasSum (fun i => f i t) (g t)) (t : ℝ) :
    HasSum (fun i => shiftAverage shifts (f i) t) (shiftAverage shifts g t) := by
  induction shifts generalizing t with
  | nil => exact h t
  | cons s shifts ih =>
    simpa only [shiftAverage] using ((ih t).add (ih (t + s))).div_const 2

/-- A shift that changes a function's sign makes its two-point average vanish. -/
private theorem shiftAverage_eq_zero {f : ℝ → ℝ} {a : ℝ} (h : ∀ t, f (t + a) = -f t)
    {shifts : List ℝ} (ha : a ∈ shifts) (t : ℝ) : shiftAverage shifts f t = 0 := by
  have h_shift (S : List ℝ) (t : ℝ) : shiftAverage S f (t + a) = -shiftAverage S f t := by
    induction S generalizing t with
    | nil => exact h t
    | cons s S ih =>
      rw [shiftAverage, shiftAverage, add_right_comm t a s, ih, ih]
      ring
  induction shifts generalizing t with
  | nil => simp at ha
  | cons s shifts ih =>
    rcases List.mem_cons.mp ha with rfl | hs
    · rw [shiftAverage, h_shift]
      ring
    · simp only [shiftAverage, ih hs, zero_add, zero_div]

private theorem shiftAverage_const_mul (S : List ℝ) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftAverage S (fun u => a * f u) t = a * shiftAverage S f t := by
  induction S generalizing t with
  | nil => rfl
  | cons s S ih =>
    simp only [shiftAverage, ih]
    ring

private theorem shiftAverage_const (S : List ℝ) (a t : ℝ) :
    shiftAverage S (fun _ => a) t = a :=
  le_antisymm (shiftAverage_le S (fun _ => le_rfl) t) (shiftAverage_ge S (fun _ => le_rfl) t)

private theorem exp_sub_mul_I (a b : ℝ) :
    Complex.exp ((↑a : ℂ) * Complex.I) * star (Complex.exp ((↑b : ℂ) * Complex.I)) =
      Complex.exp ((↑(a - b) : ℂ) * Complex.I) := by
  change _ * (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
    Complex.ofReal_sub]
  ring_nf

private theorem hasSum_characteristic_sq (a : ℝ → ℝ) (ha : ∀ x, 0 ≤ a x)
    (has : HasSum a 1) (t : ℝ) :
    HasSum (fun p : ℝ × ℝ => a p.1 * a p.2 * Real.cos (t * (p.1 - p.2)))
      (‖discreteCharacteristic a t‖ ^ 2) := by
  let f (x : ℝ) : ℂ := (a x : ℂ) * Complex.exp ((↑(t * x) : ℂ) * Complex.I)
  let g (x : ℝ) : ℂ := star (f x)
  have hnorm (x : ℝ) : ‖f x‖ = a x := by
    simp only [f, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ha x)]
  have hf : Summable (‖f ·‖) := by simpa only [hnorm] using has.summable
  have hg : Summable (‖g ·‖) := by simpa only [g, norm_star] using hf
  have H : HasSum (fun p : ℝ × ℝ => f p.1 * g p.2) ((∑' x, f x) * (∑' x, g x)) :=
    hf.of_norm.hasSum.mul hg.of_norm.hasSum (summable_mul_of_summable_norm hf hg)
  have heq (p : ℝ × ℝ) : (f p.1 * g p.2).re =
      a p.1 * a p.2 * Real.cos (t * (p.1 - p.2)) := by
    simp only [f, g, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm]
    have he : Complex.exp ((↑(t * p.1) : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((↑(t * p.2) : ℂ) * Complex.I)) =
          Complex.exp ((↑(t * (p.1 - p.2)) : ℂ) * Complex.I) := by
      simpa only [mul_sub] using exp_sub_mul_I (t * p.1) (t * p.2)
    rw [he, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hs : (∑' x, g x) = (starRingEnd ℂ) (∑' x, f x) := (Complex.conj_tsum f).symm
  have hv : (((∑' x, f x) * ∑' x, g x)).re = ‖discreteCharacteristic a t‖ ^ 2 := by
    rw [hs, Complex.mul_conj']
    norm_cast
  simpa only [heq, hv] using Complex.hasSum_re H

/-- Uniform characteristic-function moduli bound the collision probability from below. -/
theorem collision_mass_ge (a : ℝ → ℝ) (ha : ∀ x, 0 ≤ a x) (has : HasSum a 1) {l : ℝ}
    (hl : ∀ t, l ≤ ‖discreteCharacteristic a t‖ ^ 2) :
    l ≤ ∑' x, (a x) ^ 2 := by
  classical
  let shifts (S : Finset (ℝ × ℝ)) := S.toList.map (fun p => Real.pi / (p.1 - p.2))
  let w (p : ℝ × ℝ) := a p.1 * a p.2
  let f (p : ℝ × ℝ) (t : ℝ) := w p * Real.cos (t * (p.1 - p.2))
  let g (p : ℝ × ℝ) := if p.1 = p.2 then w p else 0
  have hs (S : Finset (ℝ × ℝ)) :
      l ≤ ∑' p, shiftAverage (shifts S) (f p) 0 := by
    rw [(shiftAverage_hasSum (shifts S) f _ (hasSum_characteristic_sq a ha has) 0).tsum_eq]
    exact shiftAverage_ge (shifts S) hl 0
  have hw (p : ℝ × ℝ) : 0 ≤ w p := mul_nonneg (ha _) (ha _)
  have hwS : Summable w := (pair_mass_hasSum ha ha has has).summable
  have hdom (S : Finset (ℝ × ℝ)) (p : ℝ × ℝ) : ‖shiftAverage (shifts S) (f p) 0‖ ≤ w p := by
    rw [Real.norm_eq_abs, abs_le, shiftAverage_const_mul]
    constructor
    · simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left
        (shiftAverage_ge (shifts S) (fun t => Real.neg_one_le_cos (t * (p.1 - p.2))) 0) (hw p)
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (shiftAverage_le (shifts S) (fun t => Real.cos_le_one (t * (p.1 - p.2))) 0) (hw p)
  have hterm (p : ℝ × ℝ) (S : Finset (ℝ × ℝ)) (hp : p ∈ S) :
      shiftAverage (shifts S) (f p) 0 = g p := by
    by_cases he : p.1 = p.2
    · simpa only [f, g, he, sub_self, mul_zero, Real.cos_zero, mul_one] using
        shiftAverage_const (shifts S) (w p) 0
    · have hd : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr he
      have hm : Real.pi / (p.1 - p.2) ∈ shifts S :=
        List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
      have hc (t : ℝ) : f p (t + Real.pi / (p.1 - p.2)) = -f p t := by
        simp only [f, add_mul, div_mul_cancel₀ _ hd, Real.cos_add_pi, mul_neg]
      simp only [shiftAverage_eq_zero hc hm, g, he, if_false]
  have hconv (p : ℝ × ℝ) :
      Tendsto (fun S : Finset (ℝ × ℝ) => shiftAverage (shifts S) (f p) 0)
        atTop (𝓝 (g p)) := by
    have hE : ∀ᶠ S : Finset (ℝ × ℝ) in atTop, shiftAverage (shifts S) (f p) 0 = g p :=
      eventually_atTop.mpr ⟨{p}, fun S hS => hterm p S (hS (Finset.mem_singleton_self p))⟩
    exact (tendsto_congr' hE).mpr tendsto_const_nhds
  have ht : Tendsto (fun S : Finset (ℝ × ℝ) => ∑' p, shiftAverage (shifts S) (f p) 0)
      atTop (𝓝 (∑' p, g p)) :=
    tendsto_tsum_of_dominated_convergence hwS hconv (Eventually.of_forall hdom)
  have hlo : l ≤ ∑' p, g p := ge_of_tendsto (x := (atTop : Filter (Finset (ℝ × ℝ)))) ht (Eventually.of_forall hs)
  have hgs : Summable g := hwS.of_norm_bounded w fun p => by
    by_cases he : p.1 = p.2 <;> simp [g, he, abs_of_nonneg (hw p), hw p]
  rw [hgs.tsum_prod] at hlo
  have hdiag (x : ℝ) : (∑' y, g (x, y)) = a x ^ 2 := by
    rw [tsum_eq_single x]
    · simp [g, w, pow_two]
    · intro y hy
      simp [g, Ne.symm hy]
  simpa only [hdiag] using hlo

/-- If the squared modulus is uniformly at least a threshold, some atom reaches it. -/
theorem exists_atom_ge_of_characteristic_sq (a : ℝ → ℝ) (ha : ∀ x, 0 ≤ a x)
    (has : HasSum a 1) {l : ℝ} (hl : ∀ t, l ≤ ‖discreteCharacteristic a t‖ ^ 2) :
    ∃ x, l ≤ a x := by
  by_contra! hlt
  have hpos : ∃ x, 0 < a x := by
    by_contra! h
    have hf : a = 0 := funext fun x => le_antisymm (h x) (ha x)
    have hz : (∑' y, a y) = 0 := by simp [hf]
    linarith [has.tsum_eq]
  obtain ⟨x, hx⟩ := hpos
  have hS : Summable fun y => l * a y := has.summable.mul_left _
  have hle (y : ℝ) : a y ^ 2 ≤ l * a y := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hlt y).le (ha y)
  have hsq : Summable fun y => a y ^ 2 :=
    Summable.of_nonneg_of_le (fun y => sq_nonneg (a y)) hle hS
  have hstrict : a x ^ 2 < l * a x := by
    simpa only [pow_two] using mul_lt_mul_of_pos_right (hlt x) hx
  have ht := hsq.tsum_lt_tsum hle hstrict hS
  rw [has.summable.tsum_mul_left, has.tsum_eq, mul_one] at ht
  exact (not_lt_of_ge (collision_mass_ge a ha has hl)) ht

/-- The characteristic function of a discrete probability law is continuous. -/
theorem continuous_discreteCharacteristic (a : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (has : HasSum a 1) : Continuous (discreteCharacteristic a) := by
  apply continuous_tsum _ has.summable
  · intro x t
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ha x), le_refl]
  · intro x
    apply continuous_const.mul
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)).mul continuous_const)

private theorem discreteCharacteristic_zero (a : ℝ → ℝ) (has : HasSum a 1) :
    discreteCharacteristic a 0 = 1 := by
  simp only [discreteCharacteristic, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_tsum, has.tsum_eq, Complex.ofReal_one]

private theorem norm_discreteCharacteristic_le_one (a : ℝ → ℝ) (ha : ∀ x, 0 ≤ a x)
    (has : HasSum a 1) (t : ℝ) : ‖discreteCharacteristic a t‖ ≤ 1 := by
  apply tsum_of_norm_bounded has
  intro x
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (ha x), le_refl]

/-- The three approximate identities for characteristic moduli imply that every law
has an atom of mass at least one minus four times the uniform error. -/
theorem large_atoms_of_characteristic_products (a b c : ℝ → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (has : HasSum a 1) (hbs : HasSum b 1) (hcs : HasSum c 1) {e : ℝ}
    (he₀ : 0 ≤ e) (he : e < 1 / 4)
    (hx : ∀ t, |‖discreteCharacteristic a t‖ -
      ‖discreteCharacteristic b t‖ * ‖discreteCharacteristic c t‖| ≤ e)
    (hy : ∀ t, |‖discreteCharacteristic b t‖ -
      ‖discreteCharacteristic a t‖ * ‖discreteCharacteristic c t‖| ≤ e)
    (hz : ∀ t, |‖discreteCharacteristic c t‖ -
      ‖discreteCharacteristic a t‖ * ‖discreteCharacteristic b t‖| ≤ e) :
    ∃ i j k, 1 - 4 * e ≤ a i ∧ 1 - 4 * e ≤ b j ∧ 1 - 4 * e ≤ c k := by
  have h₀ (d : ℝ → ℝ) (hds : HasSum d 1) : ‖discreteCharacteristic d 0‖ = 1 := by
    rw [discreteCharacteristic_zero d hds, norm_one]
  have hbound (d : ℝ → ℝ) (hd : ∀ x, 0 ≤ d x) (hds : HasSum d 1) (t : ℝ) :
      ‖discreteCharacteristic d t‖ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨norm_nonneg _, norm_discreteCharacteristic_le_one d hd hds t⟩
  have H := characteristic_moduli_sq
    (‖discreteCharacteristic a ·‖) (‖discreteCharacteristic b ·‖) (‖discreteCharacteristic c ·‖)
    0 he₀ he (continuous_discreteCharacteristic a ha has).norm
      (continuous_discreteCharacteristic b hb hbs).norm (continuous_discreteCharacteristic c hc hcs).norm
    (h₀ a has) (h₀ b hbs) (h₀ c hcs) (hbound a ha has) (hbound b hb hbs) (hbound c hc hcs) hx hy hz
  obtain ⟨i, hi⟩ := exists_atom_ge_of_characteristic_sq a ha has (fun t => (H t).1)
  obtain ⟨j, hj⟩ := exists_atom_ge_of_characteristic_sq b hb hbs (fun t => (H t).2.1)
  obtain ⟨k, hk⟩ := exists_atom_ge_of_characteristic_sq c hc hcs (fun t => (H t).2.2)
  exact ⟨i, j, k, hi, hj, hk⟩

private theorem rpow_one_third_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / 3 : ℝ)) ^ n = x ^ ((1 / 3 : ℝ) * n) :=
  (Real.rpow_mul_natCast hx _ n).symm

/-- Lemma 10: an explicit small-deficit range for its final scalar inequality. -/
theorem principal_deficit_bound {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ (1 / 9 : ℝ) ^ (3 : ℕ)) :
    (1 - δ) ^ (2 / 3 : ℝ) + 3 * δ ^ (4 / 3 : ℝ) ≤ 1 - δ / 3 := by
  have h₁ : 0 ≤ 1 - δ := by linarith [show (1 / 9 : ℝ) ^ (3 : ℕ) ≤ 1 by norm_num]
  let u : ℝ := (1 - δ) ^ (1 / 3 : ℝ)
  let v : ℝ := δ ^ (1 / 3 : ℝ)
  have hu₀ : 0 ≤ u := Real.rpow_nonneg h₁ _
  have hv₀ : 0 ≤ v := Real.rpow_nonneg hδ₀ _
  have hu₃ : u ^ 3 = 1 - δ := by
    change ((1 - δ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
    rw [rpow_one_third_pow (1 - δ) h₁]
    norm_num
  have hv₃ : v ^ 3 = δ := by
    change (δ ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
    rw [rpow_one_third_pow δ hδ₀]
    norm_num
  have hv₁ : v ≤ 1 / 9 := by
    apply (pow_le_pow_iff_left₀ hv₀ (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hv₃]
    exact hδ
  have hfirst : (1 - δ) ^ (2 / 3 : ℝ) = u ^ 2 := by
    change _ = ((1 - δ) ^ (1 / 3 : ℝ)) ^ (2 : ℕ)
    rw [rpow_one_third_pow (1 - δ) h₁]
    norm_num
  have hsecond : δ ^ (4 / 3 : ℝ) = v ^ 4 := by
    change _ = (δ ^ (1 / 3 : ℝ)) ^ (4 : ℕ)
    rw [rpow_one_third_pow δ hδ₀]
    norm_num
  have hmain : u ^ 2 ≤ 1 - 2 * δ / 3 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - u)) (show 0 ≤ 1 + 2 * u by positivity)]
  have htail : 3 * v ^ 4 ≤ δ / 3 := by
    rw [← hv₃]
    nlinarith [mul_nonneg (pow_nonneg hv₀ 3) (sub_nonneg.mpr hv₁)]
  rw [hfirst, hsecond]
  linarith

/-- The near-optimal incidence ratio then bounds the largest missing mass. -/
theorem principal_deficit_le {δ ε : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ ≤ (1 / 9 : ℝ) ^ (3 : ℕ))
    (h : 1 - ε ^ 2 ≤ (1 - δ) ^ (2 / 3 : ℝ) + 3 * δ ^ (4 / 3 : ℝ)) :
    δ ≤ 3 * ε ^ 2 := by
  linarith [principal_deficit_bound hδ₀ hδ]

end BLBC.Incidence

