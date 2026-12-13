import BLBC.Fourier

noncomputable section

open Finset

namespace BLBC.Incidence

def partialOverlap (S T V : Finset ℝ) (a b c : ℝ → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ V, if i + j = k then (a i * b j * c k) ^ (2 / 3 : ℝ) else 0

private def restrictWeight (S : Finset ℝ) (a : ℝ → ℝ) (i : ℝ) : ℝ :=
  if i ∈ S then a i else 0

private def mass (S : Finset ℝ) (a : ℝ → ℝ) : ℝ :=
  ∑ i ∈ S, a i

private def normalizedWeight (S : Finset ℝ) (a : ℝ → ℝ) (i : ℝ) : ℝ :=
  restrictWeight S a i / mass S a

private theorem restrict_nonneg (S : Finset ℝ) {a : ℝ → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∀ i, 0 ≤ restrictWeight S a i := fun i => by
  unfold restrictWeight
  split
  · exact ha i
  · exact le_rfl

private theorem normalized_nonneg (S : Finset ℝ) {a : ℝ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : 0 < mass S a) : ∀ i, 0 ≤ normalizedWeight S a i :=
  fun i => div_nonneg (restrict_nonneg S ha i) h.le

private theorem normalize_hasSum (S : Finset ℝ) (a : ℝ → ℝ) (h : 0 < mass S a) :
    HasSum (normalizedWeight S a) 1 := by
  have ht := hasSum_sum_of_ne_finset_zero (s := S) (f := restrictWeight S a)
    (fun x hx => by simp [restrictWeight, hx])
  have he : ∑ i ∈ S, restrictWeight S a i = mass S a :=
    sum_congr rfl fun i hi => if_pos hi
  rw [he] at ht
  simpa only [normalizedWeight, div_eq_mul_inv, mul_inv_cancel₀ h.ne'] using
    ht.mul_right (mass S a)⁻¹

private theorem restrict_eq_mass_mul (S : Finset ℝ) (a : ℝ → ℝ)
    (h : 0 < mass S a) (i : ℝ) :
    restrictWeight S a i = mass S a * normalizedWeight S a i := by
  rw [normalizedWeight, mul_comm, div_mul_cancel₀ _ h.ne']

private theorem partial_eq_restricted (S T V : Finset ℝ) (a b c : ℝ → ℝ) :
    partialOverlap S T V a b c =
      additiveOverlap (restrictWeight S a) (restrictWeight T b) (restrictWeight V c) := by
  have hz : (2 / 3 : ℝ) ≠ 0 := by norm_num
  unfold partialOverlap additiveOverlap
  rw [tsum_eq_sum (s := S ×ˢ T), sum_product]
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases hk : i + j ∈ V <;>
      simp [restrictWeight, hi, hj, hk, sum_ite_eq, Real.zero_rpow hz]
  · intro p hp
    rcases not_and_or.mp (fun h : p.1 ∈ S ∧ p.2 ∈ T => hp (mem_product.mpr h)) with hs | ht
    · simp [restrictWeight, hs, Real.zero_rpow hz]
    · simp [restrictWeight, ht, Real.zero_rpow hz]

private theorem partial_eq_normalized (S T V : Finset ℝ) (a b c : ℝ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (hA : 0 < mass S a) (hB : 0 < mass T b) (hC : 0 < mass V c) :
    partialOverlap S T V a b c =
      (mass S a * mass T b * mass V c) ^ (2 / 3 : ℝ) *
        additiveOverlap (normalizedWeight S a) (normalizedWeight T b) (normalizedWeight V c) := by
  rw [partial_eq_restricted]
  unfold additiveOverlap
  rw [← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [restrict_eq_mass_mul S a hA, restrict_eq_mass_mul T b hB, restrict_eq_mass_mul V c hC]
  have he :
      mass S a * normalizedWeight S a p.1 * (mass T b * normalizedWeight T b p.2) *
          (mass V c * normalizedWeight V c (p.1 + p.2)) =
        (mass S a * mass T b * mass V c) *
          (normalizedWeight S a p.1 * normalizedWeight T b p.2 * normalizedWeight V c (p.1 + p.2)) := by
    ring
  rw [he, Real.mul_rpow (by positivity)]
  exact mul_nonneg (mul_nonneg (normalized_nonneg S ha hA _) (normalized_nonneg T hb hB _))
    (normalized_nonneg V hc hC _)

private theorem exists_pos_term {ι : Type*} {S : Finset ι} {a : ι → ℝ}
    (h : 0 < ∑ i ∈ S, a i) : ∃ i ∈ S, 0 < a i := by
  classical
  by_contra! hnone
  exact (not_le_of_gt h) (sum_nonpos hnone)

private theorem overlap_pos_masses {S T V : Finset ℝ} {a b c : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (h : 0 < partialOverlap S T V a b c) : 0 < mass S a ∧ 0 < mass T b ∧ 0 < mass V c := by
  obtain ⟨i, hi, hi'⟩ := exists_pos_term h
  obtain ⟨j, hj, hj'⟩ := exists_pos_term hi'
  obtain ⟨k, hk, hk'⟩ := exists_pos_term hj'
  split_ifs at hk'
  · have hzero : (0 : ℝ) ^ (2 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have hprod : 0 < a i * b j * c k :=
      (Real.rpow_lt_rpow_iff (le_refl (0 : ℝ)) (mul_nonneg (mul_nonneg (ha i) (hb j)) (hc k))
        (by norm_num : 0 < (2 / 3 : ℝ))).mp (by simpa only [hzero] using hk')
    have hab : 0 < a i * b j := pos_of_mul_pos_left hprod (hc k)
    exact ⟨(pos_of_mul_pos_left hab (hb j)).trans_le (single_le_sum (fun x _ => ha x) hi),
      (pos_of_mul_pos_right hab (ha i)).trans_le (single_le_sum (fun x _ => hb x) hj),
      (pos_of_mul_pos_right hprod (mul_nonneg (ha i) (hb j))).trans_le
        (single_le_sum (fun x _ => hc x) hk)⟩
  · exact (lt_irrefl 0 hk').elim

private theorem product_le_first {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy₁ : y ≤ 1) (hz₁ : z ≤ 1) : x * y * z ≤ x :=
  (mul_le_of_le_one_right (mul_nonneg hx hy) hz₁).trans (mul_le_of_le_one_right hx hy₁)

private theorem recover_atom {S : Finset ℝ} {a : ℝ → ℝ} {i r : ℝ} (hr : 0 < r)
    (hM : r ≤ mass S a) (hi : r ≤ normalizedWeight S a i) : i ∈ S ∧ r * r ≤ a i := by
  have hm : 0 < mass S a := hr.trans_le hM
  have hiS : i ∈ S := by
    by_contra h
    have hzero : normalizedWeight S a i = 0 := by simp [normalizedWeight, restrictWeight, h]
    rw [hzero] at hi
    exact (not_le_of_gt hr) hi
  refine ⟨hiS, (mul_le_mul hM hi hr.le hm.le).trans_eq ?_⟩
  rw [← restrict_eq_mass_mul S a hm, restrictWeight, if_pos hiS]

/-- A finite additive overlap near one forces a compatible triple of heavy atoms,
even when the three finite laws initially have mass at most one. -/
theorem partial_stability :
    ∃ η : ℝ, 0 < η ∧ ∀ (S T V : Finset ℝ) (a b c : ℝ → ℝ),
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) →
      (∑ i ∈ S, a i) ≤ 1 → (∑ i ∈ T, b i) ≤ 1 → (∑ i ∈ V, c i) ≤ 1 →
      1 - η ≤ partialOverlap S T V a b c →
      ∃ i ∈ S, ∃ j ∈ T, ∃ k ∈ V, i + j = k ∧
        1 - 1 / 729 ≤ a i ∧ 1 - 1 / 729 ≤ b j ∧ 1 - 1 / 729 ≤ c k := by
  let e : ℝ := 1 / 5832
  let r := 1 - 4 * e
  let x := 1 - e ^ 2 / 8
  have hr : 0 < r := by norm_num [r, e]
  have hr₁ : r < 1 := by norm_num [r, e]
  have hx : 0 < x := by norm_num [x, e]
  have hx₁ : x < 1 := by norm_num [x, e]
  let τ := max (r ^ (2 / 3 : ℝ)) (x ^ (2 / 3 : ℝ))
  have hτ : 0 < τ := (Real.rpow_pos_of_pos hr _).trans_le (le_max_left _ _)
  have hτ₁ : τ < 1 := by
    rw [show (1 : ℝ) = 1 ^ (2 / 3 : ℝ) by simp]
    exact max_lt ((Real.rpow_lt_rpow_iff hr.le zero_le_one (by norm_num)).mpr hr₁)
      ((Real.rpow_lt_rpow_iff hx.le zero_le_one (by norm_num)).mpr hx₁)
  let η := 1 - τ
  refine ⟨η, sub_pos.mpr hτ₁, ?_⟩
  intro S T V a b c ha hb hc hA₁ hB₁ hC₁ hl
  have hlarge : τ ≤ partialOverlap S T V a b c := by dsimp only [η] at hl; linarith only [hl]
  obtain ⟨hA, hB, hC⟩ := overlap_pos_masses ha hb hc (hτ.trans_le hlarge)
  let a' := normalizedWeight S a
  let b' := normalizedWeight T b
  let c' := normalizedWeight V c
  have ha' := normalized_nonneg S ha hA
  have hb' := normalized_nonneg T hb hB
  have hc' := normalized_nonneg V hc hC
  have has := normalize_hasSum S a hA
  have hbs := normalize_hasSum T b hB
  have hcs := normalize_hasSum V c hC
  let H := additiveOverlap a' b' c'
  let M := mass S a * mass T b * mass V c
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hA.le hB.le) hC.le
  have hMA : M ≤ mass S a := product_le_first hA.le hB.le hB₁ hC₁
  have hMB : M ≤ mass T b := by
    simpa only [M, mul_comm (mass T b) (mass S a)] using product_le_first hB.le hA.le hA₁ hC₁
  have hMC : M ≤ mass V c := calc
    _ = mass V c * mass S a * mass T b := by unfold M; ring
    _ ≤ _ := product_le_first hC.le hA.le hA₁ hB₁
  have hM₁ : M ≤ 1 := hMA.trans hA₁
  have hH₀ : 0 ≤ H := tsum_nonneg fun p => Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (ha' p.1) (hb' p.2)) (hc' (p.1 + p.2))) _
  have hH₁ : H ≤ 1 := additive_overlap_le_one a' b' c' ha' hb' hc' has hbs hcs
  have hscale : partialOverlap S T V a b c = M ^ (2 / 3 : ℝ) * H :=
    partial_eq_normalized S T V a b c ha hb hc hA hB hC
  have hscale₀ := Real.rpow_nonneg hM (2 / 3 : ℝ)
  have hscale₁ : M ^ (2 / 3 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hM hM₁ (by norm_num : 0 ≤ (2 / 3 : ℝ))
  have hprod : τ ≤ M ^ (2 / 3 : ℝ) * H := hscale ▸ hlarge
  have hτH : τ ≤ H := hprod.trans (mul_le_of_le_one_left hH₀ hscale₁)
  have hτM : τ ≤ M ^ (2 / 3 : ℝ) := hprod.trans (mul_le_of_le_one_right hscale₀ hH₁)
  have hrM : r ≤ M := (Real.rpow_le_rpow_iff hr.le hM (by norm_num : 0 < (2 / 3 : ℝ))).mp
    ((le_max_left _ _).trans hτM)
  have hxH : x ≤ H ^ (3 / 2 : ℝ) := calc
    _ = (x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_mul hx.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) ((le_max_right _ _).trans hτH) (by norm_num)
  have herr : 2 * Real.sqrt (2 - 2 * H ^ (3 / 2 : ℝ)) ≤ e := calc
    _ ≤ 2 * Real.sqrt (2 - 2 * x) := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith only [hxH])) (by norm_num)
    _ = e := by
      rw [show 2 - 2 * x = (e / 2) ^ 2 by dsimp only [x]; ring,
        Real.sqrt_sq (by norm_num [e])]
      ring
  obtain ⟨i, j, k, hijk, hi, hj, hk⟩ :=
    additive_overlap_stability a' b' c' ha' hb' hc' has hbs hcs herr (by norm_num [e])
  obtain ⟨hiS, hiA⟩ := recover_atom hr (hrM.trans hMA) hi
  obtain ⟨hjT, hjB⟩ := recover_atom hr (hrM.trans hMB) hj
  obtain ⟨hkV, hkC⟩ := recover_atom hr (hrM.trans hMC) hk
  have hz : 1 - 1 / 729 ≤ r * r := by norm_num [r, e]
  exact ⟨i, hiS, j, hjT, k, hkV, hijk, hz.trans hiA, hz.trans hjB, hz.trans hkC⟩

private theorem partial_le_mass (S T V : Finset ℝ) (a b c : ℝ → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    partialOverlap S T V a b c ≤ (mass S a * mass T b * mass V c) ^ (2 / 3 : ℝ) := by
  by_cases h : 0 < partialOverlap S T V a b c
  · obtain ⟨hA, hB, hC⟩ := overlap_pos_masses ha hb hc h
    rw [partial_eq_normalized S T V a b c ha hb hc hA hB hC]
    exact mul_le_of_le_one_right (by positivity)
      (additive_overlap_le_one _ _ _ (normalized_nonneg S ha hA) (normalized_nonneg T hb hB)
        (normalized_nonneg V hc hC) (normalize_hasSum S a hA) (normalize_hasSum T b hB)
        (normalize_hasSum V c hC))
  · refine (le_of_not_gt h).trans (Real.rpow_nonneg ?_ _)
    exact mul_nonneg (mul_nonneg (sum_nonneg fun i _ => ha i) (sum_nonneg fun i _ => hb i))
      (sum_nonneg fun i _ => hc i)

private theorem partial_le_mass_bounds {S T V : Finset ℝ} {a b c : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    {A B C : ℝ} (hA : mass S a ≤ A) (hB : mass T b ≤ B) (hC : mass V c ≤ C) :
    partialOverlap S T V a b c ≤ (A * B * C) ^ (2 / 3 : ℝ) := by
  have h₁ : 0 ≤ mass S a := sum_nonneg fun i _ => ha i
  have h₂ : 0 ≤ mass T b := sum_nonneg fun i _ => hb i
  have h₃ : 0 ≤ mass V c := sum_nonneg fun i _ => hc i
  exact (partial_le_mass S T V a b c ha hb hc).trans
    (Real.rpow_le_rpow (mul_nonneg (mul_nonneg h₁ h₂) h₃)
      (mul_le_mul (mul_le_mul hA hB h₂ (h₁.trans hA)) hC h₃
        (mul_nonneg (h₁.trans hA) (h₂.trans hB))) (by norm_num))

private def eraseWeight (a : ℝ → ℝ) (i x : ℝ) : ℝ := if x = i then 0 else a x

private theorem erase_nonneg {a : ℝ → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ℝ) :
    ∀ x, 0 ≤ eraseWeight a i x := fun x => by
  by_cases h : x = i <;> simp [eraseWeight, h, ha]

private theorem erase_mass_le {S : Finset ℝ} {a : ℝ → ℝ} {i : ℝ}
    (hi : i ∈ S) (hS : mass S a ≤ 1) : mass S (eraseWeight a i) ≤ 1 - a i := by
  have hf : S.filter (fun j => j ≠ i) = S.erase i := by
    ext j
    simp only [mem_filter, mem_erase, and_comm]
  have he : mass S (eraseWeight a i) = ∑ j ∈ S.erase i, a j := by
    rw [← hf, sum_filter]
    unfold mass
    apply sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [eraseWeight, h]
  have hsplit := sum_erase_add S a hi
  change _ = mass S a at hsplit
  linarith only [he, hsplit, hS]

private def overlapTerm (a b c : ℝ → ℝ) (i j k : ℝ) : ℝ :=
  if i + j = k then (a i * b j * c k) ^ (2 / 3 : ℝ) else 0

private theorem overlapTerm_nonneg {a b c : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (i j k : ℝ) :
    0 ≤ overlapTerm a b c i j k := by
  unfold overlapTerm
  split
  · exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (ha i) (hb j)) (hc k)) _
  · exact le_rfl

private theorem overlap_principal_le {S T V : Finset ℝ} {a b c : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    {i j k : ℝ} (hi : i ∈ S) (hj : j ∈ T) (hk : k ∈ V) (hijk : i + j = k) :
    partialOverlap S T V a b c ≤
      (a i * b j * c k) ^ (2 / 3 : ℝ) +
        partialOverlap S T V (eraseWeight a i) (eraseWeight b j) c +
        partialOverlap S T V (eraseWeight a i) b (eraseWeight c k) +
        partialOverlap S T V a (eraseWeight b j) (eraseWeight c k) := by
  let W (x y z : ℝ) : ℝ :=
    if x = i then if y = j then if z = k then (a i * b j * c k) ^ (2 / 3 : ℝ) else 0 else 0 else 0
  have hWsum : (∑ x ∈ S, ∑ y ∈ T, ∑ z ∈ V, W x y z) = (a i * b j * c k) ^ (2 / 3 : ℝ) := by
    simp [W, sum_ite_irrel, sum_ite_eq', hi, hj, hk]
  have hW₀ (x y z : ℝ) : 0 ≤ W x y z := by
    unfold W
    split_ifs
    · exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (ha i) (hb j)) (hc k)) _
    all_goals exact le_rfl
  have hz : (2 / 3 : ℝ) ≠ 0 := by norm_num
  have hterm (x y z : ℝ) :
      overlapTerm a b c x y z ≤ W x y z +
        overlapTerm (eraseWeight a i) (eraseWeight b j) c x y z +
        overlapTerm (eraseWeight a i) b (eraseWeight c k) x y z +
        overlapTerm a (eraseWeight b j) (eraseWeight c k) x y z := by
    by_cases he : x + y = z
    · by_cases hx : x = i
      · by_cases hy : y = j
        · have hz' : z = k := by rw [hx, hy, hijk] at he; exact he.symm
          subst x
          subst y
          subst z
          simp [W, overlapTerm, eraseWeight, hijk, Real.zero_rpow hz]
        · have hz' : z ≠ k := by
            intro hz'
            apply hy
            linarith only [he, hijk, hx, hz']
          simp [W, overlapTerm, eraseWeight, he, hx, hy, hz', Real.zero_rpow hz]
      · by_cases hy : y = j
        · have hz' : z ≠ k := by
            intro hz'
            apply hx
            linarith only [he, hijk, hy, hz']
          simp [W, overlapTerm, eraseWeight, he, hx, hy, hz', Real.zero_rpow hz]
        · have hsame :
              overlapTerm (eraseWeight a i) (eraseWeight b j) c x y z = overlapTerm a b c x y z := by
            simp [overlapTerm, eraseWeight, hx, hy]
          rw [hsame]
          linarith only [hW₀ x y z,
            overlapTerm_nonneg (erase_nonneg ha i) hb (erase_nonneg hc k) x y z,
            overlapTerm_nonneg ha (erase_nonneg hb j) (erase_nonneg hc k) x y z]
    · simpa only [overlapTerm, he, if_false, add_zero] using hW₀ x y z
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ T, ∑ z ∈ V,
          (W x y z + overlapTerm (eraseWeight a i) (eraseWeight b j) c x y z +
            overlapTerm (eraseWeight a i) b (eraseWeight c k) x y z +
            overlapTerm a (eraseWeight b j) (eraseWeight c k) x y z) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => hterm x y z
    _ = _ := by simp only [sum_add_distrib, hWsum, partialOverlap, overlapTerm]

/-- The deficits of the three compatible principal atoms are at most three
times the deficit of the finite additive overlap. -/
theorem partial_sharp :
    ∃ η : ℝ, 0 < η ∧ ∀ (S T V : Finset ℝ) (a b c : ℝ → ℝ),
      (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ c i) →
      (∑ i ∈ S, a i) ≤ 1 → (∑ i ∈ T, b i) ≤ 1 → (∑ i ∈ V, c i) ≤ 1 →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ η → 1 - ρ ≤ partialOverlap S T V a b c →
      ∃ i ∈ S, ∃ j ∈ T, ∃ k ∈ V, i + j = k ∧
        1 - 3 * ρ ≤ a i ∧ 1 - 3 * ρ ≤ b j ∧ 1 - 3 * ρ ≤ c k := by
  obtain ⟨η, hη, hstable⟩ := partial_stability
  refine ⟨η, hη, ?_⟩
  intro S T V a b c ha hb hc hS hT hV ρ _ hρη hρ
  obtain ⟨i, hi, j, hj, k, hk, hijk, hai, hbj, hck⟩ :=
    hstable S T V a b c ha hb hc hS hT hV ((sub_le_sub_left hρη 1).trans hρ)
  have hAi : a i ≤ 1 := (single_le_sum (fun x _ => ha x) hi).trans hS
  have hBj : b j ≤ 1 := (single_le_sum (fun x _ => hb x) hj).trans hT
  have hCk : c k ≤ 1 := (single_le_sum (fun x _ => hc x) hk).trans hV
  let δ := max (1 - a i) (max (1 - b j) (1 - c k))
  have haδ : 1 - a i ≤ δ := le_max_left _ _
  have hbδ : 1 - b j ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have hcδ : 1 - c k ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
  have hδ₀ : 0 ≤ δ := (sub_nonneg.mpr hAi).trans haδ
  have hδ : δ ≤ (1 / 9 : ℝ) ^ (3 : ℕ) := by
    apply max_le
    · norm_num
      linarith only [hai]
    · apply max_le <;> norm_num
      · linarith only [hbj]
      · linarith only [hck]
  have hprincipal : a i * b j * c k ≤ 1 - δ := by
    have hAprod := product_le_first (ha i) (hb j) hBj hCk
    have hBprod : a i * b j * c k ≤ b j := by
      simpa only [mul_comm (b j) (a i)] using product_le_first (hb j) (ha i) hAi hCk
    have hCprod : a i * b j * c k ≤ c k := calc
      _ = c k * a i * b j := by ring
      _ ≤ _ := product_le_first (hc k) (ha i) hAi hBj
    have hbound : δ ≤ 1 - a i * b j * c k :=
      max_le (sub_le_sub_left hAprod 1) (max_le (sub_le_sub_left hBprod 1) (sub_le_sub_left hCprod 1))
    linarith only [hbound]
  have hmain : (a i * b j * c k) ^ (2 / 3 : ℝ) ≤ (1 - δ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg (mul_nonneg (ha i) (hb j)) (hc k)) hprincipal (by norm_num)
  have hAδ := (erase_mass_le hi hS).trans haδ
  have hBδ := (erase_mass_le hj hT).trans hbδ
  have hCδ := (erase_mass_le hk hV).trans hcδ
  have hpow : (δ * δ) ^ (2 / 3 : ℝ) = δ ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow hδ₀ hδ₀, ← Real.rpow_add_of_nonneg hδ₀ (by norm_num) (by norm_num)]
    norm_num
  have hAB : partialOverlap S T V (eraseWeight a i) (eraseWeight b j) c ≤ δ ^ (4 / 3 : ℝ) := by
    simpa only [mul_one, hpow] using
      partial_le_mass_bounds (erase_nonneg ha i) (erase_nonneg hb j) hc hAδ hBδ hV
  have hAC : partialOverlap S T V (eraseWeight a i) b (eraseWeight c k) ≤ δ ^ (4 / 3 : ℝ) := by
    simpa only [mul_one, hpow] using
      partial_le_mass_bounds (erase_nonneg ha i) hb (erase_nonneg hc k) hAδ hT hCδ
  have hBC : partialOverlap S T V a (eraseWeight b j) (eraseWeight c k) ≤ δ ^ (4 / 3 : ℝ) := by
    simpa only [one_mul, hpow] using
      partial_le_mass_bounds ha (erase_nonneg hb j) (erase_nonneg hc k) hS hBδ hCδ
  have hsplit := overlap_principal_le ha hb hc hi hj hk hijk
  have hdeficit : δ ≤ 3 * ρ := by
    linarith only [hρ, hsplit, hmain, hAB, hAC, hBC, principal_deficit_bound hδ₀ hδ]
  exact ⟨i, hi, j, hj, k, hk, hijk, by linarith only [haδ, hdeficit],
    by linarith only [hbδ, hdeficit], by linarith only [hcδ, hdeficit]⟩

end BLBC.Incidence
