import BLBC.Sampling
import BLBC.Geometry

noncomputable section

open Finset
open scoped Classical

namespace BLBC.Sampling

private theorem prob_cover {Ω ι : Type*} (S : Finset Ω) (I : Finset ι)
    (p : Ω → Prop) [DecidablePred p] (q : ι → Ω → Prop) [∀ i, DecidablePred (q i)]
    (h : ∀ x ∈ S, p x → ∃ i ∈ I, q i x) :
    prob S p ≤ ∑ i ∈ I, prob S (q i) := by
  classical
  have hsub : S.filter p ⊆ I.biUnion (fun i => S.filter (q i)) := by
    intro x hx
    obtain ⟨hS, hp⟩ := mem_filter.mp hx
    obtain ⟨i, hi, hq⟩ := h x hS hp
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hS, hq⟩⟩
  have hc : (S.filter p).card ≤ ∑ i ∈ I, (S.filter (q i)).card :=
    (card_le_card hsub).trans card_biUnion_le
  simp only [prob_eq_card, div_eq_mul_inv, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem relation_two_draws {G : Type*} [Fintype G] [DecidableEq G]
    {P : Cloud} (hp : P.Nonempty) {K : ℕ} (hK : 0 < K)
    (R : Point → Point → Prop) [DecidableRel R]
    (hR : ∀ z ∈ P, K * (P.filter fun w => R z w).card ≤ P.card)
    {u v : G} (huv : u ≠ v) :
    prob (Fintype.piFinset (fun _ : G => P)) (fun x => R (x u) (x v)) ≤ (K : ℝ)⁻¹ := by
  classical
  let T := (P ×ˢ P).filter (fun zw => R zw.1 zw.2)
  let groups : Finset G := {u, v}
  let point (zw : Point × Point) (g : G) := if g = u then zw.1 else zw.2
  have hpair (zw : Point × Point) (h : zw ∈ T) : zw.1 ∈ P ∧ zw.2 ∈ P :=
    mem_product.mp (mem_filter.mp h).1
  have hpoint (zw : Point × Point) (hz : zw ∈ T) (g : G) (_ : g ∈ groups) :
      point zw g ∈ P := by
    by_cases hg : g = u
    · simpa [point, hg] using (hpair zw hz).1
    · simpa [point, hg] using (hpair zw hz).2
  have hsub : T ⊆ P.biUnion (fun z => ({z} : Cloud) ×ˢ P.filter (fun w => R z w)) := by
    intro zw hw
    obtain ⟨hz, hwP⟩ := hpair zw hw
    exact mem_biUnion.mpr ⟨zw.1, hz, mem_product.mpr
      ⟨mem_singleton.mpr rfl, mem_filter.mpr ⟨hwP, (mem_filter.mp hw).2⟩⟩⟩
  have hcard : T.card ≤ ∑ z ∈ P, (P.filter fun w => R z w).card := by
    exact (card_le_card hsub).trans (by simpa only [card_product, card_singleton, one_mul]
      using (card_biUnion_le (s := P) (t := fun z => ({z} : Cloud) ×ˢ P.filter (fun w => R z w))))
  have hcard' : K * T.card ≤ P.card ^ 2 := calc
    _ ≤ K * ∑ z ∈ P, (P.filter fun w => R z w).card := Nat.mul_le_mul_left _ hcard
    _ = ∑ z ∈ P, K * (P.filter fun w => R z w).card := mul_sum ..
    _ ≤ ∑ _z ∈ P, P.card := sum_le_sum hR
    _ = _ := by simp [pow_two, nsmul_eq_mul]
  have hcover : prob (Fintype.piFinset (fun _ : G => P)) (fun x => R (x u) (x v)) ≤
      ∑ zw ∈ T, prob (Fintype.piFinset (fun _ : G => P)) (observes groups (point zw)) := by
    apply prob_cover
    intro x hx he
    have hp' := Fintype.mem_piFinset.mp hx
    refine ⟨(x u, x v), mem_filter.mpr ⟨mem_product.mpr ⟨hp' u, hp' v⟩, he⟩, ?_⟩
    intro g hg
    rcases mem_insert.mp hg with rfl | hg
    · simp [point]
    · obtain rfl := mem_singleton.mp hg
      simp [point, huv.symm]
  have hPr : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hp.card_pos
  have hKr : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  calc
    _ ≤ _ := hcover
    _ = ∑ _zw ∈ T, ((P.card : ℝ)⁻¹)^2 := by
      apply sum_congr rfl
      intro zw hz
      rw [prob_matches _ (fun _ => hp) groups (point zw) (hpoint zw hz)]
      simp [groups, prod_insert, huv, pow_two]
    _ = (T.card : ℝ) / (P.card : ℝ)^2 := by
      simp [nsmul_eq_mul, inv_pow, div_eq_mul_inv]
    _ ≤ (K : ℝ)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hKr).mpr
      rw [mul_comm, ← mul_div_assoc]
      exact (div_le_one (pow_pos hPr 2)).mpr (by exact_mod_cast hcard')

/-- Two distinct draws on the right collide with probability at most one eighth. -/
theorem collision_small {s : ℕ} (hs : 1 ≤ s) {P : Cloud} (hp : P.Nonempty)
    (R : Point → Point → Prop) [DecidableRel R]
    (hR : ∀ z ∈ P, 8 * s^2 * (P.filter fun w => R z w).card ≤ P.card) :
    prob (Fintype.piFinset (fun _ : Bool × Fin s => P))
      (fun x => ∃ i j : Fin s, i ≠ j ∧ R (x (true, i)) (x (true, j))) ≤ 1/8 := by
  classical
  let S := Fintype.piFinset (fun _ : Bool × Fin s => P)
  let I := (univ : Finset (Fin s × Fin s)).filter fun ij => ij.1 ≠ ij.2
  let q (ij : Fin s × Fin s) (x : Bool × Fin s → Point) := R (x (true, ij.1)) (x (true, ij.2))
  have hI : I.card ≤ s^2 := by
    simpa [pow_two, Fintype.card_prod] using (card_le_card (filter_subset _ _) :
      I.card ≤ (univ : Finset (Fin s × Fin s)).card)
  have hKr : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcover : prob S (fun x => ∃ i j : Fin s, i ≠ j ∧ R (x (true, i)) (x (true, j))) ≤
      ∑ ij ∈ I, prob S (q ij) := by
    apply prob_cover
    rintro x _ ⟨i, j, hij, hR⟩
    exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, hR⟩
  calc
    _ ≤ _ := hcover
    _ ≤ ∑ _ij ∈ I, ((8 * s^2 : ℕ) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro ij hij
      have hne : (true, ij.1) ≠ (true, ij.2) :=
        fun he => (mem_filter.mp hij).2 (congrArg Prod.snd he)
      apply relation_two_draws hp _ R hR hne
      exact Nat.mul_pos (by decide) (pow_pos (by omega) _)
    _ ≤ (s : ℝ)^2 * (8 * (s : ℝ)^2)⁻¹ := by
      rw [sum_const, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ = _ := by
      field_simp [hKr.ne']
      ring

/-- A low-probability bad event can be avoided while hitting more than half
of the classes whose separate miss probabilities are small. -/
theorem many_without {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty)
    {s : ℕ} (hs : 1 ≤ s) (bad : Ω → Prop) [DecidablePred bad] (hb : prob S bad ≤ 1/8)
    (hit : ℕ → Ω → Prop) [∀ i, DecidablePred (hit i)]
    (hm : ∀ i ∈ Finset.range (4*s), prob S (fun x => ¬ hit i x) ≤ 1/8) :
    ∃ x ∈ S, ¬bad x ∧ 2*s < ((Finset.range (4*s)).filter fun i => hit i x).card := by
  classical
  let J := range (4 * s)
  let miss (i : ℕ) (x : Ω) := ¬ hit i x
  let penalty (x : Ω) : ℝ := if bad x then 1 else 0
  let score (x : Ω) : ℝ := 2 * (s : ℝ) * penalty x + hits J miss x
  have hmean : avg S score = 2 * (s : ℝ) * prob S bad + ∑ i ∈ J, prob S (miss i) := by
    rw [← avg_hits]
    simp only [score, avg, prob, penalty, sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
  have hsum : (∑ i ∈ J, prob S (miss i)) ≤ (4 * (s : ℝ)) / 8 := calc
    _ ≤ ∑ _i ∈ J, (1/8 : ℝ) := sum_le_sum hm
    _ = _ := by simp [J, nsmul_eq_mul]; ring
  have hsr : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean' : avg S score < 2 * (s : ℝ) := by
    rw [hmean]
    have hbad := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * (s : ℝ) by positivity)
    linarith only [hbad, hsum, hsr]
  have hex : ∃ x ∈ S, score x ≤ avg S score := by
    apply exists_le_of_sum_le hS
    rw [sum_const, nsmul_eq_mul, avg, mul_comm,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hS.card_ne_zero)]
  obtain ⟨x, hx, hscore⟩ := hex
  have hscore' := hscore.trans_lt hmean'
  have hbad : ¬ bad x := by
    intro hb'
    rw [show score x = 2 * (s : ℝ) + hits J miss x by simp [score, penalty, hb'],
      hits_eq_card] at hscore'
    linarith only [hscore', Nat.cast_nonneg (α := ℝ) (J.filter fun i => miss i x).card]
  have hmiss : (J.filter fun i => ¬ hit i x).card < 2 * s := by
    rw [show score x = hits J miss x by simp [score, penalty, hbad], hits_eq_card] at hscore'
    exact_mod_cast hscore'
  have hparts := filter_card_add_filter_neg_card_eq_card (s := J) (fun i => hit i x)
  rw [show J.card = 4 * s by simp [J]] at hparts
  refine ⟨x, hx, hbad, ?_⟩
  change 2 * s < (J.filter fun i => hit i x).card
  omega

end BLBC.Sampling
