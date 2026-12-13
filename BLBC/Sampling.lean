import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BLBC.Sampling

noncomputable section

open scoped BigOperators

variable {Ω E C : Type*}

/-- Uniform average over a finite sample set. -/
def avg (S : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ x ∈ S, f x) / (S.card : ℝ)

/-- Probability of an event in a uniform finite sample set. -/
def prob (S : Finset Ω) (event : Ω → Prop) [DecidablePred event] : ℝ :=
  avg S fun x => if event x then 1 else 0

theorem prob_eq_card (S : Finset Ω) (event : Ω → Prop) [DecidablePred event] :
    prob S event = ((S.filter event).card : ℝ) / (S.card : ℝ) := by
  simp [prob, avg, Finset.sum_filter]

private theorem prob_congr (S : Finset Ω) {p q : Ω → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q x) : prob S p = prob S q := by
  have hf : S.filter p = S.filter q := by
    ext x
    simp only [Finset.mem_filter, h x]
  rw [prob_eq_card, prob_eq_card, hf]

private theorem avg_mono (S : Finset Ω) {f g : Ω → ℝ}
    (h : ∀ x ∈ S, f x ≤ g x) : avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem avg_const (S : Finset Ω) (hS : S.Nonempty) (a : ℝ) :
    avg S (fun _ => a) = a := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp only [avg, Finset.sum_const, nsmul_eq_mul]
  exact (div_eq_iff hn).mpr (mul_comm _ _)

private theorem avg_smul (S : Finset Ω) (a : ℝ) (f : Ω → ℝ) :
    avg S (fun x => a * f x) = a * avg S f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

private theorem avg_sub (S : Finset Ω) (f g : Ω → ℝ) :
    avg S (fun x => f x - g x) = avg S f - avg S g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private theorem avg_add (S : Finset Ω) (f g : Ω → ℝ) :
    avg S (fun x => f x + g x) = avg S f + avg S g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private theorem avg_sum (S : Finset Ω) (I : Finset E) (f : E → Ω → ℝ) :
    avg S (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, avg S (f i) := by
  simp only [avg, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

private theorem prob_nonneg (S : Finset Ω) (p : Ω → Prop) [DecidablePred p] :
    0 ≤ prob S p := by
  rw [prob_eq_card]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The variance is the uniform average of the squared deviation from the mean. -/
def variance (S : Finset Ω) (f : Ω → ℝ) : ℝ :=
  avg S fun x => (f x - avg S f)^2

theorem variance_eq_moment (S : Finset Ω) (hS : S.Nonempty) (f : Ω → ℝ) :
    variance S f = avg S (fun x => (f x)^2) - (avg S f)^2 := by
  unfold variance
  simp_rw [show ∀ x, (f x - avg S f)^2 =
    (f x)^2 - (2 * avg S f) * f x + (avg S f)^2 from fun x => by ring]
  rw [avg_add, avg_sub, avg_smul, avg_const S hS]
  ring

/-- The second-moment bound for zero observations. -/
theorem prob_eq_zero_le_variance_div_mean_sq (S : Finset Ω)
    (f : Ω → ℝ) (hmean : avg S f ≠ 0) :
    prob S (fun x => f x = 0) ≤ variance S f / (avg S f)^2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_ne_zero hmean)).mpr
  rw [mul_comm, prob, ← avg_smul]
  apply avg_mono S
  intro x _
  by_cases h : f x = 0
  · simp [h]
  · simpa [h] using sq_nonneg (f x - avg S f)

/-- Number of edge events observed at a sample point. -/
def hits (I : Finset E) (hit : E → Ω → Prop) [∀ i, DecidablePred (hit i)]
    (x : Ω) : ℝ := ∑ i ∈ I, if hit i x then 1 else 0

theorem hits_eq_card (I : Finset E) (hit : E → Ω → Prop) [∀ i, DecidablePred (hit i)] (x : Ω) :
    hits I hit x = ((I.filter fun i => hit i x).card : ℝ) := by
  simp [hits, Finset.sum_filter]

theorem avg_hits (S : Finset Ω) (I : Finset E) (hit : E → Ω → Prop)
    [∀ i, DecidablePred (hit i)] :
    avg S (hits I hit) = ∑ i ∈ I, prob S (hit i) :=
  avg_sum S I _

/-- The average product of two indicators is their joint probability. -/
private theorem avg_indicator_mul (S : Finset Ω) (a b : Ω → Prop)
    [DecidablePred a] [DecidablePred b] :
    avg S (fun x => (if a x then (1 : ℝ) else 0) * (if b x then 1 else 0)) =
      prob S (fun x => a x ∧ b x) := by
  congr 1
  funext x
  by_cases ha : a x <;> by_cases hb : b x <;> simp [ha, hb]

theorem variance_hits_eq_sum_covariances (S : Finset Ω) (hS : S.Nonempty)
    (I : Finset E) (hit : E → Ω → Prop) [∀ i, DecidablePred (hit i)] :
    variance S (hits I hit) =
      ∑ i ∈ I, ∑ j ∈ I,
        (prob S (fun x => hit i x ∧ hit j x) - prob S (hit i) * prob S (hit j)) := by
  rw [variance_eq_moment S hS, avg_hits]
  have hsq (x : Ω) : (hits I hit x)^2 =
      ∑ i ∈ I, ∑ j ∈ I, (if hit i x then (1 : ℝ) else 0) * (if hit j x then 1 else 0) := by
    rw [hits, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [hsq, avg_sum, avg_indicator_mul, Finset.sum_sub_distrib]
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]

/-- If all observed samples miss some classes, their minimum miss count is at
most the sum of the uniform probabilities of missing the individual classes. -/
theorem exists_sample_le_sum_prob (S : Finset Ω) (hS : S.Nonempty) (J : Finset C)
    (miss : C → Ω → Prop) [∀ c, DecidablePred (miss c)] :
    ∃ x ∈ S, ((J.filter (fun c => miss c x)).card : ℝ) ≤ ∑ c ∈ J, prob S (miss c) := by
  simp_rw [← hits_eq_card J miss, ← avg_hits S J miss]
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  apply Finset.exists_le_of_sum_le hS
  rw [Finset.sum_const, nsmul_eq_mul, avg, mul_comm, div_mul_cancel₀ _ hn.ne']

/-- Each diagonal covariance is bounded by the probability of its edge.
Pairs outside `incident` have nonpositive covariance, and the total joint
probability of the remaining off-diagonal pairs is bounded row by row. -/
theorem variance_hits_le (S : Finset Ω) (hS : S.Nonempty)
    [DecidableEq E] (I : Finset E) (hit : E → Ω → Prop) [∀ i, DecidablePred (hit i)]
    (incident : E → E → Prop) [∀ i, DecidablePred (incident i)] (B : ℝ)
    (hoff : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ incident i j →
      prob S (fun x => hit i x ∧ hit j x) ≤ prob S (hit i) * prob S (hit j))
    (hrow : ∀ i ∈ I,
      (∑ j ∈ I.filter (fun j => j ≠ i ∧ incident i j),
        prob S (fun x => hit i x ∧ hit j x)) ≤ B * prob S (hit i)) :
    variance S (hits I hit) ≤ (1 + B) * avg S (hits I hit) := by
  classical
  rw [variance_hits_eq_sum_covariances S hS, avg_hits, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ j ∈ I, ((if j = i then prob S (hit i) else 0) +
        if j ≠ i ∧ incident i j then prob S (fun x => hit i x ∧ hit j x) else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa using mul_nonneg (prob_nonneg S (hit i)) (prob_nonneg S (hit i))
      · by_cases hij : incident i j
        · simp [hji, hij, mul_nonneg (prob_nonneg S (hit i)) (prob_nonneg S (hit j))]
        · simpa [hji, hij, sub_nonpos] using hoff i hi j hj (Ne.symm hji) hij
    _ = prob S (hit i) + ∑ j ∈ I.filter (fun j => j ≠ i ∧ incident i j),
        prob S (fun x => hit i x ∧ hit j x) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hi, Finset.sum_filter]
    _ ≤ (1 + B) * prob S (hit i) := by
      rw [add_mul, one_mul]
      exact add_le_add_left (hrow i hi) _

/-- A linear variance bound and a positive mean give an inverse-mean bound
on the probability of observing no edges. -/
theorem prob_no_hits_le (S : Finset Ω) (I : Finset E) (hit : E → Ω → Prop)
    [∀ i, DecidablePred (hit i)] {K m : ℝ} (hK : 0 ≤ K) (hm : 0 < m)
    (hmean : m ≤ avg S (hits I hit))
    (hvar : variance S (hits I hit) ≤ K * avg S (hits I hit)) :
    prob S (fun x => hits I hit x = 0) ≤ K / m := by
  have hμ : 0 < avg S (hits I hit) := lt_of_lt_of_le hm hmean
  calc
    _ ≤ variance S (hits I hit) / (avg S (hits I hit))^2 :=
      prob_eq_zero_le_variance_div_mean_sq S _ hμ.ne'
    _ ≤ (K * avg S (hits I hit)) / (avg S (hits I hit))^2 :=
      div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = K / avg S (hits I hit) := by
      rw [pow_two, ← div_div, mul_div_cancel_right₀ _ hμ.ne']
    _ ≤ K / m := div_le_div_of_nonneg_left hK hm hmean

/-- The same finite sample hits all but at most `∑ c, K c / m c` classes. -/
theorem exists_sample_many_hits (S : Finset Ω) (hS : S.Nonempty) (J : Finset C)
    (edges : C → Finset E) (hit : E → Ω → Prop) [∀ i, DecidablePred (hit i)]
    (K m : C → ℝ) (hK : ∀ c ∈ J, 0 ≤ K c) (hm : ∀ c ∈ J, 0 < m c)
    (hmean : ∀ c ∈ J, m c ≤ avg S (hits (edges c) hit))
    (hvar : ∀ c ∈ J, variance S (hits (edges c) hit) ≤ K c * avg S (hits (edges c) hit)) :
    ∃ x ∈ S, (J.card : ℝ) - (∑ c ∈ J, K c / m c) ≤
      ((J.filter (fun c => hits (edges c) hit x ≠ 0)).card : ℝ) := by
  obtain ⟨x, hx, hmiss⟩ := exists_sample_le_sum_prob S hS J
    (fun c x => hits (edges c) hit x = 0)
  refine ⟨x, hx, ?_⟩
  have hbound := Finset.sum_le_sum fun c hc =>
    prob_no_hits_le S (edges c) hit (hK c hc) (hm c hc) (hmean c hc) (hvar c hc)
  have hparts := Finset.filter_card_add_filter_neg_card_eq_card
    (s := J) (fun c => hits (edges c) hit x = 0)
  have hpartsReal : ((J.filter (fun c => hits (edges c) hit x = 0)).card : ℝ) +
      ((J.filter (fun c => hits (edges c) hit x ≠ 0)).card : ℝ) = J.card := by
    exact_mod_cast hparts
  linarith [hmiss.trans hbound]

section Groups

variable {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*}

/-- An edge is observed if the sample agrees with its specified points on its groups. -/
def observes (groups : Finset G) (point x : ∀ g, P g) : Prop :=
  ∀ g ∈ groups, x g = point g

open scoped Classical

/-- The uniform sample space `Fintype.piFinset pool` picks one point per
group. Prescribing a point in each of several groups multiplies the reciprocal
sizes of those groups. -/
theorem prob_matches (pool : ∀ g, Finset (P g)) (hne : ∀ g, (pool g).Nonempty)
    (groups : Finset G) (point : ∀ g, P g) (hpoint : ∀ g ∈ groups, point g ∈ pool g) :
    prob (Fintype.piFinset pool) (observes groups point) =
      ∏ g ∈ groups, ((pool g).card : ℝ)⁻¹ := by
  let fixed (g : G) : Finset (P g) := if g ∈ groups then {point g} else pool g
  have hfilter : (Fintype.piFinset pool).filter (observes groups point) =
      Fintype.piFinset fixed := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hx, hmatch⟩ g
      by_cases hg : g ∈ groups
      · simpa [fixed, hg] using hmatch g hg
      · simpa [fixed, hg] using hx g
    · intro hx
      refine ⟨fun g => ?_, fun g hg => ?_⟩
      · by_cases hg : g ∈ groups
        · have heq : x g = point g := by simpa [fixed, hg] using hx g
          exact heq ▸ hpoint g hg
        · simpa [fixed, hg] using hx g
      · simpa [fixed, hg] using hx g
  rw [prob_eq_card, hfilter, Fintype.card_piFinset, Fintype.card_piFinset]
  push_cast
  rw [← Finset.prod_div_distrib, ← Fintype.prod_ite_mem groups (fun g => ((pool g).card : ℝ)⁻¹)]
  refine Finset.prod_congr rfl fun g _ => ?_
  have hcard : ((pool g).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne g).card_ne_zero
  by_cases hg : g ∈ groups <;> simp [fixed, hg, hcard]

/-- Compatible edges prescribe each common group only once. The extra factor
in their joint probability comes from the second edge's new groups. -/
theorem prob_matches_joint (pool : ∀ g, Finset (P g)) (hne : ∀ g, (pool g).Nonempty)
    (A B : Finset G) (a b : ∀ g, P g)
    (ha : ∀ g ∈ A, a g ∈ pool g) (hb : ∀ g ∈ B, b g ∈ pool g)
    (hab : ∀ g ∈ A, g ∈ B → a g = b g) :
    prob (Fintype.piFinset pool) (fun x => observes A a x ∧ observes B b x) =
      prob (Fintype.piFinset pool) (observes A a) *
        ∏ g ∈ B \ A, ((pool g).card : ℝ)⁻¹ := by
  let point (g : G) := if g ∈ A then a g else b g
  have hevent : (fun x => observes A a x ∧ observes B b x) = observes (A ∪ B) point := by
    funext x
    apply propext
    constructor
    · rintro ⟨hxa, hxb⟩ g hg
      by_cases hga : g ∈ A
      · simpa [point, hga] using hxa g hga
      · have hgb := (Finset.mem_union.mp hg).resolve_left hga
        simpa [point, hga] using hxb g hgb
    · intro hx
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · simpa [point, hg] using hx g (Finset.mem_union_left B hg)
      · have heq := hx g (Finset.mem_union_right A hg)
        by_cases hga : g ∈ A
        · simpa [point, hga, hab g hga hg] using heq
        · simpa [point, hga] using heq
  have hpoint : ∀ g ∈ A ∪ B, point g ∈ pool g := by
    intro g hg
    by_cases hga : g ∈ A
    · simpa [point, hga] using ha g hga
    · simpa [point, hga] using hb g ((Finset.mem_union.mp hg).resolve_left hga)
  have hsplit : A ∪ B = A ∪ (B \ A) := by
    ext g
    by_cases hg : g ∈ A <;> simp [hg]
  have hdj : Disjoint A (B \ A) := Finset.disjoint_left.mpr fun _ hg h =>
    (Finset.mem_sdiff.mp h).2 hg
  calc
    _ = prob (Fintype.piFinset pool) (observes (A ∪ B) point) :=
      prob_congr _ (fun x => Iff.of_eq (congrFun hevent x))
    _ = _ := by
      rw [prob_matches pool hne _ _ hpoint, prob_matches pool hne A a ha,
        hsplit, Finset.prod_union hdj]

theorem prob_matches_disjoint (pool : ∀ g, Finset (P g)) (hne : ∀ g, (pool g).Nonempty)
    (A B : Finset G) (a b : ∀ g, P g)
    (ha : ∀ g ∈ A, a g ∈ pool g) (hb : ∀ g ∈ B, b g ∈ pool g) (hdj : Disjoint A B) :
    prob (Fintype.piFinset pool) (fun x => observes A a x ∧ observes B b x) =
      prob (Fintype.piFinset pool) (observes A a) *
        prob (Fintype.piFinset pool) (observes B b) := by
  rw [prob_matches_joint pool hne A B a b ha hb
    (fun _ hgA hgB => (Finset.disjoint_left.mp hdj hgA hgB).elim),
    Finset.sdiff_eq_self_of_disjoint hdj.symm, prob_matches pool hne B b hb]

theorem prob_matches_conflict (pool : ∀ g, Finset (P g)) (A B : Finset G) (a b : ∀ g, P g)
    (g : G) (hgA : g ∈ A) (hgB : g ∈ B) (hneq : a g ≠ b g) :
    prob (Fintype.piFinset pool) (fun x => observes A a x ∧ observes B b x) = 0 := by
  have hevent : (fun x => observes A a x ∧ observes B b x) = fun _ => False := by
    funext x
    exact propext ⟨fun h => hneq ((h.1 g hgA).symm.trans (h.2 g hgB)), False.elim⟩
  calc
    _ = prob (Fintype.piFinset pool) (fun _ => False) :=
      prob_congr _ (fun x => Iff.of_eq (congrFun hevent x))
    _ = 0 := by rw [prob_eq_card]; simp

/-- For simple two-group edges of degree at most `D` and groups of size at
least `L`, the variance is at most `(1 + 2 * D / L)` times the mean. -/
theorem variance_group_hits_le (pool : ∀ g, Finset (P g)) (I : Finset E)
    (groups : E → Finset G) (point : E → ∀ g, P g) (D : ℕ) {L : ℝ} (hL : 0 < L)
    (hsize : ∀ g, L ≤ ((pool g).card : ℝ))
    (htwo : ∀ i ∈ I, (groups i).card = 2)
    (hpoint : ∀ i ∈ I, ∀ g ∈ groups i, point i g ∈ pool g)
    (hsimple : ∀ i ∈ I, ∀ j ∈ I, groups i = groups j →
      (∀ g ∈ groups i, point i g = point j g) → i = j)
    (hdegree : ∀ g (a : P g),
      (I.filter (fun i => g ∈ groups i ∧ point i g = a)).card ≤ D) :
    variance (Fintype.piFinset pool) (hits I (fun i => observes (groups i) (point i))) ≤
      (1 + 2 * D / L) *
        avg (Fintype.piFinset pool) (hits I (fun i => observes (groups i) (point i))) := by
  have hne (g : G) : (pool g).Nonempty := Finset.card_pos.mp <|
    Nat.cast_pos.mp (hL.trans_le (hsize g))
  let S := Fintype.piFinset pool
  let hit (i : E) := observes (groups i) (point i)
  let incident (i j : E) : Prop := ¬ Disjoint (groups i) (groups j) ∧
    ∀ g ∈ groups i, g ∈ groups j → point i g = point j g
  apply variance_hits_le S (Fintype.piFinset_nonempty.mpr hne) I hit incident (2 * D / L)
  · intro i hi j hj _ hn
    by_cases hdj : Disjoint (groups i) (groups j)
    · exact (prob_matches_disjoint pool hne _ _ _ _ (hpoint i hi) (hpoint j hj) hdj).le
    · have hconflict : ∃ g ∈ groups i, g ∈ groups j ∧ point i g ≠ point j g := by
        by_contra! hc
        exact hn ⟨hdj, hc⟩
      obtain ⟨g, hgi, hgj, hneq⟩ := hconflict
      change prob S (fun x => observes (groups i) (point i) x ∧
        observes (groups j) (point j) x) ≤ prob S (hit i) * prob S (hit j)
      rw [prob_matches_conflict pool _ _ _ _ g hgi hgj hneq]
      exact mul_nonneg (prob_nonneg S _) (prob_nonneg S _)
  · intro i hi
    let N := I.filter (fun j => j ≠ i ∧ incident i j)
    have hcount : N.card ≤ D + D := by
      obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp (htwo i hi)
      let atPoint (g : G) := I.filter (fun j => g ∈ groups j ∧ point j g = point i g)
      have hsub : N ⊆ atPoint u ∪ atPoint v := by
        intro j hj
        obtain ⟨hjI, _, hdj, hagree⟩ := Finset.mem_filter.mp hj
        obtain ⟨g, hgi, hgj⟩ := Finset.not_disjoint_iff.mp hdj
        have hmem : j ∈ atPoint g := Finset.mem_filter.mpr ⟨hjI, hgj, (hagree g hgi hgj).symm⟩
        rw [huv] at hgi
        rcases Finset.mem_insert.mp hgi with rfl | hgv
        · exact Finset.mem_union_left _ hmem
        · obtain rfl := Finset.mem_singleton.mp hgv
          exact Finset.mem_union_right _ hmem
      exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
        Nat.add_le_add (hdegree u (point i u)) (hdegree v (point i v))
    have hterm (j : E) (hj : j ∈ N) :
        prob S (fun x => hit i x ∧ hit j x) ≤ prob S (hit i) * L⁻¹ := by
      obtain ⟨hjI, hji, hdj, hagree⟩ := Finset.mem_filter.mp hj
      have heq : groups i ≠ groups j := fun he =>
        hji (hsimple i hi j hjI he (fun g hg => hagree g hg (he ▸ hg))).symm
      have hsub : ¬ groups j ⊆ groups i := fun h => heq <|
        ((Finset.subset_iff_eq_of_card_le (le_of_eq ((htwo i hi).trans (htwo j hjI).symm))).mp h).symm
      have hpos := (Finset.sdiff_nonempty.mpr hsub).card_pos
      have hinter := (Finset.not_disjoint_iff_nonempty_inter.mp (fun h => hdj h.symm)).card_pos
      have hcard := Finset.card_sdiff_add_card_inter (groups j) (groups i)
      have hone : (groups j \ groups i).card = 1 := by
        rw [htwo j hjI] at hcard
        omega
      obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hone
      change prob S (fun x => observes (groups i) (point i) x ∧
        observes (groups j) (point j) x) ≤ prob S (hit i) * L⁻¹
      rw [prob_matches_joint pool hne _ _ _ _ (hpoint i hi) (hpoint j hjI) hagree,
        hg, Finset.prod_singleton]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hL (hsize g)) (prob_nonneg S _)
    change (∑ j ∈ N, prob S (fun x => hit i x ∧ hit j x)) ≤ _
    calc
      _ ≤ ∑ _j ∈ N, prob S (hit i) * L⁻¹ := Finset.sum_le_sum hterm
      _ = N.card * (prob S (hit i) * L⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D + D : ℝ) * (prob S (hit i) * L⁻¹) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (prob_nonneg S _) (inv_nonneg.mpr hL.le))
        exact_mod_cast hcount
      _ = (2 * D / L) * prob S (hit i) := by rw [div_eq_mul_inv]; ring

/-- With group sizes at most `U`, every two-group edge has probability at
least `1 / U^2`. -/
theorem avg_group_hits_ge (pool : ∀ g, Finset (P g)) (hne : ∀ g, (pool g).Nonempty)
    (I : Finset E) (groups : E → Finset G) (point : E → ∀ g, P g) {U : ℝ}
    (hsize : ∀ g, ((pool g).card : ℝ) ≤ U)
    (htwo : ∀ i ∈ I, (groups i).card = 2)
    (hpoint : ∀ i ∈ I, ∀ g ∈ groups i, point i g ∈ pool g) :
    (I.card : ℝ) / U^2 ≤
      avg (Fintype.piFinset pool) (hits I (fun i => observes (groups i) (point i))) := by
  rw [avg_hits]
  calc
    _ = ∑ _i ∈ I, (U⁻¹)^2 := by
      rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨g, k, hgk, hgroups⟩ := Finset.card_eq_two.mp (htwo i hi)
      rw [prob_matches pool hne _ _ (hpoint i hi), hgroups,
        Finset.prod_insert (by simpa using hgk), Finset.prod_singleton, pow_two]
      have hpos (j : G) : 0 < ((pool j).card : ℝ) := Nat.cast_pos.mpr (hne j).card_pos
      exact mul_le_mul (inv_anti₀ (hpos g) (hsize g)) (inv_anti₀ (hpos k) (hsize k))
        (inv_nonneg.mpr (hpos k |>.trans_le (hsize k)).le) (inv_nonneg.mpr (hpos g).le)

/-- The same choice of one point from each group hits all but at most
`∑ c, (1 + 2 * D / L) / (|edges c| / U^2)` classes, under the edge count,
degree and group size hypotheses from the sampling argument. -/
theorem exists_group_sample_many_hits (pool : ∀ g, Finset (P g)) (J : Finset C)
    (edges : C → Finset E) (groups : E → Finset G) (point : E → ∀ g, P g)
    (D : ℕ) {L U : ℝ} (hL : 0 < L) (hU : 0 < U)
    (hlower : ∀ g, L ≤ ((pool g).card : ℝ)) (hupper : ∀ g, ((pool g).card : ℝ) ≤ U)
    (hnonempty : ∀ c ∈ J, (edges c).Nonempty)
    (htwo : ∀ c ∈ J, ∀ i ∈ edges c, (groups i).card = 2)
    (hpoint : ∀ c ∈ J, ∀ i ∈ edges c, ∀ g ∈ groups i, point i g ∈ pool g)
    (hsimple : ∀ c ∈ J, ∀ i ∈ edges c, ∀ j ∈ edges c, groups i = groups j →
      (∀ g ∈ groups i, point i g = point j g) → i = j)
    (hdegree : ∀ c ∈ J, ∀ g (a : P g),
      ((edges c).filter (fun i => g ∈ groups i ∧ point i g = a)).card ≤ D) :
    ∃ x ∈ Fintype.piFinset pool,
      (J.card : ℝ) - (∑ c ∈ J, (1 + 2 * D / L) / ((edges c).card / U^2)) ≤
        ((J.filter (fun c =>
          hits (edges c) (fun i => observes (groups i) (point i)) x ≠ 0)).card : ℝ) := by
  have hne (g : G) : (pool g).Nonempty := Finset.card_pos.mp <|
    Nat.cast_pos.mp (hL.trans_le (hlower g))
  apply exists_sample_many_hits _ (Fintype.piFinset_nonempty.mpr hne) J edges _
    (fun _ => 1 + 2 * D / L) (fun c => (edges c).card / U^2)
  · intro _ _
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hL.le)
  · intro c hc
    exact div_pos (Nat.cast_pos.mpr (hnonempty c hc).card_pos) (sq_pos_of_pos hU)
  · intro c hc
    exact avg_group_hits_ge pool hne (edges c) groups point hupper (htwo c hc) (hpoint c hc)
  · intro c hc
    exact variance_group_hits_le pool (edges c) groups point D hL hlower
      (htwo c hc) (hpoint c hc) (hsimple c hc) (hdegree c hc)

end Groups

end

end BLBC.Sampling

