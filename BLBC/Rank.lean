import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite rank-span arguments from the geometry of restrictions. -/

namespace BLBC.Rank

/-- The coordinate difference between ranks `i` and `i + m`. -/
def span (u : ℤ → ℝ) (i m : ℤ) : ℝ := u (i + m) - u i

/-- The two inequalities of Lemma 11 for spans sharing an endpoint. -/
def ComparableAt (u : ℤ → ℝ) (K : ℝ) (i m : ℤ) : Prop :=
  span u i m / K ≤ span u (i + m) m ∧
    span u (i + m) m ≤ K * span u i m

/-- Lemma 11's comparison on the ranks of a finite window `[first, last]`. -/
def WindowComparison (u : ℤ → ℝ) (K : ℝ) (m₀ first last : ℤ) : Prop :=
  ∀ i m : ℤ, m₀ ≤ m → first ≤ i - m → i + 3 * m ≤ last → ComparableAt u K i m

theorem span_add (u : ℤ → ℝ) (i m n : ℤ) :
    span u i (m + n) = span u i m + span u (i + m) n := by
  unfold span
  rw [← add_assoc]
  ring

theorem span_nonneg {u : ℤ → ℝ} (hu : Monotone u) (i : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    0 ≤ span u i m :=
  sub_nonneg.mpr (hu (by omega))

/-- The two total-span bounds, provided by the forward and reflected quartile
calculations in Lemma 11, imply the pair of adjacent-span bounds. -/
theorem comparableAt_of_total_bounds {u : ℤ → ℝ} {K : ℝ} (hK : 0 < K) {i m : ℤ}
    (hforward : span u i (m + m) ≤ (K + 1) * span u i m)
    (hreverse : span u i (m + m) ≤ (K + 1) * span u (i + m) m) :
    ComparableAt u K i m := by
  rw [span_add] at hforward hreverse
  constructor
  · apply (div_le_iff₀ hK).mpr
    linarith only [hreverse]
  · linarith only [hforward]

/-- The positive translation in the quartile bounds can be removed. -/
theorem total_bound_of_positive_translations {total part K : ℝ} (hK : 0 < K)
    (h : ∀ ε : ℝ, 0 < ε → total + ε ≤ (K + 1) * (part + ε)) :
    total ≤ (K + 1) * part := by
  by_contra! hgap
  let ε := (total - (K + 1) * part) / (2 * K)
  have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by positivity)
  have hmul : ε * (2 * K) = total - (K + 1) * part :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [h ε hε, hmul, hgap]

/-- The span after `steps` grid steps is at most `K^steps` times the initial
span. The total through that span is at most `steps + 1` times this bound. -/
theorem grid_upper_bounds {u : ℤ → ℝ} (hu : Monotone u) {K : ℝ} (hK : 1 ≤ K)
    {i m : ℤ} (hm : 0 ≤ m) {steps : ℕ}
    (hcomp : ∀ j : ℕ, j < steps → ComparableAt u K (i + (j : ℤ) * m) m) :
    span u (i + (steps : ℤ) * m) m ≤ K ^ steps * span u i m ∧
      span u i (((steps : ℤ) + 1) * m) ≤ ((steps : ℝ) + 1) * (K ^ steps * span u i m) := by
  induction steps with
  | zero => simp
  | succ j ih =>
    obtain ⟨hprevious, hprefix⟩ := ih (fun k hk => hcomp k (Nat.lt.step hk))
    have hK₀ : 0 ≤ K := by linarith
    have hindex : i + ((j + 1 : ℕ) : ℤ) * m = i + (j : ℤ) * m + m := by
      push_cast
      ring
    have hstep : span u (i + ((j + 1 : ℕ) : ℤ) * m) m ≤
        K ^ (j + 1) * span u i m := by
      calc
        span u (i + ((j + 1 : ℕ) : ℤ) * m) m = span u (i + (j : ℤ) * m + m) m := by
          rw [hindex]
        _ ≤ K * span u (i + (j : ℤ) * m) m := (hcomp j (Nat.lt_succ_self j)).2
        _ ≤ K * (K ^ j * span u i m) := mul_le_mul_of_nonneg_left hprevious hK₀
        _ = K ^ (j + 1) * span u i m := by rw [pow_succ]; ring
    have hgrow : K ^ j * span u i m ≤ K ^ (j + 1) * span u i m := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (pow_nonneg hK₀ _) hK) (span_nonneg hu i hm)
    have hcombine : (((j + 1 : ℕ) : ℤ) + 1) * m = ((j : ℤ) + 1) * m + m := by
      push_cast
      ring
    refine ⟨hstep, ?_⟩
    rw [hcombine, span_add, ← Nat.cast_succ, ← Nat.cast_succ]
    have hprefix' := hprefix.trans (mul_le_mul_of_nonneg_left hgrow (by positivity))
    push_cast at hstep ⊢
    linarith only [hprefix', hstep]

/-- A grid starting one step before `i` and spanning at least `2` gives a
positive lower bound for the anchor span in Lemma 14. -/
theorem grid_anchor_lower_bound {u : ℤ → ℝ} (hu : Monotone u) {K : ℝ} (hK : 1 ≤ K)
    {i m : ℤ} (hm : 0 ≤ m) {steps : ℕ} (hsteps : 0 < steps)
    (hcomp : ∀ j : ℕ, j < steps → ComparableAt u K (i - m + (j : ℤ) * m) m)
    (hwide : 2 ≤ span u (i - m) (((steps : ℤ) + 1) * m)) :
    2 / (((steps : ℝ) + 1) * K ^ (steps + 1)) ≤ span u i m := by
  have hK₀ : 0 < K := by linarith
  have hprevious : span u (i - m) m ≤ K * span u i m := by
    have hadjacent := (hcomp 0 hsteps).1
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_add_cancel] at hadjacent
    simpa [mul_comm] using (div_le_iff₀ hK₀).mp hadjacent
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    2 ≤ span u (i - m) (((steps : ℤ) + 1) * m) := hwide
    _ ≤ ((steps : ℝ) + 1) * (K ^ steps * span u (i - m) m) :=
      (grid_upper_bounds hu hK hm hcomp).2
    _ ≤ ((steps : ℝ) + 1) * (K ^ steps * (K * span u i m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprevious (by positivity)) (by positivity)
    _ = span u i m * (((steps : ℝ) + 1) * K ^ (steps + 1)) := by rw [pow_succ]; ring

/-- A single rightward doubling in Lemma 14. -/
theorem right_doubling {u : ℤ → ℝ} {K : ℝ} {i m : ℤ}
    (hcomp : ComparableAt u K i m) :
    (1 + 1 / K) * span u i m ≤ span u i (2 * m) := by
  rw [two_mul, span_add, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith only [hcomp.1]

/-- A single leftward doubling uses the comparison starting at `i - 2*m`. -/
theorem left_doubling {u : ℤ → ℝ} {K : ℝ} (hK : 0 < K) {i m : ℤ}
    (hcomp : ComparableAt u K (i - 2 * m) m) :
    (1 + 1 / K) * span u (i - m) m ≤ span u (i - 2 * m) (2 * m) := by
  have hindex : i - 2 * m + m = i - m := by omega
  have hadjacent := hcomp.2
  rw [hindex] at hadjacent
  have hdiv : span u (i - m) m / K ≤ span u (i - 2 * m) m :=
    (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hadjacent)
  calc
    (1 + 1 / K) * span u (i - m) m = span u (i - m) m + span u (i - m) m / K := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    _ ≤ span u (i - 2 * m) m + span u (i - m) m := by linarith only [hdiv]
    _ = span u (i - 2 * m) (2 * m) := by rw [two_mul, span_add, ← two_mul, hindex]

/-- Iteration of the rightward estimate with Lemma 14's rank margins. -/
theorem right_doubling_iterate {u : ℤ → ℝ} {K : ℝ} (hK : 0 < K)
    {i m m₀ first last : ℤ} {steps : ℕ} (hm : 0 ≤ m) (hm₀ : m₀ ≤ m)
    (hcomp : WindowComparison u K m₀ first last)
    (hmargins : ∀ j : ℕ, j < steps →
      first ≤ i - (2 : ℤ) ^ j * m ∧ i + 3 * ((2 : ℤ) ^ j * m) ≤ last) :
    (1 + 1 / K) ^ steps * span u i m ≤ span u i ((2 : ℤ) ^ steps * m) := by
  induction steps with
  | zero => simp
  | succ j ih =>
    have hgrowth : 0 ≤ (1 + 1 / K : ℝ) := by positivity
    have hlength : m₀ ≤ (2 : ℤ) ^ j * m := by
      calc
        m₀ ≤ m := hm₀
        _ = 1 * m := (one_mul m).symm
        _ ≤ (2 : ℤ) ^ j * m :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide)) hm
    obtain ⟨hleft, hright⟩ := hmargins j (Nat.lt_succ_self j)
    calc
      (1 + 1 / K) ^ (j + 1) * span u i m =
          (1 + 1 / K) * ((1 + 1 / K) ^ j * span u i m) := by rw [pow_succ]; ring
      _ ≤ (1 + 1 / K) * span u i ((2 : ℤ) ^ j * m) :=
        mul_le_mul_of_nonneg_left (ih (fun k hk => hmargins k (Nat.lt.step hk))) hgrowth
      _ ≤ span u i (2 * ((2 : ℤ) ^ j * m)) := right_doubling (hcomp _ _ hlength hleft hright)
      _ = span u i ((2 : ℤ) ^ (j + 1) * m) := by congr 1; rw [pow_succ]; ring

/-- Iteration of the leftward estimate with Lemma 14's rank margins. -/
theorem left_doubling_iterate {u : ℤ → ℝ} {K : ℝ} (hK : 0 < K)
    {i m m₀ first last : ℤ} {steps : ℕ} (hm : 0 ≤ m) (hm₀ : m₀ ≤ m)
    (hcomp : WindowComparison u K m₀ first last)
    (hmargins : ∀ j : ℕ, j < steps →
      first ≤ i - 3 * ((2 : ℤ) ^ j * m) ∧ i + (2 : ℤ) ^ j * m ≤ last) :
    (1 + 1 / K) ^ steps * span u (i - m) m ≤
      span u (i - (2 : ℤ) ^ steps * m) ((2 : ℤ) ^ steps * m) := by
  induction steps with
  | zero => simp
  | succ j ih =>
    have hgrowth : 0 ≤ (1 + 1 / K : ℝ) := by positivity
    have hlength : m₀ ≤ (2 : ℤ) ^ j * m := by
      calc
        m₀ ≤ m := hm₀
        _ = 1 * m := (one_mul m).symm
        _ ≤ (2 : ℤ) ^ j * m :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by decide)) hm
    let q : ℤ := (2 : ℤ) ^ j * m
    have hnext : (2 : ℤ) ^ (j + 1) * m = 2 * q := by rw [pow_succ]; dsimp [q]; ring
    obtain ⟨hleft, hright⟩ := hmargins j (Nat.lt_succ_self j)
    have hstep : ComparableAt u K (i - 2 * q) q :=
      hcomp _ _ hlength (by change first ≤ i - 3 * q at hleft; omega)
        (by change i + q ≤ last at hright; omega)
    calc
      (1 + 1 / K) ^ (j + 1) * span u (i - m) m =
          (1 + 1 / K) * ((1 + 1 / K) ^ j * span u (i - m) m) := by rw [pow_succ]; ring
      _ ≤ (1 + 1 / K) * span u (i - q) q :=
        mul_le_mul_of_nonneg_left (ih (fun k hk => hmargins k (Nat.lt.step hk))) hgrowth
      _ ≤ span u (i - 2 * q) (2 * q) := left_doubling hK hstep
      _ = span u (i - (2 : ℤ) ^ (j + 1) * m) ((2 : ℤ) ^ (j + 1) * m) := by rw [hnext]

/-- The finite rank argument of Lemma 15. The zero block `a, …, h` has
at most `m` entries. The margins suffice to compare at `i = h - m`. -/
theorem zero_block_bound {u : ℤ → ℝ} (hu : Monotone u)
    {K : ℝ} {a h m m₀ first last : ℤ} (hm : 1 ≤ m) (hm₀ : m₀ ≤ m)
    (hcomp : WindowComparison u K m₀ first last)
    (hleft : first + 2 * m ≤ h) (hright : h + 2 * m ≤ last)
    (ha : u a = 0) (hh : u h = 0) (hpos : 0 < u (h + 1)) :
    h - a + 1 ≤ m := by
  by_contra! hmany
  have hzero : u (h - m) = 0 := le_antisymm
    (hh ▸ hu (show h - m ≤ h by omega))
    (ha ▸ hu (show a ≤ h - m by omega))
  have hstrict : 0 < u (h + m) := lt_of_lt_of_le hpos (hu (by omega))
  have hupper := (hcomp (h - m) m hm₀ (by omega) (by omega)).2
  have hindex : h - m + m = h := by omega
  exact (not_le_of_gt hstrict) (by simpa [span, hindex, hzero, hh] using hupper)

/-- Three comparisons suffice to bound all four successive `m`-spans
from below by the total span divided by `4*K^3`. For `i = -2*m`, the
outer ranks needed by the comparisons are `-3*m` and `3*m`. -/
theorem four_spans_lower_bound {u : ℤ → ℝ} (hu : Monotone u) {K : ℝ} (hK : 1 ≤ K)
    {i m m₀ first last : ℤ} (hm : 0 ≤ m) (hm₀ : m₀ ≤ m)
    (hcomp : WindowComparison u K m₀ first last)
    (hleft : first ≤ i - m) (hright : i + 5 * m ≤ last) :
    let lower := span u i (4 * m) / (4 * K ^ 3)
    lower ≤ span u i m ∧ lower ≤ span u (i + m) m ∧
      lower ≤ span u (i + 2 * m) m ∧ lower ≤ span u (i + 3 * m) m := by
  let a := span u i m
  let b := span u (i + m) m
  let c := span u (i + 2 * m) m
  let d := span u (i + 3 * m) m
  have hKpos : 0 < K := by linarith
  have hab : a / K ≤ b ∧ b ≤ K * a := hcomp i m hm₀ hleft (by omega)
  have hbc : b / K ≤ c ∧ c ≤ K * b := by
    simpa [ComparableAt, b, c, show i + m + m = i + 2 * m by omega] using
      hcomp (i + m) m hm₀ (by omega) (by omega)
  have hcd : c / K ≤ d ∧ d ≤ K * c := by
    simpa [ComparableAt, c, d, show i + 2 * m + m = i + 3 * m by omega] using
      hcomp (i + 2 * m) m hm₀ (by omega) (by omega)
  have hab' : a ≤ K * b := by simpa [mul_comm] using (div_le_iff₀ hKpos).mp hab.1
  have hbc' : b ≤ K * c := by simpa [mul_comm] using (div_le_iff₀ hKpos).mp hbc.1
  have hcd' : c ≤ K * d := by simpa [mul_comm] using (div_le_iff₀ hKpos).mp hcd.1
  have self {i' : ℤ} : span u i' m ≤ K * span u i' m :=
    le_mul_of_one_le_left (span_nonneg hu i' hm) hK
  have ha : a ≤ K * a := self
  have hb : b ≤ K * b := self
  have hc : c ≤ K * c := self
  have hd : d ≤ K * d := self
  have chain {w x y z : ℝ} (hwx : w ≤ K * x) (hxy : x ≤ K * y) (hyz : y ≤ K * z) :
      w ≤ K ^ 3 * z := by
    calc
      w ≤ K * x := hwx
      _ ≤ K * (K * y) := mul_le_mul_of_nonneg_left hxy hKpos.le
      _ ≤ K * (K * (K * z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyz hKpos.le) hKpos.le
      _ = K ^ 3 * z := by ring
  have htotal : span u i (4 * m) = a + b + c + d := by
    unfold a b c d span
    rw [show i + m + m = i + 2 * m by omega,
      show i + 2 * m + m = i + 3 * m by omega,
      show i + 3 * m + m = i + 4 * m by omega]
    ring
  have hden : 0 < (4 * K ^ 3 : ℝ) := by positivity
  change _ ≤ a ∧ _ ≤ b ∧ _ ≤ c ∧ _ ≤ d
  rw [htotal]
  refine ⟨(div_le_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_,
    (div_le_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · linarith only [chain ha ha ha, chain hab.2 ha ha, chain hbc.2 hab.2 ha,
      chain hcd.2 hbc.2 hab.2]
  · linarith only [chain hab' hb hb, chain hb hb hb, chain hbc.2 hb hb, chain hcd.2 hbc.2 hb]
  · linarith only [chain hab' hbc' hc, chain hbc' hc hc, chain hc hc hc, chain hcd.2 hc hc]
  · linarith only [chain hab' hbc' hcd', chain hbc' hcd' hd, chain hcd' hd hd, chain hd hd hd]

end BLBC.Rank
