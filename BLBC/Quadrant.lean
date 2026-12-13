import BLBC.Window

noncomputable section

open Set

namespace BLBC

private def reflect (b : Bool) (t : ℝ) : ℝ := if b then -t else t

private theorem abs_reflect (b : Bool) (t : ℝ) : |reflect b t| = |t| := by
  cases b <;> simp [reflect]

private theorem reflect_sub (b : Bool) (x y : ℝ) :
    reflect b (x - y) = reflect b x - reflect b y := by
  cases b <;> simp [reflect]; ring

private theorem missing_slope_interval {S : Set ℝ} (h : ¬ Dense S) :
    ∃ (b : Bool) (a e : ℝ), 0 < e ∧ e < a ∧ ∀ t, |t - a| < e → reflect b t ∉ S := by
  have hx : ∃ x, x ∉ closure S := by
    by_contra! h'
    exact h h'
  obtain ⟨x, hx⟩ := hx
  have ho : IsOpen (closure S)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨r, hr, hrx⟩ := Metric.isOpen_iff.mp ho x hx
  have hq : ∃ q, q ≠ 0 ∧ q ∈ (closure S)ᶜ := by
    by_cases hx₀ : x = 0
    · refine ⟨r / 2, by positivity, hrx ?_⟩
      simpa [hx₀, Metric.mem_ball, Real.dist_eq, abs_of_pos hr] using half_lt_self hr
    · exact ⟨x, hx₀, hx⟩
  obtain ⟨q, hq₀, hq⟩ := hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho q hq
  let b : Bool := decide (q < 0)
  let a : ℝ := |q|
  let e : ℝ := min (δ / 2) (a / 2)
  have ha : 0 < a := abs_pos.mpr hq₀
  have heb : e ≤ δ / 2 := min_le_left _ _
  have hea : e ≤ a / 2 := min_le_right _ _
  have hrefl : reflect b a = q := by
    rcases lt_or_gt_of_ne hq₀ with hneg | hpos
    · simp [b, a, reflect, hneg, abs_of_neg hneg]
    · simp [b, a, reflect, not_lt_of_ge hpos.le, abs_of_pos hpos]
  refine ⟨b, a, e, lt_min (half_pos hδ) (half_pos ha), by linarith, ?_⟩
  intro t ht hts
  have hdist : dist (reflect b t) q = |t - a| := by
    rw [Real.dist_eq, ← hrefl, ← reflect_sub, abs_reflect]
  have hout : reflect b t ∈ (closure S)ᶜ := hball (by
    rw [Metric.mem_ball, hdist]
    linarith)
  exact hout (subset_closure hts)

private def heading (d : Fin 4) (p : Point) : ℝ :=
  Cone.dot p (Cone.axis d 0)

private def transverse (d : Fin 4) (b : Bool) (p : Point) : ℝ :=
  reflect b (Cone.dot p (Cone.normal (Cone.axis d 0)))

private theorem aff_heading (d : Fin 4) : AffCoord (heading d) := by
  intro p q s t _
  simp only [heading, Cone.dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

private theorem aff_transverse (d : Fin 4) (b : Bool) : AffCoord (transverse d b) := by
  intro p q s t _
  cases b <;> simp [transverse, reflect, Cone.dot, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

private theorem heading_tail {X : Sites} (ht : Tails X) (d : Fin 4) (b : Bool) (B : ℝ) :
    ∃ i, B < heading d (X i) ∧ |transverse d b (X i)| ≤ 1 := by
  simpa only [heading, transverse, abs_reflect] using ht d B

private theorem transverse_tail {X : Sites} (ht : Tails X) (d : Fin 4) (b : Bool) (B : ℝ) :
    ∃ i, B < transverse d b (X i) ∧ |heading d (X i)| ≤ 1 := by
  obtain ⟨i, hi, hw⟩ := ht (if b then d + 3 else d + 1) B
  refine ⟨i, ?_⟩
  fin_cases d <;> cases b <;>
    simp [heading, transverse, reflect, Cone.dot, Cone.axis, Cone.normal,
      Fin.val_add] at hi hw ⊢ <;> exact ⟨hi, hw⟩

private theorem ray_in_heading (d : Fin 4) (b : Bool) (p : Point) (hx : heading d p ≠ 0) :
    heading d p • Cone.axis d (reflect b (transverse d b p / heading d p)) = p := by
  have hs : reflect b (transverse d b p / heading d p) =
      Cone.dot p (Cone.normal (Cone.axis d 0)) / heading d p := by
    cases b <;> simp [transverse, reflect, neg_div]
  rw [hs]
  fin_cases d <;> apply Prod.ext <;>
    simp [heading, Cone.dot, Cone.axis, Cone.normal, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ⊢ <;>
    field_simp

private theorem coordinates_bound (d : Fin 4) (b : Bool) (p : Point) (B : ℝ)
    (hx : |heading d p| ≤ B) (hy : |transverse d b p| ≤ B) :
    |p.1| ≤ B ∧ |p.2| ≤ B := by
  rw [transverse, abs_reflect] at hy
  fin_cases d <;>
    simp [heading, Cone.dot, Cone.axis, Cone.normal] at hx hy <;> tauto

/-- A missing sector yields a convex window with two unbounded arms,
affine V-shaped bounds, and bounded slices in the transverse coordinate. -/
theorem missing_sector {X : Sites} (ht : Tails X) (d : Fin 4) (H : ℝ)
    (h : ¬ Dense (Cone.RaySlopes (Set.range X) d H)) :
    ∃ (W : Set Point) (u v : Point → ℝ) (c A : ℝ), Convex ℝ W ∧ AffCoord u ∧ AffCoord v ∧
      0 < c ∧ 0 < A ∧
      (∀ B : ℝ, ∃ i, X i ∈ W ∧ B < u (X i)) ∧
      (∀ B : ℝ, ∃ i, X i ∈ W ∧ u (X i) < B) ∧
      (∀ i, X i ∈ W → c * |u (X i)| - A ≤ v (X i) ∧ v (X i) ≤ A * |u (X i)| + A) ∧
      (∀ R : ℝ, ∃ B : ℝ, ∀ i, X i ∈ W → |u (X i)| ≤ R →
        |(X i).1| ≤ B ∧ |(X i).2| ≤ B) := by
  obtain ⟨b, a, e, he, hea, hgap⟩ := missing_slope_interval h
  have ha : 0 < a := he.trans hea
  let x := heading d
  let y := transverse d b
  let W : Set Point := {p | -1 ≤ x p ∧ -1 ≤ y p}
  let u (p : Point) := y p - a * x p
  let v (p : Point) := a * x p + y p
  let K := max H 1
  let C := 1 + 2 * a / e
  let A := C + 2 * a * K + 2 * a + 2
  have hK : 1 ≤ K := le_max_right _ _
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hA₁ : 2 * a * K ≤ A := by
    dsimp [A]
    linarith
  have hA₂ : C ≤ A := by
    dsimp [A]
    have : 0 ≤ 2 * a * K := by positivity
    linarith
  have hA₃ : 2 * a ≤ A := by
    dsimp [A]
    have : 0 ≤ 2 * a * K := by positivity
    linarith
  have hA₄ : 2 ≤ A := by
    dsimp [A]
    have : 0 ≤ 2 * a * K := by positivity
    linarith
  have hxa : AffCoord x := aff_heading d
  have hya : AffCoord y := aff_transverse d b
  have x_bound (i : ℕ) : x (X i) ≤ K + |u (X i)| / e := by
    by_cases hx : K < x (X i)
    · have hx₀ : 0 < x (X i) := zero_lt_one.trans_le (hK.trans hx.le)
      have hnot : ¬ |y (X i) / x (X i) - a| < e := by
        intro hz
        refine hgap _ hz ⟨x (X i), (le_max_left H 1).trans_lt hx, i, ?_⟩
        exact (ray_in_heading d b (X i) hx₀.ne').symm
      have heq : |y (X i) / x (X i) - a| = |u (X i)| / x (X i) := by
        have hdiv : u (X i) / x (X i) = y (X i) / x (X i) - a := by
          dsimp [u]
          rw [sub_div, mul_div_cancel_right₀ _ hx₀.ne']
        rw [← hdiv, abs_div, abs_of_pos hx₀]
      rw [heq, not_lt, le_div_iff₀ hx₀] at hnot
      have hxu : x (X i) ≤ |u (X i)| / e := by
        apply (le_div_iff₀ he).mpr
        rwa [mul_comm]
      linarith
    · exact (le_of_not_gt hx).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨W, u, v, 1, A, ?_, ?_, ?_, zero_lt_one, by linarith, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq s t hs ht hst
    change -1 ≤ x p ∧ -1 ≤ y p at hp
    change -1 ≤ x q ∧ -1 ≤ y q at hq
    change -1 ≤ x (s • p + t • q) ∧ -1 ≤ y (s • p + t • q)
    rw [hxa _ _ _ _ hst, hya _ _ _ _ hst]
    constructor <;>
      nlinarith [mul_nonneg hs (show 0 ≤ x p + 1 by linarith [hp.1]),
        mul_nonneg ht (show 0 ≤ x q + 1 by linarith [hq.1]),
        mul_nonneg hs (show 0 ≤ y p + 1 by linarith [hp.2]),
        mul_nonneg ht (show 0 ≤ y q + 1 by linarith [hq.2])]
  · intro p q s t hst
    simp only [u, hxa p q s t hst, hya p q s t hst]
    ring
  · intro p q s t hst
    simp only [v, hxa p q s t hst, hya p q s t hst]
    ring
  · intro B
    obtain ⟨i, hi, hix⟩ := transverse_tail ht d b (max 0 (B + a))
    change max 0 (B + a) < y (X i) at hi
    change |x (X i)| ≤ 1 at hix
    have hxle := abs_le.mp hix
    refine ⟨i, ⟨hxle.1, by linarith [(le_max_left 0 (B + a)).trans_lt hi]⟩, ?_⟩
    dsimp [u]
    linarith [mul_le_mul_of_nonneg_left hxle.2 ha.le, (le_max_right 0 (B + a)).trans_lt hi]
  · intro B
    obtain ⟨i, hi, hiy⟩ := heading_tail ht d b (max 0 ((1 - B) / a))
    change max 0 ((1 - B) / a) < x (X i) at hi
    change |y (X i)| ≤ 1 at hiy
    have hyle := abs_le.mp hiy
    refine ⟨i, ⟨by linarith [(le_max_left 0 ((1 - B) / a)).trans_lt hi], hyle.1⟩, ?_⟩
    dsimp [u]
    have hlow := (div_lt_iff₀ ha).mp ((le_max_right 0 ((1 - B) / a)).trans_lt hi)
    nlinarith [hyle.2]
  · intro i hi
    change -1 ≤ x (X i) ∧ -1 ≤ y (X i) at hi
    have hlow : |u (X i)| ≤ v (X i) + A := by
      apply abs_le.mpr
      dsimp [u, v]
      constructor
      · linarith [hi.2]
      · linarith [mul_le_mul_of_nonneg_left hi.1 ha.le]
    have hu : u (X i) ≤ |u (X i)| := le_abs_self _
    have hx := mul_le_mul_of_nonneg_left (x_bound i) (show 0 ≤ 2 * a by positivity)
    have hupper : v (X i) ≤ C * |u (X i)| + 2 * a * K := by
      have heq : v (X i) = u (X i) + (2 * a) * x (X i) := by
        dsimp [u, v]
        ring
      rw [heq]
      calc
        _ ≤ |u (X i)| + (2 * a) * (K + |u (X i)| / e) := add_le_add hu hx
        _ = _ := by dsimp [C]; ring
    constructor
    · linarith
    · exact hupper.trans (add_le_add (mul_le_mul_of_nonneg_right hA₂ (abs_nonneg _)) hA₁)
  · intro R
    let D := K + |R| / e
    have hD : 1 ≤ D := hK.trans (le_add_of_nonneg_right (by positivity))
    refine ⟨D + (|R| + a * D), ?_⟩
    intro i hi hRi
    have hRabs := hRi.trans (le_abs_self R)
    have hxD : |x (X i)| ≤ D := by
      apply abs_le.mpr
      exact ⟨(neg_le_neg hD).trans hi.1,
        (x_bound i).trans (add_le_add_left (div_le_div_of_nonneg_right hRabs he.le) K)⟩
    have hyD : |y (X i)| ≤ |R| + a * D := by
      have hy : y (X i) = u (X i) + a * x (X i) := by dsimp [u]; ring
      rw [hy]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ha]
      exact add_le_add hRabs (mul_le_mul_of_nonneg_left hxD ha.le)
    exact coordinates_bound d b (X i) _
      (hxD.trans (le_add_of_nonneg_right (by positivity)))
      (hyD.trans (le_add_of_nonneg_left (by linarith)))

end BLBC

