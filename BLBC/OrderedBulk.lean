import BLBC.Before
import BLBC.BoxUnion
import BLBC.EqualLevel

noncomputable section

open Filter Finset Topology Classical

namespace BLBC

/-- Select three closed ordered clouds using the given spreading coordinate. -/
theorem ordered_bulk {U : Ultrafilter ℕ} {P : Clouds} {X : Heights} {k l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (ih : Threshold k l)
    (h : SpreadCloud U (k + 1) l P X) :
    ∃ A Z B : Clouds,
      (∀ᶠ n in (U : Filter ℕ),
        ClosedIn (A n) (P n) ∧ ClosedIn (Z n) (P n) ∧ ClosedIn (B n) (P n)) ∧
      Earlier U A Z X ∧ Earlier U Z B X ∧ DenseTriples U A Z B := by
  obtain ⟨N, hN⟩ := ih
  have hNp (D : Cloud) (hD : N + 1 ≤ D.card) : BigLine D l ∨ BigClique D k :=
    hN D (by omega)
  obtain ⟨M, hM, hBlock⟩ := triple_block hNp (by omega)
  obtain ⟨c, hc⟩ := h.large
  let d := c + 1
  let factor := 2 * d * M
  have hd : 0 < d := Nat.succ_pos c
  have hlarge : ∀ᶠ n in (U : Filter ℕ), d * M ≤ n := hU (eventually_ge_atTop (d * M))
  let good (n : ℕ) (A Z B : Cloud) : Prop :=
    n ^ 2 ≤ factor ^ 2 * blockerTripleCount A Z B ∧
      ClosedIn A (P n) ∧ ClosedIn Z (P n) ∧ ClosedIn B (P n) ∧
      (∀ p ∈ A, ∀ z ∈ Z, X n p < X n z) ∧ (∀ z ∈ Z, ∀ q ∈ B, X n z < X n q)
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ A Z B : Cloud, good n A Z B := by
    filter_upwards [hc, h.bad, hlarge, h.aff, h.inj] with n hnc hbad hnlarge hXaff hXinj
    let q := (P n).card / M
    have hnc' : n ≤ d * (P n).card := hnc.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hMP : M ≤ (P n).card := Nat.le_of_mul_le_mul_left (hnlarge.trans hnc') hd
    have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hM).mpr (by simpa only [one_mul] using hMP)
    have hqP : M * q ≤ (P n).card := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self (P n).card M
    have hlinear : n ≤ factor * q := calc
      _ ≤ d * (P n).card := hnc'
      _ ≤ d * (M * (q + 1)) :=
        Nat.mul_le_mul_left d (Nat.lt_mul_div_succ (P n).card hM).le
      _ ≤ d * (M * (2 * q)) := Nat.mul_le_mul_left d (Nat.mul_le_mul_left M (by omega))
      _ = _ := by dsimp only [factor]; ring
    obtain ⟨D, _, hD, _, hDcard, _, _⟩ := generic_cut (P n) (M * q) hqP
    obtain ⟨A, Z, B, hA, hZ, hB, hAZ, hZB, hcount⟩ :=
      hBlock hq (hD.bad hbad) hXaff (hXinj.mono hD.sub) hDcard
    have hcount' : q ^ 2 ≤ blockerTripleCount A Z B := hcount
    refine ⟨A, Z, B, ?_, hA.trans hD, hZ.trans hD, hB.trans hD, hAZ, hZB⟩
    calc
      n ^ 2 = n * n := pow_two _
      _ ≤ (factor * q) * (factor * q) := Nat.mul_le_mul hlinear hlinear
      _ = factor ^ 2 * q ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcount'
  have hpick (n : ℕ) : ∃ A Z B : Cloud, (∃ A Z B : Cloud, good n A Z B) → good n A Z B := by
    by_cases he : ∃ A Z B : Cloud, good n A Z B
    · obtain ⟨A, Z, B, h⟩ := he
      exact ⟨A, Z, B, fun _ => h⟩
    · exact ⟨∅, ∅, ∅, fun h => (he h).elim⟩
  choose A Z B hAZB using hpick
  have hgood := hex.mono hAZB
  exact ⟨A, Z, B, hgood.mono (fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩),
    hgood.mono (fun _ h => h.2.2.2.2.1), hgood.mono (fun _ h => h.2.2.2.2.2),
    ⟨factor ^ 2, hgood.mono (fun _ h => h.1)⟩⟩

private theorem same_affine_level {x : Point → ℝ} (hx : AffCoord x) :
    ∃ p q : Point, p ≠ q ∧ x p = x q := by
  let p : Point := (1, 0)
  let q : Point := (0, 1)
  by_cases he : x p = x q
  · exact ⟨p, q, by simp [p, q], he⟩
  · let a := (x 0 - x q) / (x p - x q)
    let s := a • p + (1 - a) • q
    have ha : a * (x p - x q) = x 0 - x q :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr he)
    have hs : s.1 + s.2 = 1 := by
      simp [s, p, q, smul_eq_mul]
    refine ⟨s, 0, fun h => ?_, ?_⟩
    · rw [h] at hs
      norm_num at hs
    · dsimp only [s]
      rw [hx p q a (1 - a) (by ring)]
      linarith only [ha]

private theorem affine_difference {x y : Point → ℝ} (hx : AffCoord x) (hy : AffCoord y)
    (s : ℝ) : AffCoord (fun p => y p - s * x p) := by
  intro p q a b hab
  dsimp only
  rw [hx p q a b hab, hy p q a b hab]
  ring

private theorem difference_nonconstant {x y : Point → ℝ} (hx : AffCoord x)
    (hi : Function.Injective (fun p => (x p, y p))) (s : ℝ) :
    ∃ p q : Point, y p - s * x p ≠ y q - s * x q := by
  obtain ⟨p, q, hne, hpq⟩ := same_affine_level hx
  refine ⟨p, q, fun h => hne (hi (Prod.ext hpq ?_))⟩
  simpa only [hpq, sub_left_inj] using h

private theorem ratio_level_bound {P : Cloud} {x y : Point → ℝ} {k l : ℕ}
    (hbad : Bad P k l) (hx : AffCoord x) (hy : AffCoord y)
    (hi : Function.Injective (fun p => (x p, y p))) (hp : ∀ p ∈ P, 0 < x p)
    (t : ℝ) : (P.filter (fun p => |y p / x p| = t)).card ≤ 2 * l := by
  classical
  let D (s : ℝ) := P.filter (fun p => y p - s * x p = 0)
  have hD (s : ℝ) : (D s).card < l :=
    level_bound hbad (affine_difference hx hy s) (difference_nonconstant hx hi s) 0
  have hsub : P.filter (fun p => |y p / x p| = t) ⊆ D t ∪ D (-t) := by
    intro p h'
    obtain ⟨hP, ht⟩ := mem_filter.mp h'
    have ht₀ : 0 ≤ t := ht ▸ abs_nonneg _
    rcases (abs_eq ht₀).mp ht with he | he
    · exact mem_union_left _ (mem_filter.mpr ⟨hP, sub_eq_zero.mpr
        ((div_eq_iff (hp _ hP).ne').mp he)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hP, sub_eq_zero.mpr
        ((div_eq_iff (hp _ hP).ne').mp he)⟩)
  have hle := (card_le_card hsub).trans (card_union_le (D t) (D (-t)))
  have h₁ := hD t
  have h₂ := hD (-t)
  omega

private theorem finite_top_cut {A : Cloud} {f : Point → ℝ} {J m : ℕ}
    (hlevel : ∀ t : ℝ, (A.filter fun p => |f p| = t).card ≤ J)
    (hm : 0 < m) (hma : m + J ≤ A.card) :
    ∃ d : ℝ, 0 < d ∧ m ≤ (A.filter fun p => d ≤ |f p|).card ∧
      (A.filter fun p => d ≤ |f p|).card ≤ m + J := by
  classical
  obtain ⟨u, hu⟩ := listed_exists A (fun p => -|f p|)
  let d := -u (m : ℤ)
  let T := A.filter (fun p => d ≤ |f p|)
  let H := A.filter (fun p => d < |f p|)
  let E := A.filter (fun p => |f p| = d)
  have hm₁ : 1 ≤ (m : ℤ) := by omega
  have hmA : (m : ℤ) ≤ A.card := by exact_mod_cast (show m ≤ A.card by omega)
  have hT : m ≤ T.card := by
    have he := (hu.lecut _ hm₁ hmA (u (m : ℤ))).mp le_rfl
    have hset : A.filter (fun p => -|f p| ≤ u (m : ℤ)) = T := by
      ext p
      simp only [T, d, mem_filter]
      constructor <;> exact fun h => ⟨h.1, by linarith only [h.2]⟩
    rw [hset] at he
    exact_mod_cast he
  have hH : H.card < m := by
    have he : ((A.filter (fun p => -|f p| < u (m : ℤ))).card : ℤ) < m :=
      lt_of_not_ge (fun hc => (lt_irrefl _) ((hu.ltcut _ hm₁ hmA _).mpr hc))
    have hset : A.filter (fun p => -|f p| < u (m : ℤ)) = H := by
      ext p
      simp only [H, d, mem_filter]
      constructor <;> exact fun h => ⟨h.1, by linarith only [h.2]⟩
    rw [hset] at he
    exact_mod_cast he
  have hd : 0 < d := by
    by_contra! hn
    have hsub : T ⊆ H ∪ (A.filter fun p => |f p| = 0) := by
      intro p hp
      obtain ⟨hpA, _⟩ := mem_filter.mp hp
      by_cases he : |f p| = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨hpA, he⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hpA,
          hn.trans_lt (lt_of_le_of_ne (abs_nonneg _) (Ne.symm he))⟩)
    have hTA : T = A := by
      ext p
      simp [T, hn.trans (abs_nonneg (f p))]
    rw [hTA] at hsub
    have hstrict : A.card ≤ H.card + J :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (hlevel 0) _))
    omega
  have hsub : T ⊆ H ∪ E := by
    intro p hp
    obtain ⟨hpA, hpT⟩ := mem_filter.mp hp
    rcases hpT.lt_or_eq with hlt | he
    · exact mem_union_left _ (mem_filter.mpr ⟨hpA, hlt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpA, he.symm⟩)
  have hbound := (card_le_card hsub).trans (card_union_le H E)
  have hE : E.card ≤ J := hlevel d
  refine ⟨d, hd, hT, ?_⟩
  change T.card ≤ m + J
  omega

private theorem small_top_tail {U : Ultrafilter ℕ} {A : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hA : BoundedSize U A) (hAm : 0 < mass U A)
    (J : ℕ) (hlevel : ∀ᶠ n in (U : Filter ℕ),
      ∀ t : ℝ, ((A n).filter fun p => |f n p| = t).card ≤ J)
    {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ → ℝ, (∀ᶠ n in (U : Filter ℕ), 0 < d n) ∧
      Large U (fun n => (A n).filter fun p => d n ≤ |f n p|) ∧
      mass U (fun n => (A n).filter fun p => d n ≤ |f n p|) ≤ ε := by
  classical
  let θ := min ε (mass U A) / 3
  have hmin : 0 < min ε (mass U A) := lt_min he hAm
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθε : 2 * θ ≤ ε := by dsimp only [θ]; linarith [min_le_left ε (mass U A)]
  have hθA : 2 * θ < mass U A := by dsimp only [θ]; linarith [min_le_right ε (mass U A)]
  have hnear : ∀ᶠ n in (U : Filter ℕ), 2 * θ < ((A n).card : ℝ) / n :=
    (mass_tendsto hA).eventually (Ioi_mem_nhds hθA)
  obtain ⟨N, hN⟩ := exists_nat_gt (((J : ℝ) + 1) / θ)
  have hpad : ∀ᶠ n : ℕ in (U : Filter ℕ), (J : ℝ) + 1 ≤ θ * (n : ℝ) := by
    filter_upwards [(eventually_ge_atTop N).filter_mono hU] with n hn
    have hle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hh := (div_lt_iff₀ hθ).mp (hN.trans_le hle)
    simpa only [mul_comm] using hh.le
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 0 < n :=
    (eventually_gt_atTop 0).filter_mono hU
  let T (d : ℕ → ℝ) : Clouds := fun n => (A n).filter (fun p => d n ≤ |f n p|)
  let good (n : ℕ) (t : ℝ) : Prop := 0 < t ∧
    θ * n ≤ (((A n).filter fun p => t ≤ |f n p|).card : ℝ) ∧
    (((A n).filter fun p => t ≤ |f n p|).card : ℝ) ≤ 2 * θ * n
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ t, good n t := by
    filter_upwards [hnear, hpad, hnpos, hlevel] with n hn hpn hp hl
    have hp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hp
    let m := ⌈θ * (n : ℝ)⌉₊
    have hmlo : θ * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hmhi : (m : ℝ) < θ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsum : (m : ℝ) + J ≤ 2 * θ * (n : ℝ) := by linarith
    have hmpos : 0 < m := Nat.cast_pos.mp ((mul_pos hθ hp').trans_le hmlo)
    have hsize : m + J ≤ (A n).card := by
      exact_mod_cast hsum.trans ((lt_div_iff₀ hp').mp hn).le
    obtain ⟨t, ht, hlo, hhi⟩ := finite_top_cut hl hmpos hsize
    exact ⟨t, ht, hmlo.trans (Nat.cast_le.mpr hlo), (Nat.cast_le.mpr hhi).trans
      (by simpa only [Nat.cast_add] using hsum)⟩
  let d (n : ℕ) := Classical.epsilon (good n)
  have hg : ∀ᶠ n in (U : Filter ℕ), good n (d n) :=
    hex.mono (fun _ hn => Classical.epsilon_spec hn)
  have hT := hA.mono (A := T d) (Eventually.of_forall fun _ => filter_subset _ _)
  have hTL : θ ≤ mass U (T d) := by
    apply ge_of_tendsto (mass_tendsto hT)
    filter_upwards [hg, hnpos] with n hh hp
    exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr hh.2.1
  have hTH : mass U (T d) ≤ 2 * θ := by
    apply le_of_tendsto (mass_tendsto hT)
    filter_upwards [hg, hnpos] with n hh hp
    exact (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr hh.2.2
  exact ⟨d, hg.mono (fun _ hn => hn.1), (mass_pos_iff hU hT).mp (hθ.trans_le hTL),
    hTH.trans hθε⟩

private theorem subcloud_filter (U : Ultrafilter ℕ) (A : Clouds) (f : ℕ → Point → Prop) :
    Subcloud U (fun n => (A n).filter (f n)) A := by
  classical
  exact Eventually.of_forall fun _ => filter_subset _ _

private theorem segment_abs_bound {x y : Point → ℝ} (hx : AffCoord x) (hy : AffCoord y)
    {p z q : Point} (hp : 0 < x p) (hq : 0 < x q) (hseg : z ∈ openSegment ℝ p q) :
    |y z| ≤ |y p| + x z * |y q / x q| := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  rw [hx p q a b hab, hy p q a b hab]
  have hq' : |y q / x q| * x q = |y q| := by
    rw [abs_div, abs_of_pos hq, div_mul_cancel₀ _ hq.ne']
  calc
    _ ≤ |a * y p| + |b * y q| := abs_add_le _ _
    _ = a * |y p| + b * |y q| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ ≤ |y p| + (a * x p + b * x q) * |y q / x q| := by
      apply add_le_add
      · exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hab, hb])
      · calc
          _ = (b * x q) * |y q / x q| := by rw [← hq']; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg ha.le hp.le))
            (abs_nonneg _)

/-- Ordered closed subclouds cannot satisfy both opposite comparisons. -/
theorem impossible_order {U : Ultrafilter ℕ} {P : Clouds} {X : Heights} {k l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (ih : Threshold k l)
    (h : SpreadCloud U (k + 1) l P X) {Y : Heights}
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n) ∧
      Function.Injective (fun p => (X n p, Y n p)))
    (hs : ∀ A B : Clouds, (∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (P n) ∧
      ClosedIn (B n) (P n)) → Earlier U A B X →
      SmallBefore U A B Y ∧ SmallBefore U B A (fun n p => Y n p / X n p)) : False := by
  classical
  obtain ⟨A, Z, B, hclosed, hAZ, hZB, hdense⟩ := ordered_bulk hU ih h
  have ha : Subcloud U A P := hclosed.mono fun _ hn => hn.1.sub
  have hz : Subcloud U Z P := hclosed.mono fun _ hn => hn.2.1.sub
  have hb : Subcloud U B P := hclosed.mono fun _ hn => hn.2.2.sub
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hU
  have hzne : ∀ᶠ n in (U : Filter ℕ), (Z n).Nonempty := by
    obtain ⟨c, hc⟩ := hdense
    filter_upwards [hc, hnpos] with n hcn hn
    have hpos : 0 < blockerTripleCount (A n) (Z n) (B n) := by
      by_contra! hzero
      have he : blockerTripleCount (A n) (Z n) (B n) = 0 := by omega
      rw [he, mul_zero] at hcn
      exact (Nat.not_lt_of_ge hcn) (pow_pos hn _)
    obtain ⟨t, ht⟩ := card_pos.mp hpos
    exact ⟨t.2.1, (mem_product.mp (mem_product.mp (mem_filter.mp ht).1).2).1⟩
  have ht : Triad U l A Z B := by
    refine ⟨h.bound.mono ha, h.bound.mono hz, h.bound.mono hb, ?_, ?_⟩
    · filter_upwards [hAZ, hZB, hzne] with n hleft hright hne
      obtain ⟨z, hz⟩ := hne
      exact disjoint_left.mpr fun p hpA hpB =>
        lt_irrefl _ ((hleft p hpA z hz).trans (hright z hz p hpB))
    · filter_upwards [ha, hz, hb, h.bad] with n hA hZ hB hbad
      rintro ⟨a, b, c, D, hne, hD, hcard, hline⟩
      exact hbad.1 ⟨a, b, c, D, hne,
        hD.trans (union_subset (union_subset hA hZ) hB), hcard, hline⟩
  have hmass := (triMass_pos_iff hU ht).mpr hdense
  have hpair := (triMass_pairs ht).2.1
  have hmA : 0 < mass U A := by
    by_contra! hneg
    rw [le_antisymm hneg (mass_nonneg ht.ha), mul_zero, zero_mul] at hpair
    exact (not_lt_of_ge hpair) hmass
  have hmB : 0 < mass U B := by
    by_contra! hneg
    rw [le_antisymm hneg (mass_nonneg ht.hc), mul_zero] at hpair
    exact (not_lt_of_ge hpair) hmass
  let K := (l : ℝ) * mass U Z
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (mass_nonneg ht.hb)
  let ε := triMass U A Z B / (4 * (K + 1))
  have hden : 0 < 4 * (K + 1) := by positivity
  have hε : 0 < ε := div_pos hmass hden
  let R : Heights := fun n p => Y n p / X n p
  have hlevelA : ∀ᶠ n in (U : Filter ℕ),
      ∀ t : ℝ, ((A n).filter fun p => |Y n p| = t).card ≤ 2 * l := by
    filter_upwards [ha, h.aff, hy, h.bad] with n hA hx hy hbad
    have hnonconstant : ∃ p q : Point, Y n p ≠ Y n q := by
      simpa only [zero_mul, sub_zero] using difference_nonconstant hx hy.2 0
    intro t
    exact (card_le_card (filter_subset_filter _ hA)).trans
      (abs_level_bound hbad hy.1 hnonconstant t)
  have hlevelB : ∀ᶠ n in (U : Filter ℕ),
      ∀ t : ℝ, ((B n).filter fun p => |R n p| = t).card ≤ 2 * l := by
    filter_upwards [hb, h.aff, hy, h.bad, h.pos] with n hB hx hy hbad hpos
    intro t
    exact (card_le_card (filter_subset_filter _ hB)).trans
      (ratio_level_bound hbad hx hy.1 hy.2 hpos t)
  obtain ⟨d, hdp, hdlarge, hdsmall⟩ := small_top_tail hU ht.ha hmA (2 * l) hlevelA hε
  obtain ⟨e, hep, helarge, hesmall⟩ := small_top_tail hU ht.hc hmB (2 * l) hlevelB hε
  let A₁ : Clouds := fun n => (A n).filter fun p => d n ≤ |Y n p|
  let B₁ : Clouds := fun n => (B n).filter fun q => e n ≤ |R n q|
  let Z₁ : Clouds := fun n => (Z n).filter fun z => |Y n z| ≤ 3 * d n
  let Z₂ : Clouds := fun n => (Z n).filter fun z => |R n z| ≤ 3 * e n
  have hA₁ : Subcloud U A₁ A := subcloud_filter U A _
  have hB₁ : Subcloud U B₁ B := subcloud_filter U B _
  have hZ₁ : Subcloud U Z₁ Z := subcloud_filter U Z _
  have hZ₂ : Subcloud U Z₂ Z := subcloud_filter U Z _
  have hz₁ : ¬ Large U Z₁ :=
    (hs A Z (hclosed.mono fun _ hn => ⟨hn.1, hn.2.1⟩) hAZ).1 d hdp hdlarge
  have hz₂ : ¬ Large U Z₂ :=
    (hs Z B (hclosed.mono fun _ hn => hn.2) hZB).2 e hep helarge
  have hzero₁ : mass U Z₁ = 0 := by
    have hh := ht.hb.mono hZ₁
    exact le_antisymm (le_of_not_gt fun hp => hz₁ ((mass_pos_iff hU hh).mp hp)) (mass_nonneg hh)
  have hzero₂ : mass U Z₂ = 0 := by
    have hh := ht.hb.mono hZ₂
    exact le_antisymm (le_of_not_gt fun hp => hz₂ ((mass_pos_iff hU hh).mp hp)) (mass_nonneg hh)
  let D : Fin 4 → Clouds := ![A₁, A, A, A]
  let E : Fin 4 → Clouds := ![Z, Z, Z₁, Z₂]
  let F : Fin 4 → Clouds := ![B, B₁, B, B]
  have hAA : Subcloud U A A := Eventually.of_forall fun _ => Subset.rfl
  have hZZ : Subcloud U Z Z := Eventually.of_forall fun _ => Subset.rfl
  have hBB : Subcloud U B B := Eventually.of_forall fun _ => Subset.rfl
  have hcov := triMass_cover ht (univ : Finset (Fin 4)) D E F (by
    intro i _
    fin_cases i
    · exact ⟨hA₁, hZZ, hBB⟩
    · exact ⟨hAA, hZZ, hB₁⟩
    · exact ⟨hAA, hZ₁, hBB⟩
    · exact ⟨hAA, hZ₂, hBB⟩) (by
    filter_upwards [ha, hz, hb, h.aff, hy, h.pos] with n hA hZ hB hx hy hpos
    intro p hp z hz q hq hseg
    by_cases hp' : d n ≤ |Y n p|
    · exact ⟨0, mem_univ _, mem_filter.mpr ⟨hp, hp'⟩, hz, hq⟩
    by_cases hq' : e n ≤ |R n q|
    · exact ⟨1, mem_univ _, hp, hz, mem_filter.mpr ⟨hq, hq'⟩⟩
    by_cases hz₁' : |Y n z| ≤ 3 * d n
    · exact ⟨2, mem_univ _, hp, mem_filter.mpr ⟨hz, hz₁'⟩, hq⟩
    by_cases hz₂' : |R n z| ≤ 3 * e n
    · exact ⟨3, mem_univ _, hp, mem_filter.mpr ⟨hz, hz₂'⟩, hq⟩
    have hxz := hpos z (hZ hz)
    have hratio : 3 * e n * X n z < |Y n z| := by
      apply (lt_div_iff₀ hxz).mp
      rw [← abs_of_pos hxz, ← abs_div]
      exact lt_of_not_ge hz₂'
    have hp'' : |Y n p| < d n := lt_of_not_ge hp'
    have hq'' := mul_lt_mul_of_pos_left (lt_of_not_ge hq') hxz
    have hz'' := lt_of_not_ge hz₁'
    have hbound := segment_abs_bound hx hy.1 (hpos p (hA hp)) (hpos q (hB hq)) hseg
    change |Y n z| ≤ |Y n p| + X n z * |R n q| at hbound
    exfalso
    nlinarith only [hp'', hq'', hz'', hratio, hbound, abs_nonneg (Y n z)])
  have herrA : triMass U A₁ Z B ≤ K * ε := calc
    _ ≤ l * mass U A₁ * mass U Z := (triMass_pairs (ht.mono hA₁ hZZ hBB)).1
    _ = K * mass U A₁ := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdsmall hK
  have herrB : triMass U A Z B₁ ≤ K * ε :=
    (triMass_pairs (ht.mono hAA hZZ hB₁)).2.2.trans (mul_le_mul_of_nonneg_left hesmall hK)
  have herrZ₁ : triMass U A Z₁ B ≤ 0 := by
    have hh := (triMass_pairs (ht.mono hAA hZ₁ hBB)).1
    rwa [hzero₁, mul_zero] at hh
  have herrZ₂ : triMass U A Z₂ B ≤ 0 := by
    have hh := (triMass_pairs (ht.mono hAA hZ₂ hBB)).1
    rwa [hzero₂, mul_zero] at hh
  have hc : triMass U A Z B ≤
      triMass U A₁ Z B + triMass U A Z B₁ + triMass U A Z₁ B + triMass U A Z₂ B := by
    simpa [Fin.sum_univ_four, D, E, F] using hcov
  have hεeq : ε * (4 * (K + 1)) = triMass U A Z B := div_mul_cancel₀ _ hden.ne'
  nlinarith only [hc, herrA, herrB, herrZ₁, herrZ₂, hεeq, hε, mul_nonneg hK hε.le]

end BLBC
