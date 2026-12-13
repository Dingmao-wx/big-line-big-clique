import BLBC.TripleBulk

noncomputable section

open Filter Finset Classical

namespace BLBC

private def blockerSet (S : Fin 3 → Cloud) : Finset PointTriple :=
  ((S 0 ×ˢ S 1 ×ˢ S 2).filter (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2))

private theorem mem_blockerSet {S : Fin 3 → Cloud} {t : PointTriple} :
    t ∈ blockerSet S ↔
      (∀ i, triplePoint t i ∈ S i) ∧ t.2.1 ∈ openSegment ℝ t.1 t.2.2 := by
  simp only [blockerSet, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨h₀, h₁, h₂⟩, h⟩
    refine ⟨fun i => ?_, h⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨h, hz⟩
    exact ⟨⟨h 0, h 1, h 2⟩, hz⟩

private theorem blockerSet_collinear {P : Cloud} {S : Fin 3 → Cloud}
    (hS : ∀ i, S i ⊆ P) (hd : Disjoint (S 0) (S 2)) {t : PointTriple}
    (ht : t ∈ blockerSet S) : CollinearTripleIn P t := by
  obtain ⟨hmem, hs⟩ := mem_blockerSet.mp ht
  have hp : t.1 ∈ S 0 := hmem 0
  have hq : t.2.2 ∈ S 2 := hmem 2
  have hne : t.1 ≠ t.2.2 :=
    fun he => Finset.disjoint_left.mp hd hp (he.symm ▸ hq)
  have hcol := collinearTripleIn_of_blocker (hS 0 (hmem 0)) (hS 2 (hmem 2))
    (hS 1 (hmem 1)) hne hs
  have h₀₁ : t.1 ≠ t.2.1 := hcol.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h₁₂ : t.2.1 ≠ t.2.2 := hcol.injective.ne (show (2 : Fin 3) ≠ 1 by decide)
  refine ⟨fun i => hS i (hmem i), ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;>
      simp_all [triplePoint, Ne.symm hne, Ne.symm h₀₁, Ne.symm h₁₂]
  · exact hcol.area_zero_roles (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)

private def tripleDegree (T : Finset PointTriple) (i : Fin 3) (p : Point) : ℕ :=
  (T.filter fun t => triplePoint t i = p).card

private theorem triple_degree_le {P : Cloud} {T : Finset PointTriple} {l : ℕ}
    (hb : ¬ BigLine P l) (hT : ∀ t ∈ T, CollinearTripleIn P t) (i : Fin 3) (p : Point) :
    tripleDegree T i p ≤ l * P.card := by
  obtain ⟨j, hj⟩ := exists_ne i
  have heq : (T.filter fun t => triplePoint t i = p) =
      T.filter (fun t => triplePoint t i ∈ ({p} : Cloud) ∧ triplePoint t j ∈ P) := by
    ext t
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => ⟨h.1, h.2, (hT t h.1).mem j⟩, fun h => ⟨h.1, h.2.1⟩⟩
  unfold tripleDegree
  rw [heq]
  have h := triple_marginal_card_le hb hT hj.symm {p} P
  simp only [card_singleton, mul_one] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.sub_le l 3))

private theorem card_restrict_role (T : Finset PointTriple) (i : Fin 3) (E : Cloud) :
    (T.filter (fun t => triplePoint t i ∈ E)).card = ∑ p ∈ E, tripleDegree T i p := by
  have h := card_eq_sum_card_fiberwise
    (f := fun t => triplePoint t i) (s := T.filter (fun t => triplePoint t i ∈ E))
      (t := E) (fun t ht => (mem_filter.mp ht).2)
  rw [h]
  apply sum_congr rfl
  intro p hp
  congr 1
  ext t
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hp⟩, h.2⟩⟩

private theorem replace_role (S : Fin 3 → Cloud) (i : Fin 3) {E : Cloud} (hE : E ⊆ S i) :
    blockerSet (Function.update S i E) =
      (blockerSet S).filter (fun t => triplePoint t i ∈ E) := by
  ext t
  simp only [mem_filter, mem_blockerSet]
  constructor
  · rintro ⟨h, hs⟩
    have ht : triplePoint t i ∈ E := by simpa using h i
    refine ⟨⟨fun j => ?_, hs⟩, ht⟩
    by_cases hj : j = i
    · subst j
      exact hE ht
    · simpa [Function.update_of_ne hj] using h j
  · rintro ⟨⟨hm, hs⟩, ht⟩
    refine ⟨fun j => ?_, hs⟩
    by_cases hj : j = i
    · subst j
      simpa using ht
    · simpa [Function.update_of_ne hj] using hm j

/-- Every role of a dense triple system has a large subset whose every large
subcloud still supports a quadratic number of triples. Distinctness of the
two endpoint clouds suffices for the counting argument. -/
theorem dense_triples_degrees {U : Ultrafilter ℕ} {P : Clouds} {S : Fin 3 → Clouds}
    {k l : ℕ} (hdense : DenseTriples U (S 0) (S 1) (S 2)) (hbound : BoundedSize U P)
    (hbad : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l) (hsub : ∀ i, Subcloud U (S i) P)
    (hdisjoint : ∀ᶠ n in (U : Filter ℕ), Disjoint (S 0 n) (S 2 n)) (i : Fin 3) :
    ∃ D : Clouds, Large U D ∧ Subcloud U D (S i) ∧ ∀ E : Clouds,
      Large U E → Subcloud U E D →
        DenseTriples U ((Function.update S i E) 0) ((Function.update S i E) 1)
          ((Function.update S i E) 2) := by
  obtain ⟨c, hc⟩ := hdense
  obtain ⟨K, hK⟩ := hbound
  let c₀ := c + 1
  let K₀ := K + 1
  let factor := 2 * c₀ * K₀
  let T (n : ℕ) := blockerSet (fun j => S j n)
  let deg (n : ℕ) := tripleDegree (T n) i
  let D (n : ℕ) := (S i n).filter (fun p => n ≤ factor * deg n p)
  have hSubD : Subcloud U D (S i) := Eventually.of_forall (fun n => filter_subset _ _)
  have hAll : ∀ᶠ n in (U : Filter ℕ), ∀ j, S j n ⊆ P n := by
    have h := (eventually_all_finset (univ : Finset (Fin 3))).mpr (fun j _ => hsub j)
    simpa only [mem_univ, true_implies] using h
  refine ⟨D, ?_, hSubD, ?_⟩
  · refine ⟨2 * c₀ * l * K₀, ?_⟩
    filter_upwards [hc, hK, hbad, hAll, hdisjoint] with n hCn hKn hbn hSn hdn
    let L := (S i n) \ D n
    have hM : ∀ t ∈ T n, triplePoint t i ∈ S i n :=
      fun t ht => (mem_blockerSet.mp ht).1 i
    have hTotal : (∑ p ∈ L, deg n p) + (∑ p ∈ D n, deg n p) = (T n).card := by
      dsimp only [L]
      rw [sum_sdiff (filter_subset _ _)]
      exact (card_eq_sum_card_fiberwise hM).symm
    have hKbound : (P n).card ≤ K₀ * n :=
      hKn.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))
    have hLbound : L.card ≤ K₀ * n := (card_le_card (sdiff_subset.trans (hSn i))).trans hKbound
    have hLow : factor * (∑ p ∈ L, deg n p) ≤ K₀ * n ^ 2 := calc
      _ = ∑ p ∈ L, factor * deg n p := mul_sum _ _ _
      _ ≤ ∑ _p ∈ L, n := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpS, hpD⟩ := mem_sdiff.mp hp
        exact (lt_of_not_ge (fun hd => hpD (mem_filter.mpr ⟨hpS, hd⟩))).le
      _ = L.card * n := by simp [nsmul_eq_mul]
      _ ≤ (K₀ * n) * n := Nat.mul_le_mul_right _ hLbound
      _ = _ := by ring
    have hLow' : 2 * c₀ * (∑ p ∈ L, deg n p) ≤ n ^ 2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < K₀ from Nat.succ_pos K)
      calc
        _ = factor * (∑ p ∈ L, deg n p) := by dsimp only [factor]; ring
        _ ≤ K₀ * n ^ 2 := hLow
    have hDensity : n ^ 2 ≤ c₀ * (T n).card :=
      hCn.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hHigh : n ^ 2 ≤ 2 * c₀ * (∑ p ∈ D n, deg n p) := by
      have h2 := Nat.mul_le_mul_left 2 hDensity
      have h2total : 2 * (c₀ * (T n).card) =
          2 * c₀ * (∑ p ∈ L, deg n p) + 2 * c₀ * (∑ p ∈ D n, deg n p) := by
        rw [← hTotal]
        ring
      rw [h2total] at h2
      omega
    have hDeg (p : Point) : deg n p ≤ l * (K₀ * n) :=
      (triple_degree_le hbn.1 (fun _ ht => blockerSet_collinear hSn hdn ht) i p).trans
        (Nat.mul_le_mul_left l hKbound)
    have hSum : (∑ p ∈ D n, deg n p) ≤ (D n).card * (l * (K₀ * n)) := calc
      _ ≤ ∑ _p ∈ D n, l * (K₀ * n) := sum_le_sum (fun p _ => hDeg p)
      _ = _ := by simp [nsmul_eq_mul]
    by_cases hn : n = 0
    · simp [hn]
    · have hMul : n * n ≤ (2 * c₀ * l * K₀ * (D n).card) * n := calc
        _ = n ^ 2 := (pow_two _).symm
        _ ≤ 2 * c₀ * (∑ p ∈ D n, deg n p) := hHigh
        _ ≤ 2 * c₀ * ((D n).card * (l * (K₀ * n))) := Nat.mul_le_mul_left _ hSum
        _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right hMul (Nat.pos_of_ne_zero hn)
  · intro E hE hED
    obtain ⟨e, he⟩ := hE
    refine ⟨e * factor, ?_⟩
    filter_upwards [he, hED] with n heₙ heD
    have hES : E n ⊆ S i n := heD.trans (filter_subset _ _)
    let G := (T n).filter (fun t => triplePoint t i ∈ E n)
    have hSum : (E n).card * n ≤ factor * G.card := calc
      _ = ∑ _p ∈ E n, n := by simp [nsmul_eq_mul]
      _ ≤ ∑ p ∈ E n, factor * deg n p :=
        sum_le_sum (fun p hp => (mem_filter.mp (heD hp)).2)
      _ = _ := by
        dsimp only [G]
        rw [card_restrict_role, mul_sum]
    have hUpdate : (fun j => (Function.update S i E) j n) =
        Function.update (fun j => S j n) i (E n) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Function.update_of_ne hj]
    have hG : blockerTripleCount ((Function.update S i E) 0 n)
        ((Function.update S i E) 1 n) ((Function.update S i E) 2 n) = G.card := by
      change (blockerSet (fun j => (Function.update S i E) j n)).card = G.card
      rw [hUpdate, replace_role _ _ hES]
    rw [hG]
    calc
      n ^ 2 = n * n := pow_two _
      _ ≤ (e * (E n).card) * n := Nat.mul_le_mul_right _ heₙ
      _ = e * ((E n).card * n) := by ring
      _ ≤ e * (factor * G.card) := Nat.mul_le_mul_left _ hSum
      _ = _ := by ring

end BLBC

