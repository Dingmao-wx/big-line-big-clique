import BLBC.Cross
import BLBC.TripleMass

namespace BLBC
open Filter Topology
open scoped BigOperators

private theorem blocker_count_le_pairs {A Z B : Cloud} {l : ℕ}
    (hdis : Disjoint A B) (hline : ¬ BigLine (A ∪ Z ∪ B) l)
    {i j : Fin 3} (hij : i ≠ j) (D : Finset (Point × Point))
    (hmap : ∀ p ∈ A, ∀ z ∈ Z, ∀ q ∈ B, z ∈ openSegment ℝ p q →
      (triplePoint (p, q, z) i, triplePoint (p, q, z) j) ∈ D) :
    blockerTripleCount A Z B ≤ l * D.card := by
  classical
  let T := (A ×ˢ Z ×ˢ B).filter (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)
  let swap (t : PointTriple) : PointTriple := (t.1, t.2.2, t.2.1)
  let W := T.image swap
  have hcard : W.card = blockerTripleCount A Z B :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg swap h)
  have hGeom (t : PointTriple) (ht : t ∈ W) :
      t.1 ∈ A ∧ t.2.1 ∈ B ∧ t.2.2 ∈ Z ∧ t.2.2 ∈ openSegment ℝ t.1 t.2.1 := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hprod, hseg⟩ := Finset.mem_filter.mp hr
    obtain ⟨hp, hrest⟩ := Finset.mem_product.mp hprod
    obtain ⟨hz, hq⟩ := Finset.mem_product.mp hrest
    exact ⟨hp, hq, hz, hseg⟩
  have hcol (t : PointTriple) (ht : t ∈ W) : CollinearTripleIn (A ∪ Z ∪ B) t := by
    obtain ⟨hp, hq, hz, hseg⟩ := hGeom t ht
    have hne : t.1 ≠ t.2.1 := fun h => Finset.disjoint_left.mp hdis hp (h.symm ▸ hq)
    exact collinearTripleIn_of_blocker (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      (Finset.mem_union_right _ hq) (Finset.mem_union_left _ (Finset.mem_union_right _ hz)) hne hseg
  rw [← hcard]
  exact pair_maps_to_bound hline hcol hij D
    (fun t ht => hmap _ (hGeom t ht).1 _ (hGeom t ht).2.2.1 _ (hGeom t ht).2.1 (hGeom t ht).2.2.2)

private noncomputable def row_pairs (A : Cloud) (F : Point → Cloud) : Finset (Point × Point) :=
  A.biUnion (fun p => ({p} : Cloud) ×ˢ F p)

private theorem mem_row_pairs {A : Cloud} {F : Point → Cloud} {p q : Point}
    (hp : p ∈ A) (hq : q ∈ F p) : (p, q) ∈ row_pairs A F :=
  Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hq⟩⟩

private theorem row_pairs_budget (A : Cloud) (F : Point → Cloud) (v : ℝ)
    (hcard : ∀ p ∈ A, ((F p).card : ℝ) ≤ v) : ((row_pairs A F).card : ℝ) ≤ v * A.card := by
  have hsum : (row_pairs A F).card ≤ ∑ p ∈ A, (F p).card := by
    unfold row_pairs
    simpa only [Finset.card_product, Finset.card_singleton, one_mul] using
      (Finset.card_biUnion_le (s := A) (t := fun p => ({p} : Cloud) ×ˢ F p))
  calc
    _ ≤ ∑ p ∈ A, ((F p).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _p ∈ A, v := Finset.sum_le_sum hcard
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem triMass_fiber_of_pairs {U : Ultrafilter ℕ} {A Z B W : Clouds} {l : ℕ}
    (ht : Triad U l A Z B) (hbW : BoundedSize U W) {i j : Fin 3} (hij : i ≠ j)
    {F : ℕ → Point → Cloud} {t : ℝ}
    (hcard : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ W n, ((F n p).card : ℝ) ≤ t * n)
    (hmap : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ Z n, ∀ q ∈ B n,
      z ∈ openSegment ℝ p q → (triplePoint (p, q, z) i, triplePoint (p, q, z) j) ∈ row_pairs (W n) (F n)) :
    triMass U A Z B ≤ l * t * mass U W := by
  apply le_of_tendsto_of_tendsto (triMass_tendsto ht) ((mass_tendsto hbW).const_mul ((l : ℝ) * t))
  filter_upwards [ht.dis, ht.line, hcard, hmap] with n hdis hline hcn hmn
  have hcount := blocker_count_le_pairs hdis hline hij _ hmn
  have hbudget := row_pairs_budget (W n) (F n) (t * n) hcn
  have hreal : (blockerTripleCount (A n) (Z n) (B n) : ℝ) ≤ (l : ℝ) * (t * n * ((W n).card : ℝ)) :=
    (show (blockerTripleCount (A n) (Z n) (B n) : ℝ) ≤ (l : ℝ) * (row_pairs (W n) (F n)).card by
      exact_mod_cast hcount).trans (mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _))
  change (blockerTripleCount (A n) (Z n) (B n) : ℝ) / (n : ℝ)^2 ≤
    (l : ℝ) * t * (((W n).card : ℝ) / n)
  by_cases hn : n = 0
  · simp [hn]
  · calc
      _ ≤ ((l : ℝ) * (t * n * ((W n).card : ℝ))) / (n : ℝ)^2 :=
        div_le_div_of_nonneg_right hreal (sq_nonneg _)
      _ = _ := by field_simp [Nat.cast_ne_zero.mpr hn, pow_two]; ring

/-- When each blocker has at most `t*n` candidate left endpoints, the
limiting triple mass is bounded by the blocker mass times `l*t`. -/
theorem triMass_fiber {U : Ultrafilter ℕ} {A Z B : Clouds} {l : ℕ} (ht : Triad U l A Z B)
    {F : ℕ → Point → Cloud} {t : ℝ}
    (hcard : ∀ᶠ n in (U : Filter ℕ), ∀ z ∈ Z n, ((F n z).card : ℝ) ≤ t*n)
    (hmap : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ Z n, ∀ q ∈ B n,
      z ∈ openSegment ℝ p q → p ∈ F n z) : triMass U A Z B ≤ l * t * mass U Z := by
  apply triMass_fiber_of_pairs ht ht.hb (i := 2) (j := 0) (by decide) hcard
  filter_upwards [hmap] with n hn p hp z hz q hq hs
  exact mem_row_pairs hz (hn p hp z hz q hq hs)

/-- The same pair bound with the candidate blocker list assigned to each
left endpoint. -/
theorem triMass_fiber_left {U : Ultrafilter ℕ} {A Z B : Clouds} {l : ℕ} (ht : Triad U l A Z B)
    {F : ℕ → Point → Cloud} {t : ℝ}
    (hcard : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ((F n p).card : ℝ) ≤ t*n)
    (hmap : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ Z n, ∀ q ∈ B n,
      z ∈ openSegment ℝ p q → z ∈ F n p) : triMass U A Z B ≤ l * t * mass U A := by
  apply triMass_fiber_of_pairs ht ht.ha (i := 0) (j := 2) (by decide) hcard
  filter_upwards [hmap] with n hn p hp z hz q hq hs
  exact mem_row_pairs hp (hn p hp z hz q hq hs)

private noncomputable def star (A B : Cloud) (z : Point) : Cloud := by
  classical
  exact A.filter (fun p => ∃ q ∈ B, z ∈ openSegment ℝ p q)

private theorem mem_star {A B : Cloud} {z p : Point} :
    p ∈ star A B z ↔ p ∈ A ∧ ∃ q ∈ B, z ∈ openSegment ℝ p q := by
  classical
  simp only [star, Finset.mem_filter]

private theorem count_single_blocker {A Z B : Cloud} {l : ℕ} (hdis : Disjoint A B)
    (hline : ¬ BigLine (A ∪ Z ∪ B) l) {z : Point} (hz : z ∈ Z) :
    blockerTripleCount A {z} B ≤ l * (star A B z).card := by
  have hline' : ¬ BigLine (A ∪ {z} ∪ B) l := by
    rintro ⟨a, b, c, P, hab, hsub, hcard, hP⟩
    exact hline ⟨a, b, c, P, hab,
      hsub.trans (Finset.union_subset_union (Finset.union_subset_union Finset.Subset.rfl
        (Finset.singleton_subset_iff.mpr hz)) Finset.Subset.rfl), hcard, hP⟩
  have hbound := blocker_count_le_pairs hdis hline' (i := 0) (j := 2) (by decide)
    (star A B z ×ˢ ({z} : Cloud)) (fun p hp s hs q hq hseg => by
      have hsz := Finset.mem_singleton.mp hs
      subst s
      change (p, z) ∈ star A B z ×ˢ ({z} : Cloud)
      exact Finset.mem_product.mpr ⟨mem_star.mpr ⟨hp, q, hq, hseg⟩, Finset.mem_singleton_self _⟩)
  simpa only [Finset.card_product, Finset.card_singleton, mul_one] using hbound

private theorem sum_single_blockers (A Z B : Cloud) :
    blockerTripleCount A Z B = ∑ z ∈ Z, blockerTripleCount A {z} B := by
  classical
  unfold blockerTripleCount
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : PointTriple => t.2.1)
    (t := Z) (fun _ h => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2).1)]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨hp, _, hq⟩, hseg⟩, h⟩
    exact ⟨⟨hp, h, hq⟩, hseg⟩
  · rintro ⟨⟨hp, h, hq⟩, hseg⟩
    exact ⟨⟨⟨hp, h.symm ▸ hz, hq⟩, hseg⟩, h⟩

/-- Quadratically many triples leave a blocker incident to a large
subcloud of left endpoints. -/
theorem dense_star {U : Ultrafilter ℕ} {A Z B : Clouds} {l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (ht : Triad U l A Z B) (hd : DenseTriples U A Z B) :
    ∃ (z : ℕ → Point) (D : Clouds), (∀ᶠ n in (U : Filter ℕ), z n ∈ Z n) ∧
      Large U D ∧ Subcloud U D A ∧ ∀ᶠ n in (U : Filter ℕ),
        ∀ p ∈ D n, ∃ q ∈ B n, z n ∈ openSegment ℝ p q := by
  classical
  obtain ⟨c, hc⟩ := hd
  obtain ⟨K, hK⟩ := ht.hb
  let L := c * K * l
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := (eventually_ge_atTop 1).filter_mono hU
  let Good (n : ℕ) (z : Point) := z ∈ Z n ∧ n ≤ L * (star (A n) (B n) z).card
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ z, Good n z := by
    filter_upwards [hc, hK, ht.dis, ht.line, hnpos] with n hcn hKn hdis hline hn
    have hZne : (Z n).Nonempty := by
      by_contra h
      have hZ := Finset.not_nonempty_iff_eq_empty.mp h
      have hzero : blockerTripleCount (A n) (Z n) (B n) = 0 := by
        rw [hZ]
        simp [blockerTripleCount]
      rw [hzero, Nat.mul_zero] at hcn
      exact (not_le_of_gt (pow_pos hn 2)) hcn
    obtain ⟨z, hz, hzmax⟩ := (Z n).exists_max_image (fun z => blockerTripleCount (A n) {z} (B n)) hZne
    have hcount : blockerTripleCount (A n) (Z n) (B n) ≤
        (Z n).card * (l * (star (A n) (B n) z).card) := calc
      _ = ∑ p ∈ Z n, blockerTripleCount (A n) {p} (B n) := sum_single_blockers _ _ _
      _ ≤ ∑ _p ∈ Z n, l * (star (A n) (B n) z).card := Finset.sum_le_sum
        (fun p hp => (hzmax p hp).trans (count_single_blocker hdis hline hz))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    refine ⟨z, hz, Nat.le_of_mul_le_mul_right ?_ hn⟩
    calc
      n * n = n^2 := (pow_two _).symm
      _ ≤ c * blockerTripleCount (A n) (Z n) (B n) := hcn
      _ ≤ c * ((Z n).card * (l * (star (A n) (B n) z).card)) := Nat.mul_le_mul_left _ hcount
      _ ≤ c * ((K * n) * (l * (star (A n) (B n) z).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hKn)
      _ = _ := by unfold L; ring
  let z (n : ℕ) : Point := if hz : ∃ q, Good n q then Classical.choose hz else 0
  have hgood : ∀ᶠ n in (U : Filter ℕ), Good n (z n) := hex.mono (fun _ hn => by
    simpa only [z, dif_pos hn] using Classical.choose_spec hn)
  let D (n : ℕ) : Cloud := star (A n) (B n) (z n)
  exact ⟨z, D, hgood.mono (fun _ hn => hn.1), ⟨L, hgood.mono (fun _ hn => hn.2)⟩,
    Eventually.of_forall (fun _ _ hp => (mem_star.mp hp).1),
    Eventually.of_forall (fun _ _ hp => (mem_star.mp hp).2)⟩

end BLBC
