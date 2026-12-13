import BLBC.Dispersion
import BLBC.PairCost
import BLBC.CrossMass

noncomputable section

open Filter Finset Topology

namespace BLBC

private theorem fixed_blocker_neighbors {P D W : Cloud} {l : ℕ} {z : Point} {q : Point → Point}
    (hline : ¬ BigLine P l) (hcol : ∀ p ∈ D, CollinearTripleIn P (p, q p, z)) :
    (D.filter (fun p => q p ∈ W)).card ≤ l * W.card := by
  let E := D.filter (fun p => q p ∈ W)
  let T := E.image (fun p => ((p, q p, z) : PointTriple))
  have ht : T.card = E.card :=
    card_image_of_injective _ (fun _ _ he => congrArg (fun t : PointTriple => t.1) he)
  have hT (t : PointTriple) (hm : t ∈ T) : CollinearTripleIn P t := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hm
    exact hcol p (mem_filter.mp hp).1
  have h := pair_maps_to_bound hline hT (i := 2) (j := 1) (by decide) (({z} : Cloud) ×ˢ W)
    (fun t ht => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      exact mem_product.mpr ⟨mem_singleton_self _, (mem_filter.mp hp).2⟩)
  simpa only [ht, card_product, card_singleton, one_mul] using h

private theorem separated_ratios {x y z σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hz : 0 ≤ z)
    (hl : min x y ≤ z) (hr : z ≤ max x y)
    (hx : ¬ (σ * z ≤ x ∧ x ≤ z / σ)) (hy : ¬ (σ * z ≤ y ∧ y ≤ z / σ)) :
    min x y ≤ σ * z ∧ z ≤ σ * max x y := by
  have hlo : σ * z ≤ z := mul_le_of_le_one_left hz hσ₁
  have hup : z ≤ z / σ := (le_div_iff₀ hσ).mpr (by simpa only [mul_comm] using hlo)
  constructor
  · apply le_of_not_gt
    intro h
    have hb : σ * z ≤ min x y ∧ min x y ≤ z / σ := ⟨h.le, hl.trans hup⟩
    rcases min_choice x y with he | he <;> rw [he] at hb
    · exact hx hb
    · exact hy hb
  · apply le_of_not_gt
    intro h
    have hb : σ * z ≤ max x y ∧ max x y ≤ z / σ :=
      ⟨hlo.trans hr, (lt_div_iff₀ hσ).mpr (by simpa only [mul_comm] using h) |>.le⟩
    rcases max_choice x y with he | he <;> rw [he] at hb
    · exact hx hb
    · exact hy hb

private theorem thin_star {U : Ultrafilter ℕ} {k l : ℕ} {P A Z B : Clouds} {X : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : SpreadCloud U k l P X) (ht : Triad U l A Z B)
    (ha : Subcloud U A P) (hz : Subcloud U Z P) (hb : Subcloud U B P)
    (hd : DenseTriples U A Z B) :
    ∃ (z : ℕ → Point) (D : Clouds) (q : ℕ → Point → Point),
      (∀ᶠ n in (U : Filter ℕ), z n ∈ Z n) ∧ Large U D ∧ Subcloud U D A ∧
      (∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, q n p ∈ B n ∧ z n ∈ openSegment ℝ p (q n p)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n,
        min (X n p) (X n (q n p)) ≤ ε * X n (z n) ∧
        X n (z n) ≤ ε * max (X n p) (X n (q n p)) := by
  classical
  obtain ⟨z, D, hzD, hDL, hDA, hstar⟩ := dense_star hU ht hd
  let q (n : ℕ) (p : Point) : Point :=
    Classical.epsilon (fun q => q ∈ B n ∧ z n ∈ openSegment ℝ p q)
  have hq : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, q n p ∈ B n ∧ z n ∈ openSegment ℝ p (q n p) :=
    hstar.mono (fun n h p hp => Classical.epsilon_spec (h p hp))
  obtain ⟨c, hc⟩ := hDL
  let L := 2 * (c + 1)
  let μ := 1 / ((L : ℝ) * ((l + 1 : ℕ) : ℝ))
  have hL : 0 < L := by dsimp [L]; omega
  have hμ : 0 < μ := one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr (Nat.succ_pos l)))
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := one_div_pos.mpr (by positivity)
  have hr₁ (j : ℕ) : r j ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp [r])
  let keep (n j : ℕ) : Cloud := (D n).filter (fun p =>
    min (X n p) (X n (q n p)) ≤ r j * X n (z n) ∧
    X n (z n) ≤ r j * max (X n p) (X n (q n p)))
  have htest (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), n ≤ L * (keep n j).card := by
    have hspr := hp.spread (1 / (r j) ^ (2 : ℕ)) μ (one_div_pos.mpr (pow_pos (hr j) 2)) hμ
    filter_upwards [hspr, hc, hzD, hq, hDA, ha, hz, hb, hp.bad, hp.aff, hp.pos, ht.dis]
      with n hs hn hzn hqn hdn han hzP hbP hbn hX hpPos hdis
    let W := (P n).filter (fun p => r j * X n (z n) ≤ X n p ∧ X n p ≤ X n (z n) / r j)
    let badQ := (D n).filter (fun p => q n p ∈ W)
    have hzmem := hzP hzn
    have hzpos := hpPos _ hzmem
    have hW : (W.card : ℝ) ≤ μ * n := by
      have heq : (1 / (r j) ^ (2 : ℕ)) * (r j * X n (z n)) = X n (z n) / r j := by
        field_simp [(hr j).ne', pow_two]
        ring
      simpa only [heq] using hs (r j * X n (z n)) (mul_pos (hr j) hzpos)
    have hcol (p : Point) (hm : p ∈ D n) : CollinearTripleIn (P n) (p, q n p, z n) := by
      have ⟨hqB, hseg⟩ := hqn p hm
      have hpA := hdn hm
      have hne : p ≠ q n p := fun he => disjoint_left.mp hdis hpA (he.symm ▸ hqB)
      exact collinearTripleIn_of_blocker (han hpA) (hbP hqB) hzmem hne hseg
    have hBadQ : badQ.card ≤ l * W.card := fixed_blocker_neighbors hbn.1 hcol
    have hcover : D n ⊆ keep n j ∪ (W ∪ badQ) := by
      intro p hpD
      by_cases hpW : p ∈ W
      · exact mem_union_right _ (mem_union_left _ hpW)
      by_cases hqW : q n p ∈ W
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hpD, hqW⟩))
      have hbet := coord_between hX (hqn p hpD).2
      have hb₁ : ¬ (r j * X n (z n) ≤ X n p ∧ X n p ≤ X n (z n) / r j) :=
        fun h => hpW (mem_filter.mpr ⟨han (hdn hpD), h⟩)
      have hb₂ : ¬ (r j * X n (z n) ≤ X n (q n p) ∧ X n (q n p) ≤ X n (z n) / r j) :=
        fun h => hqW (mem_filter.mpr ⟨hbP (hqn p hpD).1, h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hpD,
        separated_ratios (hr j) (hr₁ j) hzpos.le hbet.1 hbet.2 hb₁ hb₂⟩)
    have hDcount : (D n).card ≤ (keep n j).card + (l + 1) * W.card := calc
      _ ≤ (keep n j ∪ (W ∪ badQ)).card := card_le_card hcover
      _ ≤ (keep n j).card + (W ∪ badQ).card := card_union_le _ _
      _ ≤ (keep n j).card + (W.card + l * W.card) :=
        Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left hBadQ _)) _
      _ = _ := by ring
    have hScale : L * ((l + 1) * W.card) ≤ n := by
      have hreal : ((L : ℝ) * ((l + 1 : ℕ) : ℝ)) * (W.card : ℝ) ≤ n := calc
        _ ≤ ((L : ℝ) * ((l + 1 : ℕ) : ℝ)) * (μ * n) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
        _ = _ := by
          dsimp only [μ]
          field_simp [show (L : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hL.ne']
      exact_mod_cast (by simpa only [mul_assoc] using hreal : (L : ℝ) * (((l + 1 : ℕ) : ℝ) * W.card) ≤ n)
    have hupper := Nat.mul_le_mul_left L hDcount
    rw [Nat.mul_add] at hupper
    have hlower : n + n ≤ L * (D n).card := by
      have h' := hn.trans (Nat.mul_le_mul_right (D n).card (Nat.le_succ c))
      change n ≤ (c + 1) * (D n).card at h'
      dsimp only [L]
      rw [Nat.mul_assoc, two_mul]
      exact Nat.add_le_add h' h'
    omega
  obtain ⟨s, hs, hdiag⟩ := slow_index hU htest
  let E : Clouds := fun n => keep n (s n)
  have hED : Subcloud U E D := Eventually.of_forall (fun _ => filter_subset _ _)
  refine ⟨z, E, q, hzD, ⟨L, hdiag⟩, hED.trans hDA,
    (hq.and hED).mono (fun _ h p hp => h.1 p (h.2 hp)), ?_⟩
  intro ε hε
  have hsmall : Tendsto (fun n => r (s n)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs
  filter_upwards [hsmall.eventually_lt_const hε, hED, hDA, ha, hz, hzD, hp.pos]
    with n hne hEn hDn hAn hZn hzn hnpos
  intro p hpE
  have hratio := (mem_filter.mp hpE).2
  have hpD := hEn hpE
  exact ⟨hratio.1.trans (mul_le_mul_of_nonneg_right hne.le (hnpos _ (hZn hzn)).le),
    hratio.2.trans (mul_le_mul_of_nonneg_right hne.le
      ((hnpos _ (hAn (hDn hpD))).le.trans (le_max_left _ _)))⟩

/-- A large set of left endpoints shares a blocker and has vanishing
consecutive height ratios along the chosen triples. -/
theorem thin_ratios {U : Ultrafilter ℕ} {k l : ℕ} {P A Z B : Clouds} {X : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : SpreadCloud U k l P X) (ht : Triad U l A Z B)
    (ha : Subcloud U A P) (hz : Subcloud U Z P) (hb : Subcloud U B P)
    (hord : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ q ∈ B n, X n p < X n q)
    (hd : DenseTriples U A Z B) :
    ∃ (z : ℕ → Point) (D : Clouds) (q : ℕ → Point → Point),
      (∀ᶠ n in (U : Filter ℕ), z n ∈ Z n) ∧ Large U D ∧ Subcloud U D A ∧
      (∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, q n p ∈ B n ∧ z n ∈ openSegment ℝ p (q n p)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n,
        X n p ≤ ε * X n (z n) ∧ X n (z n) ≤ ε * X n (q n p) := by
  obtain ⟨z, D, q, hz, hD, hDA, hq, hratio⟩ := thin_star hU hp ht ha hz hb hd
  refine ⟨z, D, q, hz, hD, hDA, hq, ?_⟩
  intro ε he
  filter_upwards [hratio ε he, hord, hDA, hq] with n hn hord hD hq
  intro p hp
  have hle := (hord p (hD hp) (q n p) (hq p hp).1).le
  simpa only [min_eq_left hle, max_eq_right hle] using hn p hp

/-- The same thinning can instead retain a large set of right endpoints. -/
theorem thin_ratios_right {U : Ultrafilter ℕ} {k l : ℕ} {P A Z B : Clouds} {X : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : SpreadCloud U k l P X) (ht : Triad U l A Z B)
    (ha : Subcloud U A P) (hz : Subcloud U Z P) (hb : Subcloud U B P)
    (hord : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ q ∈ B n, X n p < X n q)
    (hd : DenseTriples U A Z B) :
    ∃ (z : ℕ → Point) (D : Clouds) (p : ℕ → Point → Point),
      (∀ᶠ n in (U : Filter ℕ), z n ∈ Z n) ∧ Large U D ∧ Subcloud U D B ∧
      (∀ᶠ n in (U : Filter ℕ), ∀ q ∈ D n, p n q ∈ A n ∧ z n ∈ openSegment ℝ (p n q) q) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ q ∈ D n,
        X n (p n q) ≤ ε * X n (z n) ∧ X n (z n) ≤ ε * X n q := by
  have ht' : Triad U l B Z A := by
    refine ⟨ht.hc, ht.hb, ht.ha, ht.dis.mono (fun _ h => h.symm), ?_⟩
    exact ht.line.mono (fun n h => by simpa only [union_assoc, union_left_comm, union_comm] using h)
  have hd' : DenseTriples U B Z A := by
    apply (triMass_pos_iff hU ht').mp
    rw [triMass_swap U B Z A]
    exact (triMass_pos_iff hU ht).mpr hd
  obtain ⟨z, D, p, hz, hD, hDB, hp', hratio⟩ := thin_star hU hp ht' hb hz ha hd'
  have hp'' : ∀ᶠ n in (U : Filter ℕ), ∀ q ∈ D n, p n q ∈ A n ∧ z n ∈ openSegment ℝ (p n q) q :=
    hp'.mono (fun n hn q hq => ⟨(hn q hq).1, by rw [openSegment_symm]; exact (hn q hq).2⟩)
  refine ⟨z, D, p, hz, hD, hDB, hp'', ?_⟩
  intro ε he
  filter_upwards [hratio ε he, hord, hDB, hp''] with n hn hord hD hp
  intro q hq
  have hle := (hord (p n q) (hp q hq).1 q (hD hq)).le
  simpa only [min_eq_right hle, max_eq_left hle] using hn q hq

end BLBC

