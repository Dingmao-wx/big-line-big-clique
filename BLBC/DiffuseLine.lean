import BLBC.LineCollision
import BLBC.AboveSlice
import BLBC.Divide

noncomputable section

open Filter Finset Topology

namespace BLBC

/-- If a large cloud is diffuse in the bounded coordinate and clusters at height
zero, any fixed positive distance from height zero carries zero ambient mass. -/
theorem diffuse_line {U : Ultrafilter ℕ} {P D : Clouds} {X f : Heights} {N k l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hp : BoundedSize U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k + 1) l)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ ∀ p ∈ P n, 0 < X n p ∧ X n p < 1)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) (hD : Subcloud U D P) (hlarge : Large U D)
    (hd : ¬ HasCluster U D X) (hcl : Clusters U D f 0) {β : ℝ} (hβ : 0 < β) :
    mass U (fun n => (P n).filter fun p => β ≤ |f n p|) = 0 := by
  classical
  have hlpos : 0 < (l : ℝ) := by exact_mod_cast hl
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hmassD : 0 < mass U D := (mass_pos_iff hU (hp.mono hD)).mpr hlarge
  let ε := mass U D / (2 * (N : ℝ) * (l : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have side_zero (g : Heights) (hg : ∀ᶠ n in (U : Filter ℕ), AffCoord (g n))
      (hgcl : Clusters U D g 0) :
      mass U (fun n => (P n).filter (fun p => β ≤ g n p)) = 0 := by
    have hsub : Subcloud U (fun n => (P n).filter (fun p => β ≤ g n p)) P :=
      Eventually.of_forall fun _ => filter_subset _ _
    refine le_antisymm (le_of_not_gt ?_) (mass_nonneg (hp.mono hsub))
    intro hpos
    obtain ⟨d, δ, Q, S, hdlim, hdpos, hδ, hslice, hQmass, hSmass⟩ :=
      above_slice hU hp hg hβ hpos hε
    have hQclose : ∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n) :=
      hslice.mono fun _ hn => hn.1
    have hQP : Subcloud U Q P := hQclose.mono fun _ hn => hn.sub
    have hSP : Subcloud U S P := hslice.mono fun _ hn => hn.2.1
    have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (D n) (Q n) := by
      filter_upwards [hslice, hgcl (δ / 2) (half_pos hδ)] with n hsn hcn
      apply Finset.disjoint_left.mpr
      intro p hpD hpQ
      have hsmall : |g n p| ≤ δ / 2 := by simpa only [sub_zero] using hcn p hpD
      have hbig := hsn.2.2.1 p hpQ
      linarith only [hδ, hsmall, hbig, le_abs_self (g n p)]
    have hline : ∀ᶠ n in (U : Filter ℕ), ¬ BigLine (P n) l := hb.mono fun _ hn => hn.1
    have hbase : Triad U l D P Q := ambient_triad hp hline hD
      (Eventually.of_forall fun _ => Finset.Subset.rfl) hQP hdis
    have hcross := cross_mass hU hN ih hp hb hD hQclose hdis
    let vals (n : ℕ) := insert 0 ((D n).image fun p => |g n p|)
    let mx (n : ℕ) : ℝ := (vals n).max' ⟨0, mem_insert_self _ _⟩
    have hmxb (n : ℕ) (p : Point) (hpD : p ∈ D n) : |g n p| ≤ mx n :=
      (vals n).le_max' _ (mem_insert_of_mem (mem_image_of_mem _ hpD))
    have hmx (r : ℝ) (hr : 0 < r) : ∀ᶠ n in (U : Filter ℕ), mx n ≤ r := by
      filter_upwards [hgcl r hr] with n hn
      have hmem : mx n ∈ vals n := max'_mem _ _
      rcases mem_insert.mp hmem with hzero | hval
      · rw [hzero]
        exact hr.le
      · obtain ⟨p, hpD, he⟩ := mem_image.mp hval
        rw [← he]
        simpa only [sub_zero] using hn p hpD
    let Z : Clouds := fun n => (P n).filter fun p => |g n p| ≤ max (d n) (mx n)
    have hZP : Subcloud U Z P := Eventually.of_forall fun _ => filter_subset _ _
    have hZcl : Clusters U Z g 0 := by
      intro r hr
      filter_upwards [hdlim.eventually (gt_mem_nhds hr), hmx r hr] with n hdn hmn
      intro p hpZ
      simpa only [sub_zero] using (mem_filter.mp hpZ).2.trans (max_le hdn.le hmn)
    have hcov : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, ∀ z ∈ P n, ∀ q ∈ Q n,
        z ∈ openSegment ℝ p q → (p ∈ D n ∧ z ∈ S n ∧ q ∈ Q n) ∨ (p ∈ D n ∧ z ∈ Z n ∧ q ∈ Q n) := by
      filter_upwards [hslice, hg, hgcl (δ / 2) (half_pos hδ)] with n hsn hgn hcn
      intro p hpD z hz q hq hseg
      have hsmall : |g n p| ≤ δ / 2 := by simpa only [sub_zero] using hcn p hpD
      have hbig := hsn.2.2.1 q hq
      have hlt : g n p < g n q := by
        linarith only [hδ, hsmall, hbig, le_abs_self (g n p)]
      obtain ⟨hpz, hzq⟩ := coord_strict hgn hseg hlt
      by_cases hzd : d n < g n z
      · exact Or.inl ⟨hpD, hsn.2.2.2 z hz q hq hzd hzq, hq⟩
      · have hlo : -(max (d n) (mx n)) ≤ g n z := calc
          _ ≤ -(mx n) := neg_le_neg (le_max_right _ _)
          _ ≤ g n p := (neg_le_neg (hmxb n p hpD)).trans (neg_abs_le _)
          _ ≤ _ := hpz.le
        have hhi : g n z ≤ max (d n) (mx n) := (le_of_not_gt hzd).trans (le_max_left _ _)
        exact Or.inr ⟨hpD, mem_filter.mpr ⟨hz, abs_le.mpr ⟨hlo, hhi⟩⟩, hq⟩
    have hDD : Subcloud U D D := Eventually.of_forall fun _ => Finset.Subset.rfl
    have hQQ : Subcloud U Q Q := Eventually.of_forall fun _ => Finset.Subset.rfl
    have hsplit := divide_triMass hbase hDD hSP hQQ hDD hZP hQQ hcov
    have htriS := hbase.mono hDD hSP hQQ
    have htriZ := hbase.mono hDD hZP hQQ
    have hXX : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧
        (∀ p ∈ D n, 0 < X n p ∧ X n p < 1) ∧
        (∀ p ∈ Q n, 0 < X n p ∧ X n p < 1) ∧
        (∀ p ∈ Z n, 0 < X n p ∧ X n p < 1) := by
      filter_upwards [hx, hD, hQP, hZP] with n hn hdn hqn hzn
      exact ⟨hn.1, fun p hpD => hn.2 p (hdn hpD), fun p hpQ => hn.2 p (hqn hpQ),
        fun p hpZ => hn.2 p (hzn hpZ)⟩
    have hfar : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ Q n, δ ≤ |g n p| :=
      hslice.mono fun _ hn p hpQ => (hn.2.2.1 p hpQ).trans (le_abs_self _)
    have hZzero := line_collision hU htriZ hXX hg hd hgcl hZcl hδ hfar
    rw [hZzero, add_zero] at hsplit
    have hbudget := (triMass_pairs htriS).2.2
    have hmass : mass U D ≤ (N : ℝ) * (l : ℝ) * mass U S := by
      apply le_of_mul_le_mul_right _ hQmass
      calc
        _ ≤ (N : ℝ) * triMass U D P Q := hcross
        _ ≤ (N : ℝ) * triMass U D S Q := mul_le_mul_of_nonneg_left hsplit hNpos.le
        _ ≤ (N : ℝ) * ((l : ℝ) * mass U S * mass U Q) :=
          mul_le_mul_of_nonneg_left hbudget hNpos.le
        _ = _ := by ring
    have hbound := hmass.trans (mul_le_mul_of_nonneg_left hSmass (mul_nonneg hNpos.le hlpos.le))
    have hcalc : (N : ℝ) * (l : ℝ) * ε = mass U D / 2 := by
      dsimp only [ε]
      field_simp [hNpos.ne', hlpos.ne']
      ring
    rw [hcalc] at hbound
    linarith only [hbound, hmassD]
  let Pos : Clouds := fun n => (P n).filter (fun p => β ≤ f n p)
  let Neg : Clouds := fun n => (P n).filter (fun p => β ≤ -f n p)
  have hpos0 : mass U Pos = 0 := side_zero f hf hcl
  have hfneg : ∀ᶠ n in (U : Filter ℕ), AffCoord (fun p => -f n p) := by
    filter_upwards [hf] with n hn
    intro p q a b hab
    change -(f n (a • p + b • q)) = a * -(f n p) + b * -(f n q)
    rw [hn _ _ _ _ hab]
    ring
  have hclneg : Clusters U D (fun n p => -f n p) 0 := by
    intro r hr
    filter_upwards [hcl r hr] with n hn p hpD
    simpa only [sub_zero, abs_neg] using hn p hpD
  have hneg0 : mass U Neg = 0 := side_zero (fun n p => -f n p) hfneg hclneg
  have hpossub : Subcloud U Pos P := Eventually.of_forall fun _ => filter_subset _ _
  have hnegsub : Subcloud U Neg P := Eventually.of_forall fun _ => filter_subset _ _
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (Pos n) (Neg n) := by
    apply Eventually.of_forall
    intro n
    apply Finset.disjoint_left.mpr
    intro p hpP hpN
    linarith only [hβ, (mem_filter.mp hpP).2, (mem_filter.mp hpN).2]
  have he : (fun n => (P n).filter (fun p => β ≤ |f n p|)) = fun n => Pos n ∪ Neg n := by
    funext n
    ext p
    simp only [Pos, Neg, mem_filter, mem_union]
    constructor
    · rintro ⟨hp, h⟩
      by_cases hf' : 0 ≤ f n p
      · exact Or.inl ⟨hp, by rwa [abs_of_nonneg hf'] at h⟩
      · exact Or.inr ⟨hp, by rwa [abs_of_neg (lt_of_not_ge hf')] at h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, h.trans (le_abs_self _)⟩
      · exact ⟨hp, h.trans (neg_le_abs _)⟩
  rw [he, mass_add (hp.mono hpossub) (hp.mono hnegsub) hdis, hpos0, hneg0, add_zero]

end BLBC
