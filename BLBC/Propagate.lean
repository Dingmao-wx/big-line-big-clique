import BLBC.Before
import BLBC.SpreadBand
import BLBC.ExtremeSlice

noncomputable section

open Filter Finset Topology

namespace BLBC

private theorem bounded_union_mass {U : Ultrafilter ℕ} {A B : Clouds}
    (hA : BoundedSize U A) (hB : BoundedSize U B) :
    mass U (fun n => A n ∪ B n) ≤ mass U A + mass U B := by
  apply le_of_tendsto_of_tendsto (mass_tendsto (hA.union hB))
    ((mass_tendsto hA).add (mass_tendsto hB))
  apply Eventually.of_forall
  intro n
  change ((A n ∪ B n).card : ℝ) / n ≤ ((A n).card : ℝ) / n + ((B n).card : ℝ) / n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le (A n) (B n))
    (Nat.cast_nonneg _)

private theorem small_open_closed_band {U : Ultrafilter ℕ} {P : Clouds} {Y : Heights}
    (hp : BoundedSize U P) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧
      mass U (fun n => (P n).filter (fun p => s < Y n p ∧ Y n p ≤ t)) ≤ ε := by
  classical
  let below (r : ℝ) : Clouds := fun n => (P n).filter (fun p => Y n p ≤ r)
  have hsub (r : ℝ) : Subcloud U (below r) P := Eventually.of_forall fun _ => filter_subset _ _
  let values := {v : ℝ | ∃ r : ℝ, a ≤ r ∧ r < b ∧ v = mass U (below r)}
  have hne : values.Nonempty := ⟨mass U (below a), a, le_rfl, hab, rfl⟩
  have hbd : BddAbove values := by
    refine ⟨mass U P, ?_⟩
    rintro _ ⟨r, _, _, rfl⟩
    exact mass_mono (hsub r) hp
  obtain ⟨_, ⟨s, has, hsb, rfl⟩, hs⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup values) hε)
  let t := (s + b) / 2
  have hst : s < t := by dsimp only [t]; linarith only [hsb]
  have htb : t < b := by dsimp only [t]; linarith only [hsb]
  have htop : mass U (below t) ≤ sSup values :=
    le_csSup hbd ⟨t, has.trans hst.le, htb, rfl⟩
  have hbsub : Subcloud U (below s) (below t) :=
    Eventually.of_forall fun _ p hp' =>
      mem_filter.mpr ⟨(mem_filter.mp hp').1, (mem_filter.mp hp').2.trans hst.le⟩
  have heq : (fun n => (P n).filter (fun p => s < Y n p ∧ Y n p ≤ t)) =
      fun n => below t n \ below s n := by
    funext n
    ext p
    simp only [below, mem_filter, mem_sdiff, not_and, not_le]
    tauto
  refine ⟨s, t, has, hst, htb.le, ?_⟩
  rw [heq, mass_sdiff (hp.mono (hsub t)) hbsub]
  linarith only [hs, htop]

private theorem bounded_height_interpolation {X Y : Point → ℝ}
    (hx : AffCoord X) (hy : AffCoord Y) {p z q : Point}
    (hs : z ∈ openSegment ℝ p q) (hxp : 0 ≤ X p) (hxq : 0 < X q)
    {r s M : ℝ} (hm : 0 ≤ M) (hr : X z ≤ r * X q)
    (hys : Y p ≤ s) (hyP : -M ≤ Y p) (hyQ : Y q ≤ M) :
    Y z ≤ s + 2 * M * r := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
  rw [hx _ _ _ _ hab] at hr
  have hb' : b ≤ r := le_of_mul_le_mul_right
    ((le_add_of_nonneg_left (mul_nonneg ha.le hxp)).trans hr) hxq
  rw [hy _ _ _ _ hab]
  have h₁ := mul_le_mul_of_nonneg_left (show Y q - Y p ≤ 2 * M by linarith only [hyP, hyQ]) hb.le
  have h₂ := mul_le_mul_of_nonneg_right hb' (show 0 ≤ 2 * M by positivity)
  have h₃ := congrArg (fun x => x * Y p) hab
  dsimp only at h₃
  nlinarith only [hys, h₁, h₂, h₃]

/-- A large cloud low in height before a rank window forces the window to
retain a definite fraction of points below any higher threshold. -/
theorem propagate {U : Ultrafilter ℕ} {P : Clouds} {X Y : Heights} {k l N : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (h : SpreadCloud U (k + 1) l P X)
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n))
    (hbd : ∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, |Y n p| ≤ M)
    {a b : ℝ} (hab : a < b) {u v : ℕ → ℝ} {W : Clouds}
    (hw : ∀ᶠ n in (U : Filter ℕ), W n = (P n).filter fun p => u n ≤ X n p ∧ X n p ≤ v n)
    (hleft : Large U (fun n => (P n).filter fun p => X n p < u n ∧ Y n p ≤ a)) :
    mass U W ≤ (2 * (N : ℝ) * (l : ℝ)) * mass U (fun n => (W n).filter (fun p => Y n p ≤ b)) := by
  classical
  let E : Clouds := fun n => (W n).filter (fun p => Y n p ≤ b)
  have hWclosed : ∀ᶠ n in (U : Filter ℕ), ClosedIn (W n) (P n) := by
    filter_upwards [hw, h.aff] with n hn hx
    rw [hn]
    exact slab_closed (P n) hx (u n) (v n)
  have hWP : Subcloud U W P := hWclosed.mono fun _ hn => hn.sub
  have hEP : Subcloud U E P := (show Subcloud U E W from
    Eventually.of_forall fun _ => filter_subset _ _).trans hWP
  have hNE : 0 < (N : ℝ) := by exact_mod_cast hN
  have hLE : 0 < (l : ℝ) := by exact_mod_cast hl
  let C : ℝ := (N : ℝ) * (l : ℝ)
  have hC : 0 < C := mul_pos hNE hLE
  change mass U W ≤ (2 * (N : ℝ) * (l : ℝ)) * mass U E
  by_cases hW : 0 < mass U W
  · let ε := mass U W / (8 * C)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    obtain ⟨s, t, has, hst, htb, hSbound⟩ := small_open_closed_band h.bound hab hε (Y := Y)
    let S : Clouds := fun n => (P n).filter (fun p => s < Y n p ∧ Y n p ≤ t)
    have hSP : Subcloud U S P := Eventually.of_forall fun _ => filter_subset _ _
    let A : Clouds := fun n => (P n).filter (fun p => X n p < u n ∧ Y n p ≤ s)
    have hAP : Subcloud U A P := Eventually.of_forall fun _ => filter_subset _ _
    have hAlarge : Large U A := hleft.mono (Eventually.of_forall fun _ p hp => by
      obtain ⟨hpP, hpx, hpy⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpP, hpx, hpy.trans has⟩)
    have hApos : 0 < mass U A := (mass_pos_iff hU (h.bound.mono hAP)).mpr hAlarge
    let ρ := min ε (mass U A / 2)
    have hρ : 0 < ρ := lt_min hε (half_pos hApos)
    have hρA : ρ < mass U A := (min_le_right _ _).trans_lt (half_lt_self hApos)
    obtain ⟨D, hDmass, hDinfo⟩ := high_slice hU (h.bound.mono hAP) h.aff hρ hρA
    have hDA : Subcloud U D A := hDinfo.mono fun _ hn => hn.1.sub
    have hDP : Subcloud U D P := hDA.trans hAP
    have hDpos : 0 < mass U D := hDmass ▸ hρ
    have hDE : mass U D ≤ ε := hDmass ▸ min_le_left _ _
    have horder : Earlier U D W X := by
      filter_upwards [hDA, hw] with n hn hwn
      intro p hp q hq
      have hpx := (mem_filter.mp (hn hp)).2.1
      have hqx := (mem_filter.mp (hwn ▸ hq)).2.1
      exact hpx.trans_le hqx
    have hBase : Triad U l D P W := ambient_triad h.bound (h.bad.mono fun _ hn => hn.1)
      hDP (sub_refl U P) hWP horder.disjoint
    have hCross := cross_mass hU hN ih h.bound h.bad hDP hWclosed horder.disjoint
    let High : Clouds := fun n => (P n).filter (fun p => t < Y n p)
    have hHP : Subcloud U High P := Eventually.of_forall fun _ => filter_subset _ _
    have hTriHigh := hBase.mono (sub_refl U D) hHP (sub_refl U W)
    have hHighZero : triMass U D High W = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (triMass_nonneg hTriHigh)
      intro hpos
      obtain ⟨z, F, q, hz, hF, hFD, hseg, hrat⟩ :=
        thin_ratios hU h hTriHigh hDP hHP hWP horder ((triMass_pos_iff hU hTriHigh).mp hpos)
      obtain ⟨M, hM⟩ := hbd
      let B := max M 1
      have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
      let r := (t - s) / (4 * B)
      have hr : 0 < r := div_pos (sub_pos.mpr hst) (by positivity)
      have hre : 2 * B * r = (t - s) / 2 := by
        dsimp only [r]
        field_simp [hB.ne']
        ring
      have hFalse : ∀ᶠ n in (U : Filter ℕ), False := by
        filter_upwards [hz, hFD, hseg, hrat r hr, hF.card_ge hU 1, hDA, hWP, h.pos, h.aff, hy, hM]
          with n hzn hfDn hsegn hratn hFn hDAn hWPn hposn hXn hYn hMn
        obtain ⟨p, hp⟩ := card_pos.mp hFn
        obtain ⟨hqW, hseq⟩ := hsegn p hp
        have hpA := hDAn (hfDn hp)
        have hpP := (mem_filter.mp hpA).1
        have hqP := hWPn hqW
        have hps := (mem_filter.mp hpA).2.2
        have hpB := (hMn p hpP).trans (le_max_left M 1)
        have hqB := (hMn (q n p) hqP).trans (le_max_left M 1)
        have hup := bounded_height_interpolation hXn hYn hseq (hposn p hpP).le
          (hposn (q n p) hqP) hB.le (hratn p hp).2 hps (abs_le.mp hpB).1 (abs_le.mp hqB).2
        have htoo : t < Y n (z n) := (mem_filter.mp hzn).2
        linarith only [hup, hre, htoo, hst]
      obtain ⟨_, hfalse⟩ := hFalse.exists
      exact hfalse
    let Low : Clouds := fun n => D n ∪ E n ∪ S n
    have hLowP : Subcloud U Low P := by
      filter_upwards [hDP, hEP, hSP] with n hDn hEn hSn
      exact union_subset (union_subset hDn hEn) hSn
    have hcover : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, ∀ z ∈ P n, ∀ q ∈ W n,
        z ∈ openSegment ℝ p q → (p ∈ D n ∧ z ∈ Low n ∧ q ∈ W n) ∨
          (p ∈ D n ∧ z ∈ High n ∧ q ∈ W n) := by
      filter_upwards [hDinfo, hw, horder, h.aff] with n hDn hwn horn hXn
      intro p hp z hz q hq hseg
      by_cases hzt : t < Y n z
      · exact Or.inr ⟨hp, mem_filter.mpr ⟨hz, hzt⟩, hq⟩
      · left
        refine ⟨hp, ?_, hq⟩
        by_cases hzs : s < Y n z
        · exact mem_union_right _ (mem_filter.mpr ⟨hz, hzs, le_of_not_gt hzt⟩)
        · obtain ⟨hpz, hzq⟩ := coord_strict hXn hseg (horn p hp q hq)
          by_cases huz : u n ≤ X n z
          · have hvq := (mem_filter.mp (hwn ▸ hq)).2.2
            have hzW : z ∈ W n := hwn.symm ▸ mem_filter.mpr ⟨hz, huz, hzq.le.trans hvq⟩
            have hzE : z ∈ E n := mem_filter.mpr ⟨hzW, (le_of_not_gt hzs).trans (hst.le.trans htb)⟩
            exact mem_union_left _ (mem_union_right _ hzE)
          · have hzA : z ∈ A n := mem_filter.mpr ⟨hz, lt_of_not_ge huz, le_of_not_gt hzs⟩
            exact mem_union_left _ (mem_union_left _ (hDn.2 p hp z hzA hpz))
    have hTriSplit := divide_triMass hBase (sub_refl U D) hLowP (sub_refl U W)
      (sub_refl U D) hHP (sub_refl U W) hcover
    rw [hHighZero, add_zero] at hTriSplit
    have hLowTriples := (triMass_pairs (hBase.mono (sub_refl U D) hLowP (sub_refl U W))).1
    have hBudget : mass U W ≤ C * mass U Low := by
      apply le_of_mul_le_mul_left _ hDpos
      calc
        _ ≤ (N : ℝ) * triMass U D P W := hCross
        _ ≤ (N : ℝ) * triMass U D Low W := mul_le_mul_of_nonneg_left hTriSplit hNE.le
        _ ≤ (N : ℝ) * ((l : ℝ) * mass U D * mass U Low) := mul_le_mul_of_nonneg_left hLowTriples hNE.le
        _ = _ := by dsimp only [C]; ring
    have hLowMass : mass U Low ≤ mass U E + 2 * ε := by
      have hDbd := h.bound.mono hDP
      have hEbd := h.bound.mono hEP
      have hL₁ := bounded_union_mass hDbd hEbd
      have hL₂ := bounded_union_mass (hDbd.union hEbd) (h.bound.mono hSP)
      change mass U Low ≤ mass U E + 2 * ε
      change mass U Low ≤ _ at hL₂
      change mass U S ≤ ε at hSbound
      linarith only [hL₁, hL₂, hDE, hSbound]
    have hFinal := hBudget.trans (mul_le_mul_of_nonneg_left hLowMass hC.le)
    have hcost : C * ε = mass U W / 8 := by
      dsimp only [ε]
      field_simp [hC.ne']
      ring
    have hfinal : mass U W ≤ 2 * C * mass U E := by
      nlinarith only [hFinal, hcost, hW]
    simpa only [C, mul_assoc] using hfinal
  · exact (le_of_not_gt hW).trans (mul_nonneg (by positivity) (mass_nonneg (h.bound.mono hEP)))

end BLBC
