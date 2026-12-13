import BLBC.SpreadBand

open Filter Finset
namespace BLBC

noncomputable def absCut (A : Clouds) (Y : Heights) (d : ℕ → ℝ) : Clouds :=
  fun n => (A n).filter fun p => |Y n p| ≤ d n

theorem cut_closed {U : Ultrafilter ℕ} {P A : Clouds} {Y : Heights} (d : ℕ → ℝ)
    (ha : ∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (P n))
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n)) :
    ∀ᶠ n in (U : Filter ℕ), ClosedIn (absCut A Y d n) (P n) := by
  filter_upwards [ha,hy] with n hn hx
  refine ClosedIn.trans ⟨filter_subset _ _,?_⟩ hn
  intro p q z hp hq hz hs
  have h₁ := abs_le.mp (mem_filter.mp hp).2
  have h₂ := abs_le.mp (mem_filter.mp hq).2
  obtain ⟨hl,hh⟩ := coord_between hx hs
  exact mem_filter.mpr ⟨hz,abs_le.mpr ⟨(le_min h₁.1 h₂.1).trans hl,hh.trans (max_le h₁.2 h₂.2)⟩⟩

theorem flat_band {k l : ℕ} {U : Ultrafilter ℕ} {P D E : Clouds} {X Y : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hflat : Flat k l) (h : SpreadCloud U k l P X)
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n))
    (hd : Large U D) (he : Large U E) (hD : Subcloud U D P) (hE : Subcloud U E P)
    {d : ℕ → ℝ} (hband : ∀ᶠ n in (U : Filter ℕ), 0 < d n ∧
      ∀ p ∈ D n, Y n p ≤ d n ∧ d n ≤ 4*Y n p)
    (hop : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ E n, Y n p ≤ 0 ∧ |Y n p| ≤ d n) : False := by
  let S := absCut P Y d
  let W : Heights := fun n p => Y n p / d n
  have hw : ∀ᶠ n in (U : Filter ℕ), AffCoord (W n) := by
    filter_upwards [hy] with n hn p q a b hab
    dsimp only [W]
    rw [hn p q a b hab]
    ring
  have hse : Subcloud U E S := by
    filter_upwards [hE,hop] with n hn ho p hp using mem_filter.mpr ⟨hn hp,(ho p hp).2⟩
  have hs := h.restrict (he.mono hse) (cut_closed d (Eventually.of_forall fun n =>
    ClosedIn.refl (P n)) hy)
  apply hflat U S X W hU hs hw _ 0 (1/4) (by norm_num)
  · apply he.mono
    filter_upwards [hse,hop,hband] with n hn ho hb p hp
    exact mem_filter.mpr ⟨hn hp,div_nonpos_of_nonpos_of_nonneg (ho p hp).1 hb.1.le⟩
  · apply hd.mono
    filter_upwards [hD,hband] with n hn hb p hp
    have hl := hb.1
    obtain ⟨h₁,h₂⟩ := hb.2 p hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn hp,abs_le.mpr ⟨by linarith,h₁⟩⟩,
      (le_div_iff₀ hl).mpr (by linarith)⟩
  · refine ⟨1,?_⟩
    filter_upwards [hband] with n hn p hp
    dsimp only [W]
    rw [abs_div,abs_of_pos hn.1]
    exact (div_le_one hn.1).mpr (mem_filter.mp hp).2

theorem no_high_left {k l : ℕ} {U : Ultrafilter ℕ} {P L A B : Clouds} {X Y : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (ih : Threshold k l) (flat : Flat (k+1) l)
    (h : SpreadCloud U (k+1) l P X)
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n))
    (hl : Subcloud U L P) (hneg : Large U (fun n => (L n).filter fun p => Y n p < 0))
    (ha : ∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (P n))
    (hb : ∀ᶠ n in (U : Filter ℕ), ClosedIn (B n) (P n))
    (hla : Earlier U L A X) (hab : Earlier U A B X)
    {d : ℕ → ℝ} (hd : ∀ᶠ n in (U : Filter ℕ), 0 < d n)
    (hbig : Large U (fun n => (A n).filter fun p => d n ≤ Y n p))
    (hsmall : Large U (absCut B Y (fun n => 3*d n))) : False := by
  let A' : Clouds := fun n => (A n).filter fun p => d n ≤ Y n p
  let B' := absCut B Y (fun n => 3*d n)
  have h₁ : Subcloud U A' A := Eventually.of_forall fun _ => filter_subset _ _
  have h₂ : Subcloud U B' B := Eventually.of_forall fun _ => filter_subset _ _
  have h₃ : Subcloud U A P := ha.mono fun _ hn => hn.sub
  have hcomp : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A' n, 0 < Y n p ∧
      ∀ q ∈ B' n, |Y n q| ≤ 3*Y n p := by
    filter_upwards [hd] with n hn p hp
    have hle := (mem_filter.mp hp).2
    exact ⟨hn.trans_le hle,fun q hq => (mem_filter.mp hq).2.trans
      (mul_le_mul_of_nonneg_left hle (by norm_num))⟩
  obtain ⟨D,r,hD,hds,hband⟩ := spread_band hU ih h hy (h₁.trans h₃)
    (cut_closed _ hb hy) hbig hsmall (hab.sub h₁ h₂) hcomp
  let E : Clouds := fun n => (L n).filter fun p => Y n p < 0 ∧ |Y n p| ≤ r n
  let F : Clouds := fun n => (L n).filter fun p => Y n p < 0 ∧ r n < |Y n p|
  have split : Large U E ∨ Large U F := by
    apply hneg.either
    apply Eventually.of_forall
    intro n p hp
    obtain ⟨hp',hpn⟩ := mem_filter.mp hp
    rcases le_or_gt |Y n p| (r n) with hh|hh
    · exact Or.inl (mem_filter.mpr ⟨hp',hpn,hh⟩)
    · exact Or.inr (mem_filter.mpr ⟨hp',hpn,hh⟩)
  have hda := hds.trans h₁
  have hdp := hda.trans h₃
  rcases split with he|hf
  · have hel : Subcloud U E L := Eventually.of_forall fun _ => filter_subset _ _
    exact flat_band hU flat h hy hD he hdp (hel.trans hl) hband
      (Eventually.of_forall fun _ _ hp =>
        ⟨(mem_filter.mp hp).2.1.le,(mem_filter.mp hp).2.2⟩)
  let G := absCut A Y r
  have hdg : Subcloud U D G := by
    filter_upwards [hda,hband] with n hn hh p hp
    have hr := hh.1
    have ⟨u,v⟩ := hh.2 p hp
    exact mem_filter.mpr ⟨hn hp,abs_le.mpr ⟨by linarith,u⟩⟩
  have hfl : Subcloud U F L := Eventually.of_forall fun _ => filter_subset _ _
  have hga : Subcloud U G A := Eventually.of_forall fun _ => filter_subset _ _
  let W : Heights := fun n p => -Y n p
  have hw : ∀ᶠ n in (U : Filter ℕ), AffCoord (W n) := hy.mono fun _ hn => neg_aff hn
  have hcomp' : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ F n, 0 < W n p ∧
      ∀ q ∈ G n, |W n q| ≤ 3*W n p := by
    apply Eventually.of_forall
    intro n p hp
    obtain ⟨hn,hp'⟩ := (mem_filter.mp hp).2
    rw [abs_of_neg hn] at hp'
    refine ⟨neg_pos.mpr hn,?_⟩
    intro q hq
    have hh : |Y n q| ≤ r n := (mem_filter.mp hq).2
    dsimp only [W]
    rw [abs_neg]
    linarith
  obtain ⟨J,s,hJ,hjs,hs⟩ := spread_band hU ih h hw (hfl.trans hl) (cut_closed r ha hy)
    hf (hD.mono hdg) (hla.sub hfl hga) hcomp'
  apply flat_band hU flat h hw hJ hD (hjs.trans (hfl.trans hl)) hdp hs
  filter_upwards [hs,hjs,hband,hJ.card_ge hU 1] with n hn hj hbn hsize p hp
  obtain ⟨q,hq⟩ := card_pos.mp hsize
  obtain ⟨hqn,hqr⟩ := (mem_filter.mp (hj hq)).2
  rw [abs_of_neg hqn] at hqr
  have hqs := (hn.2 q hq).1
  have hr := hbn.1
  obtain ⟨hpl,hph⟩ := hbn.2 p hp
  dsimp only [W] at hqs ⊢
  rw [abs_neg,abs_of_pos (by linarith : 0 < Y n p)]
  exact ⟨by linarith,by linarith⟩

theorem small_before {k l : ℕ} {U : Ultrafilter ℕ} {P L A B : Clouds} {X Y : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (ih : Threshold k l) (flat : Flat (k+1) l)
    (h : SpreadCloud U (k+1) l P X)
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n))
    (hl : Subcloud U L P) (hbal : BalancedOn U L Y)
    (ha : ∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (P n))
    (hb : ∀ᶠ n in (U : Filter ℕ), ClosedIn (B n) (P n))
    (hla : Earlier U L A X) (hab : Earlier U A B X) : SmallBefore U A B Y := by
  intro d hd hbig hsmall
  have hsplit : Large U (fun n => (A n).filter fun p => d n ≤ Y n p) ∨
      Large U (fun n => (A n).filter fun p => d n ≤ -Y n p) := by
    apply hbig.either
    apply Eventually.of_forall
    intro n p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    rw [le_abs] at h₂
    exact h₂.imp (fun hh => mem_filter.mpr ⟨h₁,hh⟩) (fun hh => mem_filter.mpr ⟨h₁,by linarith⟩)
  rcases hsplit with hh|hh
  · exact no_high_left hU ih flat h hy hl hbal.1 ha hb hla hab hd hh hsmall
  · apply no_high_left (Y := fun n p => -Y n p) hU ih flat h
      (hy.mono fun _ hn => neg_aff hn) hl _ ha hb hla hab hd hh
    · apply hsmall.mono
      apply Eventually.of_forall
      intro n p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,by simpa using (mem_filter.mp hp).2⟩
    · simpa only [neg_lt_zero] using hbal.2

end BLBC
