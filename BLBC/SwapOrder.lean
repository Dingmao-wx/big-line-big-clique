import BLBC.Before
import BLBC.Invert

namespace BLBC
open Filter

private theorem invert_segment_back {X Y : Point → ℝ} (hX : AffCoord X) (hY : AffCoord Y)
    (hinj : Function.Injective (fun p => (X p, Y p))) {p q z : Point}
    (hp : 0 < X p) (hq : 0 < X q) (hz : 0 < X z)
    (h : (1 / X z, Y z / X z) ∈ openSegment ℝ (1 / X p, Y p / X p) (1 / X q, Y q / X q)) :
    z ∈ openSegment ℝ p q := by
  obtain ⟨a, b, ha, hb, hab, hpoint⟩ := h
  have hfst : a * (1 / X p) + b * (1 / X q) = 1 / X z := congrArg Prod.fst hpoint
  have hsnd : a * (Y p / X p) + b * (Y q / X q) = Y z / X z := congrArg Prod.snd hpoint
  let r := a * X z / X p
  let s := b * X z / X q
  have hrs : r + s = 1 := calc
    _ = X z * (a * (1 / X p) + b * (1 / X q)) := by unfold r s; ring
    _ = 1 := by rw [hfst, mul_comm, div_mul_cancel₀ _ hz.ne']
  have hxs : X (r • p + s • q) = X z := by
    rw [hX p q r s hrs]
    unfold r s
    rw [div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hq.ne', ← add_mul, hab, one_mul]
  have hys : Y (r • p + s • q) = Y z := calc
    _ = r * Y p + s * Y q := hY p q r s hrs
    _ = X z * (a * (Y p / X p) + b * (Y q / X q)) := by unfold r s; ring
    _ = Y z := by rw [hsnd, mul_comm, div_mul_cancel₀ _ hz.ne']
  exact ⟨r, s, div_pos (mul_pos ha hz) hp, div_pos (mul_pos hb hz) hq, hrs,
    hinj (Prod.ext hxs hys)⟩

private theorem closedIn_invert_image {D C P : Cloud} {X Y : Point → ℝ} {e : Point → Point}
    (hDC : ClosedIn D C) (hCP : C ⊆ P) (hX : AffCoord X) (hY : AffCoord Y)
    (hinj : Function.Injective (fun p => (X p, Y p))) (hpos : ∀ p ∈ P, 0 < X p)
    (he : ∀ p ∈ P, e p = (1 / X p, Y p / X p)) : ClosedIn (D.image e) (C.image e) := by
  refine ⟨Finset.image_subset_image hDC.sub, ?_⟩
  intro p q z hp hq hz hseg
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
  have hpP := hCP (hDC.sub hp')
  have hqP := hCP (hDC.sub hq')
  have hzP := hCP hz'
  rw [he p' hpP, he q' hqP, he z' hzP] at hseg
  exact Finset.mem_image_of_mem _ (hDC.keep hp' hq' hz'
    (invert_segment_back hX hY hinj (hpos p' hpP) (hpos q' hqP) (hpos z' hzP) hseg))

private theorem large_image_filter {U : Ultrafilter ℕ} {A : Clouds} {e : ℕ → Point → Point}
    {r s : ℕ → Point → Prop} [∀ n, DecidablePred (r n)] [∀ n, DecidablePred (s n)]
    (hinj : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (e n) (A n : Set Point))
    (hmap : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, r n p → s n (e n p))
    (hlarge : Large U (fun n => (A n).filter (r n))) :
    Large U (fun n => ((A n).image (e n)).filter (s n)) := by
  classical
  obtain ⟨c, hc⟩ := hlarge
  refine ⟨c, ?_⟩
  filter_upwards [hc, hinj, hmap] with n hcn hInj hmn
  have hsub : ((A n).filter (r n)).image (e n) ⊆ ((A n).image (e n)).filter (s n) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hqA, hqr⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hqA, hmn q hqA hqr⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (hInj.mono (fun _ hp => (Finset.mem_filter.mp hp).1))] at hcard
  exact hcn.trans (Nat.mul_le_mul_left _ hcard)

/-- Reciprocal projection reverses the first-coordinate order, preserves
closed restrictions and sign balance, and transports the small-before
condition back to the original cloud. -/
theorem swap_order {U : Ultrafilter ℕ} {k l : ℕ} {P R M : Clouds} {X Y : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (h : SpreadCloud U k l P X)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n) ∧ Function.Injective (fun p => (X n p, Y n p)))
    (hr : Subcloud U R P) (hm : ∀ᶠ n in (U : Filter ℕ), ClosedIn (M n) (P n))
    (ho : Earlier U M R X) (hbal : BalancedOn U R Y) :
    ∃ Q R' M' : Clouds, SpreadCloud U k l Q (fun _ p => p.1) ∧ Subcloud U R' Q ∧
      (∀ᶠ n in (U : Filter ℕ), ClosedIn (M' n) (Q n)) ∧ Earlier U R' M' (fun _ p => p.1) ∧
      BalancedOn U R' (fun _ p => p.2) ∧
      (∀ A B : Clouds, (∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (M n) ∧ ClosedIn (B n) (M n)) →
        Earlier U A B X → ∃ A' B' : Clouds,
          (∀ᶠ n in (U : Filter ℕ), ClosedIn (A' n) (M' n) ∧ ClosedIn (B' n) (M' n)) ∧
          Earlier U B' A' (fun _ p => p.1) ∧
          (SmallBefore U B' A' (fun _ p => p.2) → SmallBefore U B A (fun n p => Y n p / X n p))) := by
  classical
  obtain ⟨e, Q, hQ, he⟩ := invert_spread hU hl h hf
  let image (D : Clouds) : Clouds := fun n => (D n).image (e n)
  have hGeom := he.mono (fun _ hn => hn.2.2)
  have hImg := he.mono (fun _ hn => hn.2.1)
  have hMsub : Subcloud U M P := hm.mono (fun _ hn => hn.sub)
  have hinj {D : Clouds} (hD : Subcloud U D P) :
      ∀ᶠ n in (U : Filter ℕ), Set.InjOn (e n) (D n : Set Point) := by
    filter_upwards [he, hD] with n hn hDn
    exact hn.1.mono (fun _ hp => hDn hp)
  have hclosed {A B : Clouds} (hAB : ∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (B n))
      (hBP : Subcloud U B P) : ∀ᶠ n in (U : Filter ℕ), ClosedIn (image A n) (image B n) := by
    filter_upwards [hAB, hBP, h.aff, h.pos, hf, hGeom] with n hABn hBPn hXn hposn hYn hen
    exact closedIn_invert_image hABn hBPn hXn hYn.1 hYn.2 hposn hen
  have hrev {A B : Clouds} (hA : Subcloud U A P) (hB : Subcloud U B P) (hAB : Earlier U A B X) :
      Earlier U (image B) (image A) (fun _ p => p.1) := by
    filter_upwards [hA, hB, hAB, h.pos, hGeom] with n hAn hBn hABn hposn hen p hp q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    rw [hen b (hBn hb), hen a (hAn ha)]
    exact one_div_lt_one_div_of_lt (hposn a (hAn ha)) (hABn a ha b hb)
  have hRbal : BalancedOn U (image R) (fun _ p => p.2) := by
    refine ⟨?_, ?_⟩
    · apply large_image_filter (r := fun n p => Y n p < 0) (hinj hr) _ hbal.1
      filter_upwards [h.pos, hr, hGeom] with n hpn hRn hen p hp hy
      rw [hen p (hRn hp)]
      exact div_neg_of_neg_of_pos hy (hpn p (hRn hp))
    · apply large_image_filter (r := fun n p => 0 < Y n p) (hinj hr) _ hbal.2
      filter_upwards [h.pos, hr, hGeom] with n hpn hRn hen p hp hy
      rw [hen p (hRn hp)]
      exact div_pos hy (hpn p (hRn hp))
  refine ⟨Q, image R, image M, hQ, ?_, ?_, hrev hMsub hr ho, hRbal, ?_⟩
  · filter_upwards [hImg, hr] with n hn hRn
    rw [hn]
    exact Finset.image_subset_image hRn
  · have hPP : Subcloud U P P := Eventually.of_forall (fun _ => Finset.Subset.rfl)
    filter_upwards [hImg, hclosed hm hPP] with n hn hclosedn
    rw [hn]
    exact hclosedn
  · intro A B hAB hbefore
    have hAM := hAB.mono (fun _ hn => hn.1)
    have hBM := hAB.mono (fun _ hn => hn.2)
    have hAP : Subcloud U A P := Subcloud.trans (hAM.mono (fun _ hn => hn.sub)) hMsub
    have hBP : Subcloud U B P := Subcloud.trans (hBM.mono (fun _ hn => hn.sub)) hMsub
    refine ⟨image A, image B, (hclosed hAM hMsub).and (hclosed hBM hMsub), hrev hAP hBP hbefore, ?_⟩
    intro hsmall d hd hB hA
    have hB' : Large U (fun n => (image B n).filter (fun p => d n ≤ |p.2|)) := by
      apply large_image_filter (r := fun n p => d n ≤ |Y n p / X n p|) (hinj hBP) _ hB
      filter_upwards [hGeom, hBP] with n hen hBn p hp hp'
      rw [hen p (hBn hp)]
      exact hp'
    have hA' : Large U (fun n => (image A n).filter (fun p => |p.2| ≤ 3*d n)) := by
      apply large_image_filter (r := fun n p => |Y n p / X n p| ≤ 3*d n) (hinj hAP) _ hA
      filter_upwards [hGeom, hAP] with n hen hAn p hp hp'
      rw [hen p (hAn hp)]
      exact hp'
    exact hsmall d hd hB' hA'

end BLBC
