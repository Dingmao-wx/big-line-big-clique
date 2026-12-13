import BLBC.NoStretch
import BLBC.JumpCover
import BLBC.OuterJump
import BLBC.InnerBlock
import BLBC.InnerEdges
import BLBC.CoverCost
import BLBC.StretchConstants

open Filter Finset
namespace BLBC

theorem prove_stretch {U : Ultrafilter ℕ} {P : Clouds} {X Y : Heights} {k l F : ℕ} {M : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (ih : Threshold k l)
    (h : Striped U (k+1) l P X Y F M) : Stretch U P X := by
  obtain ⟨n₀,hn₀⟩ := ih
  let N := n₀+1
  have hn : 1 ≤ N := Nat.succ_pos _
  have ih' : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k :=
    fun S hh => hn₀ S ((Nat.le_succ _).trans hh)
  intro K hK H hH
  obtain ⟨J,D,C,H',m₀,hj,hD,hC,hH',hcon⟩ := stretch_constants hl hn h.hF hH
  let T := K * (64*M)^2
  have hM := h.hM
  have hT8 : 8*M ≤ T := by
    unfold T
    nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg (64*M))]
  have hT4 : 4 ≤ T := by linarith
  filter_upwards [h.large.card_ge hU m₀,h.bad,h.aff,h.inj,h.pos,h.affY,h.boundY,
    h.color D hD,sparse_size h.spread h.large (by linarith : 0 < T) C hC]
    with n hmin hb hxAff hi hp hyAff hbd hc hsp
  intro w hw hmw x hx y hy hxr hyr d hd
  apply le_of_not_gt
  intro hdmass
  obtain ⟨r,t,hr,ht,hrw,hwr,h2N,hct,hCr,hbig,hbad,limit⟩ := hcon _ w hmin hw hmw
  obtain ⟨a,b,G,ha,hab,hb',hsize,hG,hGpow,hjump⟩ :=
    outer_jump hj hr hrw hwr hw hi hx hy hxr hyr hp (by linarith : 1 ≤ T)
      (hsp.mono le_rfl (by omega : (P n).card/C ≤ r-1))
  have hgpos : 0 < G := by linarith
  obtain ⟨B,V,hB,hV,hcov⟩ :=
    jump_cover ih' hb hl hn hxAff hi hp hyAff hM hbd hgpos h2N ha hab hb' hsize hjump
  have hbad' := (Nat.mul_le_mul_left H' hB).trans hbad
  have hbig' : 16*J*t ≤ ((rankWindow (P n) (X n) 0 (2*w)).filter
      fun p => d ≤ X n p ∧ X n p ≤ K * (G ^ J) ^ 2 * d).card := by
    have hc₀ := Nat.lt_of_mul_lt_mul_left (hbig.trans_lt hdmass)
    apply le_trans hc₀.le
    apply card_le_card
    intro p hh
    obtain ⟨hw₀,hd₀,hh₀⟩ := mem_filter.mp hh
    have hg' := (div_le_iff₀ (hp x hx)).mpr hGpow
    have hs := pow_le_pow_left₀ (div_pos (hp y hy) (hp x hx)).le hg' 2
    exact mem_filter.mpr ⟨hw₀,hd₀,hh₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ K)) hd.le)⟩
  obtain ⟨i,his,hbadwindow,hsmall⟩ :=
    inner_block hi hp hj ht hH' hM hK hG hd hbig' hbad' (by omega)
  let W := rankWindow (P n) (X n) i (i+2*t)
  have hwsub : W ⊆ rankWindow (P n) (X n) 0 (2*w) := rankWindow_mono (Nat.zero_le _) his
  have hwP : W ⊆ P n := rankWindow_subset _ _ _ _
  obtain ⟨E,Q,A,hq,hA,hbQ,hqt,hcount,hE⟩ :=
    inner_edges (B:=B) ih' hb hxAff hi hyAff (hc.mono hct) hp (hsp.mono hT4 le_rfl)
      ht (by omega : i+2*t ≤ (P n).card)
  apply limit A Q.card E.card V.card (W ∩ B).card hA hbQ hqt hbadwindow hV hcount
  apply cover_cost hxAff hyAff hM hgpos (fun p hh => ⟨hp p hh,hbd p hh⟩)
    (Subset.trans hq hwP) (hsp.mono hT8 le_rfl) _ hb.1
  intro e he
  obtain ⟨hpW,hzW,hpB,hzB,hY,hX,q,hqQ,hyq,hseg⟩ := hE e he
  exact ⟨hwP hpW,hwP hzW,hY,hX,hcov _ (hwsub hpW) hpB,hcov _ (hwsub hzW) hzB,
    q,hqQ,hyq,hseg,hsmall _ hzW q (hq hqQ)⟩

end BLBC
