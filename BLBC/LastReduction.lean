import BLBC.ChooseSpread
import BLBC.FifthsBisect
import BLBC.SwapOrder
import BLBC.OrderedBulk
import BLBC.ScaleOrder
import BLBC.Mixed

open Filter
namespace BLBC

theorem no_spread_of_flat {k l : ℕ} (hl : 1 ≤ l) (ih : Threshold k l)
    (flat : Flat (k+1) l) : NoSpread (k+1) l := by
  by_contra h
  obtain ⟨U,P,X,hU,hp⟩ := choose_spread h
  obtain ⟨L,M,R,Y,hsub,hlm,hlx,hxr,hbl,hbr,hy⟩ := fifths_bisect hU hp
  have hmc := hsub.mono fun _ hn => hn.2.1
  have hlp : Subcloud U L P := hsub.mono fun _ hn => hn.1.sub
  have hrp : Subcloud U R P := hsub.mono fun _ hn => hn.2.2.sub
  obtain ⟨Q,R',M',hq,hr',hm',hord,hbal,hpull⟩ :=
    swap_order hU hl hp hy hrp hmc hxr hbr
  apply impossible_order hU ih (hp.restrict hlm hmc) hy
  intro A B hs ho
  have ha : Subcloud U A M := hs.mono fun _ hn => hn.1.sub
  have hac := (hs.and hmc).mono fun _ hn => hn.1.1.trans hn.2
  have hbc := (hs.and hmc).mono fun _ hn => hn.1.2.trans hn.2
  refine ⟨small_before hU ih flat hp (hy.mono fun _ hn => hn.1) hlp hbl hac hbc
    (hlx.sub (sub_refl _ _) ha) ho,?_⟩
  obtain ⟨A',B',hsub',ho',hback⟩ := hpull A B hs ho
  have hb' : Subcloud U B' M' := hsub'.mono fun _ hn => hn.2.sub
  have hac' := (hsub'.and hm').mono fun _ hn => hn.1.1.trans hn.2
  have hbc' := (hsub'.and hm').mono fun _ hn => hn.1.2.trans hn.2
  have hy' : ∀ᶠ _n in (U : Filter ℕ), AffCoord (fun p => p.2) :=
    Eventually.of_forall fun _ _ _ _ _ _ => rfl
  exact hback (small_before hU ih flat hq hy' hr' hbal hbc' hac'
    (hord.sub (sub_refl _ _) hb') ho')

theorem conjecture_of_flat
    (hf : ∀ k l : ℕ, 4 ≤ k+1 → 4 ≤ l → Threshold k l → Flat (k+1) l) :
    Conjecture := by
  apply conjecture_of_no_spread
  intro k l hk hl ih
  cases k with
  | zero => omega
  | succ k => exact no_spread_of_flat (by omega) ih (hf k l hk hl ih)

end BLBC
