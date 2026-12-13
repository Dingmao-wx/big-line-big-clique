import BLBC.Bridge
import BLBC.PackOverlap
import BLBC.CloseLine

namespace BLBC
open Filter Finset

private theorem small_gap {η : ℝ} (hη : 0 < η) :
    ∃ ε γ : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < γ ∧ γ+6*ε^(4/3:ℝ) ≤ η ∧
      3*(γ+6*ε^(4/3:ℝ)) < ε := by
  let t := min η (1/100)
  have ht : 0 < t := lt_min hη (by norm_num)
  have ht' : t ≤ 1/100 := min_le_right _ _
  have hle : t ≤ η := min_le_left _ _
  have ht3 : t^3 ≤ t := pow_le_of_le_one ht.le (by linarith) (by decide)
  have heq : (t^3) ^ (4/3:ℝ) = t^4 := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
    exact Real.rpow_natCast t 4
  have hsmall : 21*t^4 < t^3 := by
    have h := mul_lt_mul_of_pos_right (show 21*t < 1 by linarith) (pow_pos ht 3)
    linarith
  refine ⟨t^3,t^4,by positivity,by linarith,by positivity,?_,?_⟩ <;> rw [heq] <;> linarith

theorem three_groups (l : ℕ) (hl : 4 ≤ l) : ThreeGroups l := by
  intro U P A B C hU hP hline ha hb hc hA hB hC xa xb xc hd
  have ht : Triad U l A B C := by
    refine ⟨hP.mono ha,hP.mono hb,hP.mono hc,?_,?_⟩
    · filter_upwards [xa (1/4) (by norm_num),xc (1/4) (by norm_num)] with n h₁ h₂
      apply disjoint_left.mpr
      intro p hp hq
      linarith [abs_le.mp (h₁ p hp),abs_le.mp (h₂ p hq)]
    · filter_upwards [hline,ha,hb,hc] with n hn a b c
      rintro ⟨u,v,w,S,hne,hsub,hcard,hfit⟩
      exact hn ⟨u,v,w,S,hne,hsub.trans (union_subset (union_subset a b) c),hcard,hfit⟩
  obtain ⟨η,hη,hsharp⟩ := Incidence.partial_sharp
  obtain ⟨ε,γ,he,he',hg,hsmall,hgap⟩ := small_gap hη
  obtain ⟨D,E,F,M,hD,hE,hF,h⟩ := extremal_box ht hU hd hg
  have xD := xa.mono hD
  have xE := xb.mono hE
  have xF := xc.mono hF
  obtain ⟨f,hf,td,te,tf,hquota⟩ :=
    fit_quota hU hl he he' h.ha h.hb h.hc h.pa h.pb h.pc h.line
  obtain ⟨L⟩ := pack_exists hU h.ha h.pa (hA.mono hD) hf he
  obtain ⟨N⟩ := pack_exists (f := fun n p => 2*f n p) hU h.hb h.pb (hB.mono hE)
    (hf.mono fun _ hn => twice_aff hn) he
  obtain ⟨R⟩ := pack_exists hU h.hc h.pc (hC.mono hF) hf he
  have hov := pack_overlap h he xD xE xF hf td te tf L N R
  obtain ⟨i,hi,j,hj,k,hk,hijk,hi',hj',hk'⟩ :=
    hsharp L.S R.S N.S L.weight R.weight N.weight (L.nonneg h.ha) (R.nonneg h.hc)
      (N.nonneg h.hb) L.total R.total N.total _ (by positivity) hsmall hov
  have hlt := sub_lt_sub_left hgap 1
  obtain ⟨s,t,hclose⟩ := close_line h.ha h.hb h.hc h.pa h.pb h.pc xD xE xF
    (L.sub i) (N.sub k) (R.sub j) (hlt.trans_le hi') (hlt.trans_le hk') (hlt.trans_le hj')
    (L.atom i hi) (R.atom j hj) (N.atom k hk) hijk
  exact hquota s t hclose

theorem conjecture_of_two_lemmas
    (dispersal : ∀ k l : ℕ, 4 ≤ k → 4 ≤ l → Threshold (k-1) l → NoSpread k l)
    (mixed : ∀ k l : ℕ, 4 ≤ k → 4 ≤ l → Threshold (k-1) l → MixedFree k l) :
    Conjecture :=
  conjecture_of_three_lemmas dispersal mixed three_groups

end BLBC
