import BLBC.Reheight
import BLBC.TrimHeight
import BLBC.Planar
import BLBC.Three

open Filter
namespace BLBC

theorem mixed_free_succ {k l : ℕ} (hl : 1 ≤ l) (ih : Threshold k l) :
    MixedFree (k+1) l := by
  obtain ⟨N₀,hN₀⟩ := ih
  let N := N₀+1
  have hN : 1 ≤ N := Nat.succ_pos _
  have hprev : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k :=
    fun S hs => hN₀ S ((Nat.le_succ _).trans hs)
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hnl : (1:ℝ) ≤ (N:ℝ)*l := one_le_mul_of_one_le_of_one_le hn' hl'
  let ε := 1/(1024*((N:ℝ)*l))
  have hpos : 0 < (N:ℝ)*l := by linarith
  have he : 0 < ε := by unfold ε; positivity
  intro U hU P hp hb X hx hx' hat E he' hes
  by_contra hd
  obtain ⟨T,A,ht,hmix,ha,hsm⟩ := tiny_atoms hU hp hat he' hes hd hx he
  have htp : Subcloud U T P := ht.mono fun _ h => h.sub
  have hT := hp.mono htp
  have hmt := ha.trans_le (mass_mono hmix.sub hT)
  have hbad : ∀ᶠ n in (U : Filter ℕ), Bad (T n) (k+1) l :=
    (ht.and hb).mono fun _ h => h.1.bad h.2
  have hsmall : (N:ℝ)*l*mass U A ≤ mass U T / 1024 := by
    apply (mul_le_mul_of_nonneg_left hsm hpos.le).trans
    apply le_of_eq
    dsimp only [ε]
    field_simp
    ring
  have hquarter : mass U A ≤ mass U T/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hnl ha.le]
  have haL := (mass_pos_iff hU (hT.mono hmix.sub)).mp ha
  have hcl : HasCluster U T X := by
    obtain ⟨B,hb',hs,x,hxB⟩ := hmix.atoms A haL (sub_refl _ _)
    exact ⟨B,hb',hs.trans hmix.sub,x,hxB⟩
  obtain ⟨I,u,δ,hi,hu,him,hδ,hpeak⟩ := peak hU hT hcl
  have hmi := cluster_in_atoms hU hT hmix.sub hi hmix.diffuse hu
  have hnc := diffuse_nonconstant hU he' hes hd hx'
  obtain ⟨H,hf,hcore,hline⟩ := median_height hU hT hmt hbad (hx.and hnc)
  have hxt : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ ∀ p ∈ T n, 0 < X n p ∧ X n p < 1 := by
    filter_upwards [hx,hx',htp] with n h h' hs using ⟨h,fun p hpn => h' p (hs hpn)⟩
  obtain ⟨M,hM,hfar⟩ := height_tight hU hl hN hprev hT hbad hmix hsmall hxt hi him hmi hδ
    hpeak hf hcore
  obtain ⟨Q,D,J,hq,hqm,hD,hlarge,hdiff,hj,hjl,hjx⟩ :=
    trim_height hU hT hmix hquarter hi him hmi hu (hf.mono fun _ h => h.1) hfar
  have hqt : Subcloud U Q T := hq.mono fun _ h => h.1.sub
  obtain ⟨Y,hy,hmiss⟩ := reheight hT hqt hM hqm
    ((hf.and hq).mono fun _ h => ⟨h.1.1,h.2.2⟩) hline
  have hbq : ∀ᶠ n in (U : Filter ℕ), Bad (Q n) (k+1) l :=
    (hq.and hbad).mono fun _ h => h.1.1.bad h.2
  have hxy : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n) ∧
      ∀ p ∈ Q n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1 := by
    filter_upwards [hxt,hy,hqt] with n h h' hs
    exact ⟨h.1,h'.1,fun p hpn => ⟨(h.2 p (hs hpn)).1,(h.2 p (hs hpn)).2,h'.2 p hpn⟩⟩
  exact planar_contradiction hU hl hN hprev (hT.mono hqt) hbq hxy hD hdiff hlarge hj hjl hjx hmiss

theorem mixed_free (k l : ℕ) (hk : 4 ≤ k) (hl : 4 ≤ l) (ih : Threshold (k-1) l) :
    MixedFree k l := by
  cases k with
  | zero => omega
  | succ k => exact mixed_free_succ (by omega) ih

theorem conjecture_of_no_spread
    (dispersal : ∀ k l : ℕ, 4 ≤ k → 4 ≤ l → Threshold (k-1) l → NoSpread k l) :
    Conjecture :=
  conjecture_of_two_lemmas dispersal mixed_free

end BLBC
