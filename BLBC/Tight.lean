import BLBC.HeightShell
import BLBC.TinyAtoms
import BLBC.MedianHeight

open Filter Finset
namespace BLBC

private theorem cost_contradiction {p a m q s u t T N l : ℝ}
    (hp : 0 < p) (hm : 0 < m) (hN : 0 ≤ N) (hl : 0 ≤ l)
    (hma : m ≤ a) (hsmall : N*l*a ≤ p/1024) (ht : N*l*t ≤ m/1024)
    (hu : p/4 ≤ u) (hq : m/16 ≤ q) (hs : s ≤ 4*(m/16))
    (hcross : u*q ≤ N*T) (hcost : T ≤ l*(2*m)*a + l*t*p + l*s*q) : False := by
  have hqp : 0 < q := by linarith
  have hnl := mul_nonneg hN hl
  have hsm : N*l*s ≤ p/1024 :=
    (mul_le_mul_of_nonneg_left (by linarith : s ≤ a) hnl).trans hsmall
  have h₁ := mul_le_mul_of_nonneg_right hsmall hm.le
  have h₂ := mul_le_mul_of_nonneg_right ht hp.le
  have h₃ := mul_le_mul_of_nonneg_right hsm hqp.le
  have h₄ := mul_le_mul_of_nonneg_right hq hp.le
  have h₅ := mul_le_mul_of_nonneg_right hu hqp.le
  have h₆ := hcross.trans (mul_le_mul_of_nonneg_left hcost hN)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,mul_pos hqp hp]

theorem height_tight {U : Ultrafilter ℕ} {P A I : Clouds} {X H : Heights} {k l N : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hp : BoundedSize U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k+1) l)
    (hmix : Mixture U P A X)
    (hsmall : (N:ℝ)*l*mass U A ≤ mass U P/1024)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ ∀ p ∈ P n, 0 < X n p ∧ X n p < 1)
    (hi : Subcloud U I P) (him : 0 < mass U I) (hmi : mass U I ≤ mass U A)
    {δ : ℝ} (hδ : 0 < δ)
    (hpeak : ∀ᶠ n in (U : Filter ℕ), ∀ y : ℝ, |y| ≤ 1 →
      (((P n).filter fun p => |X n p - y| ≤ δ).card : ℝ) ≤ 2*mass U I*n)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (H n) ∧ ∃ p q, H n p ≠ H n q)
    (hcore : mass U P/4 ≤ mass U (fun n => (P n).filter fun p => |H n p| ≤ 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in (U : Filter ℕ),
      (((P n).filter fun p => M < |H n p|).card : ℝ) < mass U I/2*n := by
  classical
  by_contra! h
  let t := mass U I / (1024*((N:ℝ)*l))
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have ht : 0 < t := by unfold t; positivity
  have htc : (N:ℝ)*l*t ≤ mass U I / 1024 := by
    unfold t
    apply le_of_eq
    field_simp
    ring
  let D : Clouds := fun n => P n \ A n
  have hDP : Subcloud U D P := Eventually.of_forall fun _ => sdiff_subset
  obtain ⟨r,hr,hdiff⟩ := (diffuse_iff hU (hp.mono hDP)).mp hmix.diffuse 1 t ht
  let K := 2 + 4 / min δ r
  have hmin := lt_min hδ hr
  have hk : 2 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk' : 4 ≤ K * min δ r := by
    unfold K
    rw [add_mul,div_mul_cancel₀ _ hmin.ne']
    linarith
  have hfar : ∀ M : ℝ, 0 < M → ∀ᶠ n : ℕ in (U : Filter ℕ),
      8*(mass U I/16)*(n:ℝ) ≤ (((P n).filter fun p => M < |H n p|).card : ℝ) := by
    intro M hM
    rw [show 8*(mass U I/16) = mass U I/2 by ring]
    simpa only [not_lt] using (Ultrafilter.eventually_not.mpr (h M hM))
  obtain ⟨d,Q,S,hd,hform,hq,hs⟩ := height_shell hU hp hb hf
    (by positivity : 0 < mass U I/16) hfar K (by linarith)
  let B : Clouds := fun n => (P n).filter fun p => |H n p| ≤ 1
  let Z : Clouds := fun n => (P n).filter fun p => |H n p| ≤ d
  have hB : Subcloud U B P := Eventually.of_forall fun _ => filter_subset _ _
  have hZ : Subcloud U Z P := Eventually.of_forall fun _ => filter_subset _ _
  have hS : Subcloud U S P := hform.mono fun _ hh => hh.2.1
  have hQ : Subcloud U Q P := hform.mono fun _ hh => hh.1.sub
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (B n) (Q n) := by
    filter_upwards [hform] with n hh
    apply disjoint_left.mpr
    intro p hpn hqn
    have hle : |H n p| ≤ 1 := (mem_filter.mp hpn).2
    nlinarith [hh.2.2.1 p hqn]
  have htri := ambient_triad hp (hb.mono fun _ hh => hh.1) hB (sub_refl _ _) hQ hdis
  have hsplit : triMass U B P Q ≤ triMass U B Z Q + triMass U B S Q := by
    apply divide_triMass htri (sub_refl _ _) hZ (sub_refl _ _) (sub_refl _ _) hS (sub_refl _ _)
    filter_upwards [hform] with n h' p hpn z hzn q hqn hseg
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hpn
    rcases h'.2.2.2 p h₁ (h₂.trans hd) q hqn z hzn hseg with hh|hh
    · exact Or.inl ⟨hpn,mem_filter.mpr ⟨hzn,hh⟩,hqn⟩
    · exact Or.inr ⟨hpn,hh,hqn⟩
  have hclose : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ B n, ∀ z ∈ Z n, ∀ q ∈ Q n,
      z ∈ openSegment ℝ p q → |X n z-X n p| ≤ min δ r := by
    filter_upwards [hx,hf,hform] with n h₁ h₂ h₃ p hpn z hzn q hqn hseg
    obtain ⟨hp',hpin⟩ := mem_filter.mp hpn
    exact height_shift h₁.1 h₂.1 hseg (by linarith : 0 < d) hmin hk' hk
      (hpin.trans hd) (mem_filter.mp hzn).2 (h₃.2.2.1 q hqn)
      ⟨(h₁.2 p hp').1.le,(h₁.2 p hp').2.le⟩
      ⟨(h₁.2 q (h₃.1.sub hqn)).1.le,(h₁.2 q (h₃.1.sub hqn)).2.le⟩
  have hlow := collision_cost (htri.mono (sub_refl _ _) hZ (sub_refl _ _)) hp hB hmix.sub
    hZ him.le ht.le (hx.mono fun _ hh => hh.2) hpeak hdiff hclose
  have hhigh := (triMass_pairs (htri.mono (sub_refl _ _) hS (sub_refl _ _))).2.2
  have hcross := cross_mass hU hN ih hp hb hB (hform.mono fun _ hh => hh.1) hdis
  exact cost_contradiction (him.trans_le (mass_mono hi hp)) him hn'.le hl'.le hmi hsmall htc
    hcore hq hs hcross (hsplit.trans (add_le_add hlow hhigh))

end BLBC
