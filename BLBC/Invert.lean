import BLBC.Dispersion
import BLBC.Projective

namespace BLBC
open Filter

private theorem affine_form {f : Point → ℝ} (hf : AffCoord f) : ∃ F : Form, F.ev = f := by
  let e₁ : Point := (1, 0)
  let e₂ : Point := (0, 1)
  let F : Form := ⟨f e₁ - f 0, f e₂ - f 0, f 0⟩
  have hscale (a : ℝ) (p : Point) : f (a • p) = a * f p + (1 - a) * f 0 := by
    simpa only [smul_zero, add_zero] using hf p 0 a (1 - a) (by ring)
  have hadd (p q : Point) : f (p + q) = f p + f q - f 0 := by
    have hmid := hf p q (1 / 2) (1 / 2) (by norm_num)
    have h := hscale 2 ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_smul, one_smul] at h
    linarith
  refine ⟨F, funext fun p => ?_⟩
  have hp : p = p.1 • e₁ + p.2 • e₂ := by
    apply Prod.ext <;> simp [e₁, e₂, smul_eq_mul]
  calc
    F.ev p = f (p.1 • e₁ + p.2 • e₂) := by rw [hadd, hscale, hscale]; unfold F Form.ev; ring
    _ = f p := congrArg f hp.symm

private theorem form_kernel (F : Form) : ∃ p : Point, p ≠ 0 ∧ F.ev p = F.ev 0 := by
  by_cases h : F.a = 0
  · refine ⟨(1, 0), ?_, by simp [Form.ev, h]⟩
    intro he
    have hfirst := congrArg Prod.fst he
    norm_num at hfirst
  · refine ⟨(-F.b, F.a), fun he => h (congrArg Prod.snd he), ?_⟩
    simp only [Form.ev, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add]
    ring

private def invert_frame (X Y : Form) (hinj : Function.Injective (fun p => (X.ev p, Y.ev p))) : Frame where
  f := ⟨0, 0, 1⟩
  g := Y
  w := X
  independent := by
    intro a b c hab
    by_contra! hz
    have hf₁ : b * Y.a - c * X.a = 0 := by simpa using hz.1
    have hf₂ : b * Y.b - c * X.b = 0 := by simpa using hz.2.1
    have hf₀ : a + b * Y.c - c * X.c = 0 := by simpa using hz.2.2
    have hval (p : Point) : a + b * Y.ev p - c * X.ev p = 0 := by
      calc
        _ = (b * Y.a - c * X.a) * p.1 + (b * Y.b - c * X.b) * p.2 + (a + b * Y.c - c * X.c) := by
          unfold Form.ev
          ring
        _ = _ := by rw [hf₁, hf₂, hf₀]; ring
    by_cases hb : b = 0
    · by_cases hc : c = 0
      · have ha : a = 0 := by simpa [hb, hc] using hf₀
        exact hab.elim (fun h => h ha) (fun h => h hb)
      · obtain ⟨p, hp, hY⟩ := form_kernel Y
        have h₁ := hval p
        have h₀ := hval 0
        rw [hb, zero_mul, add_zero] at h₁ h₀
        have hmul : c * (X.ev p - X.ev 0) = 0 := by linarith only [h₁, h₀]
        have hX := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc)
        exact hp (hinj (Prod.ext hX hY))
    · obtain ⟨p, hp, hX⟩ := form_kernel X
      have h₁ := hval p
      have h₀ := hval 0
      rw [hX] at h₁
      have hmul : b * (Y.ev p - Y.ev 0) = 0 := by linarith only [h₁, h₀]
      have hY := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)
      exact hp (hinj (Prod.ext hX hY))

/-- A coordinate injective on two distinct cloud points can be completed
to an injective affine coordinate pair on the plane. -/
theorem complement_coordinate {P : Cloud} {f : Point → ℝ} (hf : AffCoord f)
    (hi : Set.InjOn f (P : Set Point)) (hsize : 2 ≤ P.card) :
    ∃ g : Point → ℝ, AffCoord g ∧ Function.Injective (fun p => (f p, g p)) := by
  obtain ⟨F, rfl⟩ := affine_form hf
  by_cases hA : F.a = 0
  · have hB : F.b ≠ 0 := by
      intro hB
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
      exact hpq (hi hp hq (by simp [Form.ev, hA, hB]))
    refine ⟨Prod.fst, (by intro p q a b _; rfl), ?_⟩
    intro p q he
    have h₁ := congrArg Prod.snd he
    have hf' := congrArg Prod.fst he
    change F.ev p = F.ev q at hf'
    have hmul : F.b * (p.2 - q.2) = 0 := by
      simp only [Form.ev, hA, zero_mul, zero_add] at hf'
      linarith only [hf']
    exact Prod.ext h₁ (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB))
  · refine ⟨Prod.snd, (by intro p q a b _; rfl), ?_⟩
    intro p q he
    have he' : (F.ev p, p.2) = (F.ev q, q.2) := he
    obtain ⟨hf', h₂⟩ := Prod.mk.inj he'
    have hmul : F.a * (p.1 - q.1) = 0 := by
      simp only [Form.ev, h₂] at hf'
      linarith only [hf']
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA)) h₂

/-- Inverting the positive coordinate preserves multiplicative dispersion
and the bad-cloud hypotheses. -/
theorem invert_spread {U : Ultrafilter ℕ} {k l : ℕ} {P : Clouds} {X Y : Heights}
    (_hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (h : SpreadCloud U k l P X)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n) ∧ Function.Injective (fun p => (X n p, Y n p))) :
    ∃ (e : ℕ → Point → Point) (Q : Clouds), SpreadCloud U k l Q (fun _ p => p.1) ∧
      ∀ᶠ n in (U : Filter ℕ), Set.InjOn (e n) (P n : Set Point) ∧ Q n = (P n).image (e n) ∧
        ∀ p ∈ P n, e n p = (1 / X n p, Y n p / X n p) := by
  classical
  let e (n : ℕ) (p : Point) : Point := (1 / X n p, Y n p / X n p)
  let Q : Clouds := fun n => (P n).image (e n)
  have hinj : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (e n) (P n : Set Point) := by
    filter_upwards [h.inj] with n hn p hp q hq he
    have hfirst : 1 / X n p = 1 / X n q := congrArg Prod.fst he
    exact hn hp hq (by simpa only [one_div, inv_inj] using hfirst)
  have hlarge : Large U Q := by
    obtain ⟨c, hc⟩ := h.large
    refine ⟨c, ?_⟩
    filter_upwards [hc, hinj] with n hn he
    change n ≤ c * ((P n).image (e n)).card
    rwa [Finset.card_image_of_injOn he]
  have hbound : BoundedSize U Q := by
    obtain ⟨c, hc⟩ := h.bound
    exact ⟨c, hc.mono (fun _ hn => Finset.card_image_le.trans hn)⟩
  have hbad : ∀ᶠ n in (U : Filter ℕ), Bad (Q n) k l := by
    filter_upwards [h.bad, h.aff, h.pos, hf, hinj] with n hbn hXn hpn hYn hInj
    obtain ⟨J, hJ⟩ := affine_form hXn
    obtain ⟨L, hL⟩ := affine_form hYn.1
    have hpair : Function.Injective (fun p => (J.ev p, L.ev p)) := by rw [hJ, hL]; exact hYn.2
    let F := invert_frame J L hpair
    have hmap : F.map = e n := by
      funext p
      change (Form.ev ⟨0, 0, 1⟩ p / J.ev p, L.ev p / J.ev p) = (1 / X n p, Y n p / X n p)
      rw [hJ, hL]
      simp [Form.ev]
    change Bad ((P n).image (e n)) k l
    rw [← hmap]
    apply Frame.bad_image hl _ _ hbn
    · intro p hp
      change 0 < J.ev p
      rw [hJ]
      exact hpn p hp
    · rwa [hmap]
  refine ⟨e, Q, ⟨hlarge, hbound, hbad, Eventually.of_forall (fun _ _ _ _ _ _ => rfl), ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [h.inj] with n hn p hp q hq he
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    change 1 / X n p' = 1 / X n q' at he
    exact congrArg (e n) (hn hp' hq' (by simpa only [one_div, inv_inj] using he))
  · filter_upwards [h.pos] with n hn q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact one_div_pos.mpr (hn p hp)
  · intro K ε hK hε
    filter_upwards [h.spread K ε hK hε, h.pos] with n hspread hpn d hd
    let r : ℝ := 1 / (K * d)
    have hr : 0 < r := one_div_pos.mpr (mul_pos hK hd)
    have hrK : K * r = 1 / d := by unfold r; field_simp [hK.ne', hd.ne']
    have hsub : (Q n).filter (fun q => d ≤ q.1 ∧ q.1 ≤ K*d) ⊆
        ((P n).filter (fun p => r ≤ X n p ∧ X n p ≤ K*r)).image (e n) := by
      intro q hq
      obtain ⟨hqQ, hqlo, hqhi⟩ := Finset.mem_filter.mp hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqQ
      change d ≤ 1 / X n p at hqlo
      change 1 / X n p ≤ K * d at hqhi
      have hpinv : 0 < 1 / X n p := one_div_pos.mpr (hpn p hp)
      have hlo : r ≤ X n p := by simpa only [r, one_div, inv_inv] using one_div_le_one_div_of_le hpinv hqhi
      have hhi : X n p ≤ K * r := by
        rw [hrK]
        simpa only [one_div, inv_inv] using one_div_le_one_div_of_le hd hqlo
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hlo, hhi⟩)
    exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans (hspread r hr)
  · exact hinj.mono (fun _ hn => ⟨hn, rfl, fun _ _ => rfl⟩)

end BLBC
