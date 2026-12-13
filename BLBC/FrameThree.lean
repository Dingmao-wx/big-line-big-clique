import BLBC.Horizontal

noncomputable section

open Filter Finset

namespace BLBC

private theorem affine_form {X : Point → ℝ} (hX : AffCoord X) : ∃ J : Form, J.ev = X := by
  let o : Point := 0
  let e₁ : Point := (1, 0)
  let e₂ : Point := (0, 1)
  let J : Form := ⟨X e₁ - X o, X e₂ - X o, X o⟩
  have hscale (a : ℝ) (p : Point) : X (a • p) = a * X p + (1 - a) * X o := by
    simpa only [o, smul_zero, add_zero] using hX p o a (1 - a) (by ring)
  have hadd (p q : Point) : X (p + q) = X p + X q - X o := by
    have hmid := hX p q (1 / 2) (1 / 2) (by norm_num)
    have h := hscale 2 ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_smul, one_smul] at h
    linarith
  refine ⟨J, funext fun p => ?_⟩
  have hp : p = p.1 • e₁ + p.2 • e₂ := by
    apply Prod.ext <;> simp [e₁, e₂, smul_eq_mul]
  calc
    J.ev p = X (p.1 • e₁ + p.2 • e₂) := by
      rw [hadd, hscale, hscale]
      unfold J Form.ev
      ring
    _ = X p := congrArg X hp.symm

private def complement (J : Form) : Form :=
  if J.a = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

private theorem complementary_values {J : Form} (hJ : J.a ≠ 0 ∨ J.b ≠ 0)
    {p q : Point} (h₁ : J.ev p = J.ev q) (h₂ : (complement J).ev p = (complement J).ev q) :
    p = q := by
  by_cases ha : J.a = 0
  · have hb := hJ.resolve_left (fun h => h ha)
    have hfirst : p.1 = q.1 := by simpa [complement, ha, Form.ev] using h₂
    have hsecond : J.b * (p.2 - q.2) = 0 := by
      simp only [Form.ev, hfirst] at h₁
      nlinarith only [h₁]
    exact Prod.ext hfirst (sub_eq_zero.mp ((mul_eq_zero.mp hsecond).resolve_left hb))
  · have hsecond : p.2 = q.2 := by simpa [complement, ha, Form.ev] using h₂
    have hfirst : J.a * (p.1 - q.1) = 0 := by
      simp only [Form.ev, hsecond] at h₁
      nlinarith only [h₁]
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hfirst).resolve_left ha)) hsecond

private def weight_frame (J : Form) (hJ : J.a ≠ 0 ∨ J.b ≠ 0)
    (slope μ : ℝ) (hμ : μ ≠ 0) : Frame where
  f := J
  g := complement J
  w := ⟨slope * J.a, slope * J.b, slope * J.c + μ⟩
  independent := by
    intro a b c hab
    by_contra! hz
    have hac : a = c * slope := by
      have hmul : (a - c * slope) = 0 := by
        by_cases ha : J.a = 0
        · have hb := hJ.resolve_left (fun h => h ha)
          have h := hz.2.1
          simp only [complement, if_pos ha, mul_zero, add_zero] at h
          have hm : (a - c * slope) * J.b = 0 := by nlinarith only [h]
          exact (mul_eq_zero.mp hm).resolve_right hb
        · have h := hz.1
          simp only [complement, if_neg ha, mul_zero, add_zero] at h
          have hm : (a - c * slope) * J.a = 0 := by nlinarith only [h]
          exact (mul_eq_zero.mp hm).resolve_right ha
      exact sub_eq_zero.mp hmul
    have hb : b = 0 := by
      by_cases ha : J.a = 0
      · simpa [complement, ha] using hz.1
      · have h := hz.2.1
        simp only [complement, if_neg ha, mul_one, hac] at h
        nlinarith only [h]
    have hcm : c * μ = 0 := by
      have h := hz.2.2
      rw [hb, zero_mul, add_zero, hac] at h
      change c * slope * J.c - c * (slope * J.c + μ) = 0 at h
      nlinarith only [h]
    have hc : c = 0 := (mul_eq_zero.mp hcm).resolve_right hμ
    exact hab.elim (fun h => h (by rw [hac, hc, zero_mul])) (fun h => h hb)

private theorem weight_value (J : Form) (hJ : J.a ≠ 0 ∨ J.b ≠ 0)
    (slope μ : ℝ) (hμ : μ ≠ 0) (p : Point) :
    (weight_frame J hJ slope μ hμ).w.ev p = slope * J.ev p + μ := by
  unfold weight_frame Form.ev
  ring

private theorem weight_frame_inj (J : Form) (hJ : J.a ≠ 0 ∨ J.b ≠ 0)
    (slope μ : ℝ) (hμ : μ ≠ 0) :
    Set.InjOn (weight_frame J hJ slope μ hμ).map {p | 0 < (weight_frame J hJ slope μ hμ).w.ev p} := by
  intro p hp q hq he
  have hp' : 0 < slope * J.ev p + μ := by
    change 0 < (weight_frame J hJ slope μ hμ).w.ev p at hp
    rwa [weight_value] at hp
  have hq' : 0 < slope * J.ev q + μ := by
    change 0 < (weight_frame J hJ slope μ hμ).w.ev q at hq
    rwa [weight_value] at hq
  have hfst := congrArg Prod.fst he
  simp only [Frame.map, weight_value] at hfst
  change J.ev p / (slope * J.ev p + μ) = J.ev q / (slope * J.ev q + μ) at hfst
  have hcross := (div_eq_div_iff hp'.ne' hq'.ne').mp hfst
  have hmul : (J.ev p - J.ev q) * μ = 0 := by nlinarith only [hcross]
  have hval : J.ev p = J.ev q := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hμ)
  have hsnd := congrArg Prod.snd he
  simp only [Frame.map, weight_value] at hsnd
  change (complement J).ev p / (slope * J.ev p + μ) =
    (complement J).ev q / (slope * J.ev q + μ) at hsnd
  rw [hval] at hsnd
  exact complementary_values hJ hval ((div_left_inj' hq'.ne').mp hsnd)

private theorem align_single {X : Point → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hX : AffCoord X) (hne : ∃ p q : Point, X p ≠ X q) :
    ∃ F : Frame, (∀ p, F.f.ev p = (X p - a) / (b - a) ∧
      F.w.ev p = (X p - a) / (b - a) + (c - X p) / (c - b)) ∧
        Set.InjOn F.map {p | 0 < F.w.ev p} := by
  obtain ⟨J, hJ⟩ := affine_form hX
  have hJnc : J.a ≠ 0 ∨ J.b ≠ 0 := by
    by_contra! h
    obtain ⟨p, q, hpq⟩ := hne
    apply hpq
    simp [← hJ, Form.ev, h.1, h.2]
  have hl := sub_pos.mpr hab
  have hr := sub_pos.mpr hbc
  let V : Form := ⟨J.a / (b - a), J.b / (b - a), (J.c - a) / (b - a)⟩
  have hV : V.a ≠ 0 ∨ V.b ≠ 0 :=
    hJnc.imp (fun h => div_ne_zero h hl.ne') (fun h => div_ne_zero h hl.ne')
  have hVev (p : Point) : V.ev p = (X p - a) / (b - a) := by
    rw [← hJ]
    simp only [V, Form.ev, div_eq_mul_inv]
    ring
  let slope := 1 - (b - a) / (c - b)
  let μ := (c - a) / (c - b)
  have hμ : μ ≠ 0 := div_ne_zero (sub_pos.mpr (hab.trans hbc)).ne' hr.ne'
  refine ⟨weight_frame V hV slope μ hμ, fun p => ⟨hVev p, ?_⟩, weight_frame_inj V hV slope μ hμ⟩
  rw [weight_value, hVev]
  dsimp only [slope, μ]
  field_simp [hl.ne', hr.ne']
  ring

private theorem abs_div_bound {z w r ε : ℝ} (hz : |z| ≤ ε * r)
    (hε : 0 ≤ ε) (hwr : r ≤ w) (hw : 0 < w) : |z / w| ≤ ε := by
  rw [abs_div, abs_of_pos hw]
  exact (div_le_iff₀ hw).mpr (hz.trans (mul_le_mul_of_nonneg_left hwr hε))

private theorem horizontal_pair {U : Ultrafilter ℕ} {F : Frames} {A : Clouds}
    {f g : Heights} {d : ℕ → ℝ} {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hF : ∀ᶠ n in (U : Filter ℕ), ∀ p, (F n).f.ev p = f n p ∧ (F n).w.ev p = f n p + g n p)
    (hd : ∀ᶠ n in (U : Filter ℕ), 0 < d n)
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n,
      |f n p / d n - x| ≤ ε ∧ |g n p / d n - (1 - x)| ≤ ε) :
    Horizontal U F A x := by
  have hsum : Clusters U A (fun n p => (F n).w.ev p / d n) 1 := by
    intro ε hε
    filter_upwards [hF, hnear (ε / 2) (half_pos hε)] with n hn hs
    intro p hp
    obtain ⟨h₁, h₂⟩ := hs p hp
    rw [(hn p).2, add_div, show f n p / d n + g n p / d n - 1 =
      (f n p / d n - x) + (g n p / d n - (1 - x)) by ring]
    exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])
  refine ⟨⟨d, hd, hsum⟩, ?_⟩
  intro ε hε
  let δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδw : δ ≤ 1 / 2 := min_le_right _ _
  have hδe : δ ≤ ε / 4 := min_le_left _ _
  filter_upwards [hF, hd, hnear δ hδ, hsum δ hδ] with n hFn hdn hnn hsn
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  let u := (F n).f.ev p / d n
  let w := (F n).w.ev p / d n
  have hu : |u - x| ≤ δ := by
    dsimp only [u]
    rw [(hFn p).1]
    exact (hnn p hp).1
  have hw : |w - 1| ≤ δ := hsn p hp
  have hwlower : (1 : ℝ) / 2 ≤ w := by
    have h := (abs_le.mp hw).1
    linarith only [h, hδw]
  have hwpos : 0 < w := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hwlower
  have hweight : 0 < (F n).w.ev p := by
    have hh := (lt_div_iff₀ hdn).mp hwpos
    simpa only [zero_mul] using hh
  have hdiff : ((F n).map p).1 - x = ((u - x) - x * (w - 1)) / w := by
    dsimp [Frame.map, u, w]
    field_simp [hweight.ne', hdn.ne']
    ring
  have hnum : |(u - x) - x * (w - 1)| ≤ δ + δ := calc
    _ ≤ |u - x| + |x * (w - 1)| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u - x) (-(x * (w - 1)))
    _ ≤ δ + δ := add_le_add hu (by
      rw [abs_mul, abs_of_nonneg hx₀]
      exact (mul_le_mul_of_nonneg_left hw hx₀).trans (mul_le_of_le_one_left hδ.le hx₁))
  change |((F n).map p).1 - x| ≤ ε
  rw [hdiff, abs_div, abs_of_pos hwpos]
  apply (div_le_iff₀ hwpos).mpr
  have hmul := mul_le_mul_of_nonneg_left hwlower hε.le
  linarith only [hnum, hmul, hδe]

/-- Three narrow clusters admit a common projective frame with horizontal limits
0, 1/2, and 1, respectively. -/
theorem align_frame {U : Ultrafilter ℕ} {A B C : Clouds} {X : Heights}
    {a b c : ℕ → ℝ} (hal : Aligned U A B C X a b c)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ ∃ p q : Point, X n p ≠ X n q) :
    ∃ F : Frames, Horizontal U F A 0 ∧ Horizontal U F B (1 / 2) ∧ Horizontal U F C 1 ∧
      ∀ᶠ n in (U : Filter ℕ), Set.InjOn (F n).map {p | 0 < (F n).w.ev p} := by
  classical
  let f : Heights := fun n p => (X n p - a n) / (b n - a n)
  let g : Heights := fun n p => (c n - X n p) / (c n - b n)
  have hex (n : ℕ) : ∃ F : Frame,
      (a n < b n ∧ b n < c n) → (AffCoord (X n) ∧ ∃ p q, X n p ≠ X n q) →
        (∀ p, F.f.ev p = f n p ∧ F.w.ev p = f n p + g n p) ∧
          Set.InjOn F.map {p | 0 < F.w.ev p} := by
    by_cases h : (a n < b n ∧ b n < c n) ∧ (AffCoord (X n) ∧ ∃ p q, X n p ≠ X n q)
    · obtain ⟨F, hF⟩ := align_single h.1.1 h.1.2 h.2.1 h.2.2
      exact ⟨F, fun _ _ => hF⟩
    · exact ⟨pencil, fun hs ht => (h ⟨hs, ht⟩).elim⟩
  choose F hF using hex
  have hframe : ∀ᶠ n in (U : Filter ℕ),
      (∀ p, (F n).f.ev p = f n p ∧ (F n).w.ev p = f n p + g n p) ∧
        Set.InjOn (F n).map {p | 0 < (F n).w.ev p} := by
    filter_upwards [hal.sep, hx] with n hn hn'
    exact hF n hn hn'
  have hforms := hframe.mono fun _ h => h.1
  refine ⟨F, ?_, ?_, ?_, hframe.mono fun _ h => h.2⟩
  · let d (n : ℕ) := (c n - a n) / (c n - b n)
    have hd : ∀ᶠ n in (U : Filter ℕ), 0 < d n :=
      hal.sep.mono fun _ h => div_pos (sub_pos.mpr (h.1.trans h.2)) (sub_pos.mpr h.2)
    apply horizontal_pair (d := d) (by norm_num) (by norm_num) hforms hd
    intro ε hε
    filter_upwards [hal.sep, hal.left ε hε] with n hn hnear
    intro p hp
    have hl := sub_pos.mpr hn.1
    have hr := sub_pos.mpr hn.2
    have hw := sub_pos.mpr (hn.1.trans hn.2)
    have hd1 : 1 ≤ d n := (le_div_iff₀ hr).mpr (by linarith only [hn.1])
    have hle : b n - a n ≤ (b n - a n) * d n := le_mul_of_one_le_right hl.le hd1
    have hpos : 0 < (b n - a n) * d n := hl.trans_le hle
    refine ⟨?_, ?_⟩
    · rw [sub_zero]
      change |(X n p - a n) / (b n - a n) / d n| ≤ ε
      rw [div_div]
      exact abs_div_bound (hnear p hp) hε.le hle hpos
    · have he : g n p / d n - (1 - 0) = (-(X n p - a n)) / (c n - a n) := by
        dsimp only [g, d]
        field_simp [hr.ne', hw.ne']
      rw [he, neg_div, abs_neg]
      exact abs_div_bound (hnear p hp) hε.le (by linarith only [hn.2]) hw
  · have hd : ∀ᶠ n in (U : Filter ℕ), (0 : ℝ) < (fun _ : ℕ => 2) n :=
      Eventually.of_forall (fun _ => by norm_num)
    apply horizontal_pair (d := fun _ => 2) (by norm_num) (by norm_num) hforms hd
    intro ε hε
    filter_upwards [hal.sep, hal.midL ε hε, hal.midR ε hε] with n hn hL hR
    intro p hp
    have hl := sub_pos.mpr hn.1
    have hr := sub_pos.mpr hn.2
    have he₁ : f n p / 2 - 1 / 2 = (X n p - b n) / ((b n - a n) * 2) := by
      dsimp only [f]
      field_simp [hl.ne']
      ring
    have he₂ : g n p / 2 - (1 - 1 / 2) = (-(X n p - b n)) / ((c n - b n) * 2) := by
      dsimp only [g]
      field_simp [hr.ne']
      ring
    change |f n p / 2 - 1 / 2| ≤ ε ∧ |g n p / 2 - (1 - 1 / 2)| ≤ ε
    rw [he₁, he₂, neg_div, abs_neg]
    exact ⟨abs_div_bound (hL p hp) hε.le (by linarith only [hl]) (by positivity),
      abs_div_bound (hR p hp) hε.le (by linarith only [hr]) (by positivity)⟩
  · let d (n : ℕ) := (c n - a n) / (b n - a n)
    have hd : ∀ᶠ n in (U : Filter ℕ), 0 < d n :=
      hal.sep.mono fun _ h => div_pos (sub_pos.mpr (h.1.trans h.2)) (sub_pos.mpr h.1)
    apply horizontal_pair (d := d) (by norm_num) (by norm_num) hforms hd
    intro ε hε
    filter_upwards [hal.sep, hal.right ε hε] with n hn hnear
    intro p hp
    have hl := sub_pos.mpr hn.1
    have hr := sub_pos.mpr hn.2
    have hw := sub_pos.mpr (hn.1.trans hn.2)
    have hd1 : 1 ≤ d n := (le_div_iff₀ hl).mpr (by linarith only [hn.2])
    have hle : c n - b n ≤ (c n - b n) * d n := le_mul_of_one_le_right hr.le hd1
    have hpos : 0 < (c n - b n) * d n := hr.trans_le hle
    refine ⟨?_, ?_⟩
    · have he : f n p / d n - 1 = (X n p - c n) / (c n - a n) := by
        dsimp only [f, d]
        field_simp [hl.ne', hw.ne']
      rw [he]
      exact abs_div_bound (hnear p hp) hε.le (by linarith only [hn.1]) hw
    · change |(c n - X n p) / (c n - b n) / d n - (1 - 1)| ≤ ε
      rw [sub_self, sub_zero, div_div, ← neg_sub (X n p) (c n), neg_div, abs_neg]
      exact abs_div_bound (hnear p hp) hε.le hle hpos

end BLBC
