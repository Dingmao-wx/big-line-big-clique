import BLBC.Projective

namespace BLBC

private theorem exists_form {f : Point → ℝ} (hf : AffCoord f) : ∃ F : Form, F.ev = f := by
  let o : Point := 0
  let e₁ : Point := (1, 0)
  let e₂ : Point := (0, 1)
  let F : Form := ⟨f e₁ - f o, f e₂ - f o, f o⟩
  have hscale (a : ℝ) (p : Point) : f (a • p) = a * f p + (1 - a) * f o := by
    have h := hf p o a (1 - a) (by ring)
    simpa only [o, smul_zero, add_zero] using h
  have hadd (p q : Point) : f (p + q) = f p + f q - f o := by
    have hmid := hf p q (1 / 2) (1 / 2) (by norm_num)
    have h := hscale 2 ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q)
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_smul, one_smul] at h
    linarith
  refine ⟨F, funext fun p => ?_⟩
  have hp : p = p.1 • e₁ + p.2 • e₂ := by
    apply Prod.ext <;> simp [e₁, e₂, smul_eq_mul]
  calc
    F.ev p = f (p.1 • e₁ + p.2 • e₂) := by
      rw [hadd, hscale, hscale]
      unfold F Form.ev
      ring
    _ = f p := congrArg f hp.symm

private noncomputable def squash_aux (F : Form) : Form :=
  if F.a = 0 then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

private noncomputable def squash_frame (F : Form) (hF : F.a ≠ 0 ∨ F.b ≠ 0)
    (t : ℝ) (ht : 0 < t) : Frame where
  f := F
  g := squash_aux F
  w := ⟨F.a, F.b, F.c + t⟩
  independent := by
    intro a b c hab
    by_contra! hz
    have hac : a = c := by
      by_cases hA : F.a = 0
      · have hB := hF.resolve_left (fun h => h hA)
        have he : (a - c) * F.b = 0 := by
          have h := hz.2.1
          simp only [squash_aux, if_pos hA, mul_zero, add_zero] at h
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hB)
      · have he : (a - c) * F.a = 0 := by
          have h := hz.1
          simp only [squash_aux, if_neg hA, mul_zero, add_zero] at h
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hA)
    have hb : b = 0 := by
      by_cases hA : F.a = 0
      · simpa [squash_aux, hA] using hz.1
      · have h := hz.2.1
        simp only [squash_aux, if_neg hA, mul_one, hac] at h
        linarith
    have hct : c * t = 0 := by
      have h := hz.2.2
      simp only [hb, zero_mul, add_zero, hac, mul_add] at h
      linarith
    have hc : c = 0 := (mul_eq_zero.mp hct).resolve_right ht.ne'
    exact hab.elim (fun h => h (hac.trans hc)) (fun h => h hb)

private theorem squash_weight (F : Form) (hF : F.a ≠ 0 ∨ F.b ≠ 0)
    (t : ℝ) (ht : 0 < t) (p : Point) : (squash_frame F hF t ht).w.ev p = t + F.ev p := by
  unfold squash_frame Form.ev
  ring

private theorem squash_inj {P : Cloud} {F : Form} (hF : F.a ≠ 0 ∨ F.b ≠ 0)
    {t : ℝ} (ht : 0 < t) (hp : ∀ p ∈ P, 0 < F.ev p) :
    Set.InjOn (squash_frame F hF t ht).map (P : Set Point) := by
  intro x hx y hy he
  have hdx := (add_pos ht (hp x hx)).ne'
  have hdy := (add_pos ht (hp y hy)).ne'
  have hfst := congrArg Prod.fst he
  simp only [Frame.map, squash_weight] at hfst
  change F.ev x / (t + F.ev x) = F.ev y / (t + F.ev y) at hfst
  have hmul : (F.ev x - F.ev y) * t = 0 := calc
    _ = F.ev x * (t + F.ev y) - F.ev y * (t + F.ev x) := by ring
    _ = 0 := sub_eq_zero.mpr ((div_eq_div_iff hdx hdy).mp hfst)
  have hfxy : F.ev x = F.ev y := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ht.ne')
  have hsnd := congrArg Prod.snd he
  simp only [Frame.map, squash_weight, hfxy] at hsnd
  change (squash_aux F).ev x / (t + F.ev y) = (squash_aux F).ev y / (t + F.ev y) at hsnd
  have hgxy := (div_left_inj' hdy).mp hsnd
  by_cases hA : F.a = 0
  · have hB := hF.resolve_left (fun h => h hA)
    have h₁ : x.1 = y.1 := by simpa [squash_aux, hA, Form.ev] using hgxy
    have heq : F.b * (x.2 - y.2) = 0 := by
      simp only [Form.ev, h₁] at hfxy
      linarith
    exact Prod.ext h₁ (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hB))
  · have h₂ : x.2 = y.2 := by simpa [squash_aux, hA, Form.ev] using hgxy
    have heq : F.a * (x.1 - y.1) = 0 := by
      simp only [Form.ev, h₂] at hfxy
      linarith
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hA)) h₂

/-- The map version of the projective squash, for transporting subclouds. -/
theorem squash_bad_map {P : Cloud} {k l : ℕ} {f : Point → ℝ} (hb : Bad P k l)
    (hf : AffCoord f) (hp : ∀ p ∈ P, 0 < f p) {t : ℝ} (ht : 0 < t) :
    ∃ (e : Point → Point) (g : Point → ℝ), Set.InjOn e (P : Set Point) ∧
      Bad (P.image e) k l ∧ AffCoord g ∧ ∀ p, g (e p) = f p / (t + f p) := by
  classical
  obtain ⟨F, rfl⟩ := exists_form hf
  by_cases hF : F.a ≠ 0 ∨ F.b ≠ 0
  · have hl : 0 < l := by
      by_contra! h
      exact hb.1 ⟨1, 0, 0, ∅, Or.inl one_ne_zero, Finset.empty_subset _, by simpa using h, by simp⟩
    let W := squash_frame F hF t ht
    have hweight (p : Point) (hp' : p ∈ P) : 0 < W.w.ev p := by
      rw [squash_weight]
      exact add_pos ht (hp p hp')
    have hinj : Set.InjOn W.map (P : Set Point) := squash_inj hF ht hp
    refine ⟨W.map, Prod.fst, hinj, Frame.bad_image hl hweight hinj hb, ?_, ?_⟩
    · intro x y a b _
      rfl
    · intro p
      unfold Frame.map
      rw [squash_weight]
      rfl
  · push_neg at hF
    have he (p : Point) : F.ev p = F.c := by simp [Form.ev, hF.1, hF.2]
    refine ⟨id, fun _ => F.c / (t + F.c), fun _ _ _ _ h => h,
      by simpa only [Finset.image_id] using hb, ?_, ?_⟩
    · intro x y a b hab
      rw [← add_mul, hab, one_mul]
    · intro p
      rw [he]

/-- Squash a positive affine coordinate to f / (t + f) while preserving
badness, cardinality, and every filtered count of coordinate values. -/
theorem squash_bad {P : Cloud} {k l : ℕ} {f : Point → ℝ} (hb : Bad P k l)
    (hf : AffCoord f) (hp : ∀ p ∈ P, 0 < f p) {t : ℝ} (ht : 0 < t) :
    ∃ (Q : Cloud) (g : Point → ℝ), Bad Q k l ∧ AffCoord g ∧ Q.card = P.card ∧
      (∀ q ∈ Q, 0 < g q ∧ g q < 1) ∧ ∀ R : ℝ → Prop, ∀ [DecidablePred R],
        (Q.filter (fun q => R (g q))).card = (P.filter (fun p => R (f p / (t + f p)))).card := by
  classical
  obtain ⟨e, g, hinj, hbad, haff, hcoord⟩ := squash_bad_map hb hf hp ht
  refine ⟨P.image e, g, hbad, haff, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hq
    have hpos := hp p hp'
    rw [hcoord]
    refine ⟨div_pos hpos (add_pos ht hpos), (div_lt_iff₀ (add_pos ht hpos)).mpr ?_⟩
    linarith
  · intro R _
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · simp only [Function.comp_def, hcoord]
    · exact fun _ hx _ hy h => hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h

end BLBC
