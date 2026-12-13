import BLBC.Horizontal

namespace BLBC
open Filter

theorem RegularOn.positive {U : Ultrafilter ℕ} {A : Clouds} {F : Frames}
    (hr : RegularOn U F A) : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, 0 < (F n).w.ev p := by
  obtain ⟨d, hd, hreg⟩ := hr
  filter_upwards [hd, hreg (1 / 2) (by norm_num)] with n hdn hn p hp
  have hlow := (abs_le.mp (hn p hp)).1
  have hratio : 0 < (F n).w.ev p / d n := by linarith
  simpa only [zero_mul] using (lt_div_iff₀ hdn).mp hratio

private theorem affine_formula {f : Point → ℝ} (hf : AffCoord f) (p : Point) :
    f p = (f (1, 0) - f 0) * p.1 + (f (0, 1) - f 0) * p.2 + f 0 := by
  have hscale (a : ℝ) (q : Point) : f (a • q) = a * f q + (1 - a) * f 0 := by
    simpa only [smul_zero, add_zero] using hf q 0 a (1 - a) (by ring)
  have hadd (q r : Point) : f (q + r) = f q + f r - f 0 := by
    have hmid := hf q r (1 / 2) (1 / 2) (by norm_num)
    have h := hscale 2 ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • r)
    rw [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_smul, one_smul] at h
    linarith
  have hp : p = p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point) := by
    apply Prod.ext <;> simp [smul_eq_mul]
  calc
    _ = f (p.1 • ((1, 0) : Point) + p.2 • ((0, 1) : Point)) := congrArg f hp
    _ = _ := by rw [hadd, hscale, hscale]; ring

/-- The affine cluster property passes through an eventually injective
projective transformation whose denominator is asymptotically constant
relative to a positive scale. -/
theorem transfer_atomic {U : Ultrafilter ℕ} {A : Clouds} {F : Frames}
    (ha : AtomicOn U A) (hr : RegularOn U F A)
    (hinj : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (F n).map (A n : Set Point)) :
    AtomicOn U (mapped F A) := by
  classical
  intro D hlarge hsub f hfa hfb
  let E (n : ℕ) : Cloud := (A n).filter (fun p => (F n).map p ∈ D n)
  have hEA : Subcloud U E A := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hEL : Large U E := by
    obtain ⟨c, hc⟩ := hlarge
    refine ⟨c, ?_⟩
    filter_upwards [hc, hsub] with n hn hD
    have hsub' : D n ⊆ (E n).image (F n).map := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hD hp)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hp⟩, rfl⟩
    exact hn.trans (Nat.mul_le_mul_left _ ((Finset.card_le_card hsub').trans Finset.card_image_le))
  have hpositive := hr.positive
  obtain ⟨d, hd, hreg⟩ := hr
  obtain ⟨M, hM⟩ := hfb
  let C := max M 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let g (n : ℕ) (p : Point) : ℝ :=
    ((f n (1, 0) - f n 0) * (F n).f.ev p + (f n (0, 1) - f n 0) * (F n).g.ev p +
      f n 0 * (F n).w.ev p) / d n
  have hga : ∀ᶠ n in (U : Filter ℕ), AffCoord (g n) := Eventually.of_forall (fun n => by
    intro p q a b hab
    simp only [g, (F n).f.aff p q a b hab, (F n).g.aff p q a b hab, (F n).w.aff p q a b hab]
    ring)
  have hid (n : ℕ) (p : Point) (hfn : AffCoord (f n)) (hdn : 0 < d n)
      (hw : 0 < (F n).w.ev p) : g n p = ((F n).w.ev p / d n) * f n ((F n).map p) := by
    rw [affine_formula hfn ((F n).map p)]
    simp only [g, Frame.map]
    field_simp [hdn.ne', hw.ne']
    ring
  have herr (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ E n,
      |g n p - f n ((F n).map p)| ≤ ε := by
    filter_upwards [hfa, hd, hpositive, hM, hreg (ε / C) (div_pos hε hC)]
      with n hfn hdn hwn hMn hregn p hp
    obtain ⟨hpA, hpD⟩ := Finset.mem_filter.mp hp
    rw [hid n p hfn hdn (hwn p hpA), ← sub_one_mul, abs_mul]
    calc
      _ ≤ (ε / C) * C := mul_le_mul (hregn p hpA) ((hMn _ hpD).trans (le_max_left _ _))
        (abs_nonneg _) (div_nonneg hε.le hC.le)
      _ = ε := div_mul_cancel₀ _ hC.ne'
  have hgb : ∃ G : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ E n, |g n p| ≤ G := by
    refine ⟨1 + M, ?_⟩
    filter_upwards [herr 1 zero_lt_one, hM] with n hnear hMn p hp
    have hpD := (Finset.mem_filter.mp hp).2
    have htriangle := abs_sub_le (g n p) (f n ((F n).map p)) 0
    simp only [sub_zero] at htriangle
    exact htriangle.trans (add_le_add (hnear p hp) (hMn _ hpD))
  obtain ⟨B, hBL, hBE, x, hBcluster⟩ := ha E hEL hEA g hga hgb
  refine ⟨mapped F B, ?_, ?_, x, ?_⟩
  · obtain ⟨c, hc⟩ := hBL
    refine ⟨c, ?_⟩
    filter_upwards [hc, hinj, hBE] with n hn hInj hB
    have hinjB : Set.InjOn (F n).map (B n : Set Point) := fun _ hp _ hq he =>
      hInj ((Finset.mem_filter.mp (hB hp)).1) ((Finset.mem_filter.mp (hB hq)).1) he
    change n ≤ c * ((B n).image (F n).map).card
    rw [Finset.card_image_of_injOn hinjB]
    exact hn
  · filter_upwards [hBE] with n hn p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp (hn hq)).2
  · intro ε hε
    have hε₂ : 0 < ε / 2 := by positivity
    filter_upwards [herr (ε / 2) hε₂, hBcluster (ε / 2) hε₂, hBE] with n he hg hn p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    calc
      _ ≤ |f n ((F n).map q) - g n q| + |g n q - x| := abs_sub_le _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (by rw [abs_sub_comm]; exact he q (hn hq)) (hg q hq)
      _ = ε := by ring

end BLBC
