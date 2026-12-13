import BLBC.Fit
import BLBC.Small
import BLBC.EqualLevel
import BLBC.Mass
import Mathlib.Data.Finset.Powerset

noncomputable section

open Filter Finset Topology

namespace BLBC

private theorem height_affine_formula {f : Point → ℝ} (hf : AffCoord f) (p : Point) :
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

private theorem fit_middle_height {k l m : ℕ} {P : Cloud} {X : Point → ℝ}
    (hb : Bad P k l) (hX : AffCoord X) (hnc : ∃ p q, X p ≠ X q)
    (hm : 0 < m) (hlm : l ≤ m) (hmP : m ≤ P.card) :
    ∃ H : Point → ℝ, (AffCoord H ∧ ∃ p q, H p ≠ H q) ∧
      m ≤ (P.filter (fun p => |H p| ≤ 1)).card ∧
      ∀ s t : ℝ, (P.filter (fun p => |H p - s * X p - t| < 1 / 4)).card < m := by
  classical
  let a := X (1, 0) - X 0
  let b := X (0, 1) - X 0
  have hform (p : Point) : X p = a * p.1 + b * p.2 + X 0 := height_affine_formula hX p
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    obtain ⟨p, q, hpq⟩ := hnc
    exact hpq (by rw [hform p, hform q, h.1, h.2]; simp)
  let Y : Point → ℝ := if a = 0 then Prod.fst else Prod.snd
  have hY : AffCoord Y := by
    by_cases h : a = 0 <;> simp only [Y, h, if_true, if_false] <;> intro p q r s hrs <;> rfl
  let e := if a = 0 then -b else a
  have he : e ≠ 0 := by
    by_cases h : a = 0
    · simpa [e, h] using hab.resolve_left (by simp [h])
    · simp [e, h]
  let w : Point := (-b, a)
  have hXw : X w = X 0 := by rw [hform w]; dsimp [w]; ring
  have hYw : Y w ≠ Y 0 := by
    by_cases h : a = 0
    · simpa [Y, w, e, h] using he
    · simp [Y, w, h]
  have hdet (x y z : Point) :
      (Y z - Y x) * (X y - X x) - (Y y - Y x) * (X z - X x) = e * area x y z := by
    rw [hform x, hform y, hform z]
    by_cases h : a = 0 <;> simp only [Y, e, h, if_true, if_false, area] <;> ring
  let F := P.powersetCard m
  have hF : F.Nonempty := by
    obtain ⟨D, hD, hcard⟩ := exists_subset_card_eq hmP
    exact ⟨D, mem_powersetCard.mpr ⟨hD, hcard⟩⟩
  have hfamily (D : Cloud) (hD : D ∈ F) : D ⊆ P ∧
      ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, X x ≠ X y ∧
        (Y z - Y x) * (X y - X x) ≠ (Y y - Y x) * (X z - X x) := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hD
    obtain ⟨x, hx⟩ := card_pos.mp (hcard.symm ▸ hm)
    have hvar : ∃ y ∈ D, X x ≠ X y := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      have hlevel : D ⊆ P.filter (fun p => X p = X x) :=
        fun p hp => mem_filter.mpr ⟨hsub hp, (h p hp).symm⟩
      exact (not_lt_of_ge (hlm.trans (hcard ▸ card_le_card hlevel))) (level_bound hb hX hnc _)
    obtain ⟨y, hy, hxy⟩ := hvar
    have hex : ∃ z ∈ D, area x y z ≠ 0 := by
      apply Classical.byContradiction
      intro h
      push_neg at h
      exact hb.1 ((line_of_area hsub (fun heq => hxy (congrArg X heq)) h).mono (hcard.symm ▸ hlm))
    obtain ⟨z, hz, harea⟩ := hex
    refine ⟨hsub, x, hx, y, hy, z, hz, hxy, sub_ne_zero.mp ?_⟩
    rw [hdet]
    exact mul_ne_zero he harea
  obtain ⟨s, t, d, hd, ⟨D, hD, hcover⟩, hmin⟩ := fit_band P X Y F hF hfamily
  let H (p : Point) := (Y p - s * X p - t) / d
  have hHa : AffCoord H := by
    intro p q u v huv
    dsimp only [H]
    rw [hY _ _ _ _ huv, hX _ _ _ _ huv, show u = 1 - v by linarith only [huv]]
    simp only [div_eq_mul_inv]
    ring
  have hHne : ∃ p q, H p ≠ H q := by
    refine ⟨w, 0, fun h => hYw ?_⟩
    have hh := (div_left_inj' hd.ne').mp h
    rw [hXw] at hh
    linarith only [hh]
  obtain ⟨hDP, hcardD⟩ := mem_powersetCard.mp hD
  have hcovered : D ⊆ P.filter (fun p => |H p| ≤ 1) := by
    intro p hp
    refine mem_filter.mpr ⟨hDP hp, ?_⟩
    dsimp only [H]
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact hcover p hp
  refine ⟨H, ⟨hHa, hHne⟩, hcardD ▸ card_le_card hcovered, ?_⟩
  intro u v
  apply lt_of_not_ge
  intro h
  let E := P.filter (fun p => |H p - u * X p - v| < 1 / 4)
  obtain ⟨D', hD'E, hD'card⟩ := exists_subset_card_eq h
  have hD' : D' ∈ F := mem_powersetCard.mpr ⟨hD'E.trans (filter_subset _ _), hD'card⟩
  obtain ⟨p, hp, hlarge⟩ := hmin (s + d * u) (t + d * v) D' hD'
  have hsmall := (mem_filter.mp (hD'E hp)).2
  have heq : Y p - (s + d * u) * X p - (t + d * v) = d * (H p - u * X p - v) := by
    dsimp only [H]
    field_simp [hd.ne']
    ring
  rw [heq, abs_mul, abs_of_pos hd] at hlarge
  have hl := mul_lt_mul_of_pos_left hsmall hd
  linarith only [hlarge, hl]

/-- A height obtained by fitting half-sized subclouds has substantial bounded
mass, while no affine shift of it packs more than half the mass into a thin band. -/
theorem median_height {P : Clouds} {X : Heights} {k l : ℕ} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (hpm : 0 < mass U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ ∃ p q, X n p ≠ X n q) :
    ∃ H : Heights, (∀ᶠ n in (U : Filter ℕ), AffCoord (H n) ∧ ∃ p q, H n p ≠ H n q) ∧
      mass U P / 4 ≤ mass U (fun n => (P n).filter (fun p => |H n p| ≤ 1)) ∧
      ∀ s t : ℝ, mass U (fun n => (P n).filter (fun p => |H n p - s * X n p - t| < 1 / 4)) ≤
        mass U P / 2 := by
  classical
  let m (n : ℕ) := (P n).card / 2
  obtain ⟨c, hc⟩ := (mass_pos_iff hU hp).mp hpm
  have hsize : ∀ᶠ n in (U : Filter ℕ), 2 * max l 2 ≤ (P n).card := by
    filter_upwards [hc, (eventually_ge_atTop ((c + 1) * (2 * max l 2))).filter_mono hU] with n hn hidx
    exact Nat.le_of_mul_le_mul_left
      (hidx.trans (hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ c)))) (Nat.succ_pos c)
  let good (n : ℕ) (H : Point → ℝ) : Prop :=
    (AffCoord H ∧ ∃ p q, H p ≠ H q) ∧
      m n ≤ ((P n).filter (fun p => |H p| ≤ 1)).card ∧
      ∀ s t : ℝ, ((P n).filter (fun p => |H p - s * X n p - t| < 1 / 4)).card < m n
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ H, good n H := by
    filter_upwards [hb, hx, hsize] with n hbn hxn hsn
    have hl : l ≤ max l 2 := le_max_left _ _
    have htwo : 2 ≤ max l 2 := le_max_right _ _
    exact fit_middle_height hbn hxn.1 hxn.2
      (m := m n) (by dsimp only [m]; omega) (by dsimp only [m]; omega) (by dsimp only [m]; omega)
  let H : Heights := fun n => Classical.epsilon (good n)
  have hgood : ∀ᶠ n in (U : Filter ℕ), good n (H n) :=
    hex.mono fun _ hn => Classical.epsilon_spec hn
  refine ⟨H, hgood.mono (fun _ hn => hn.1), ?_, ?_⟩
  · let core : Clouds := fun n => (P n).filter (fun p => |H n p| ≤ 1)
    have hsub : Subcloud U core P := Eventually.of_forall fun _ => filter_subset _ _
    apply le_of_tendsto_of_tendsto ((mass_tendsto hp).div_const 4) (mass_tendsto (hp.mono hsub))
    filter_upwards [hgood, hsize] with n hn hsize
    have htwo : 2 ≤ max l 2 := le_max_right _ _
    have hcard : (P n).card ≤ 4 * (core n).card := by
      have hlow : m n ≤ (core n).card := hn.2.1
      dsimp only [m] at hlow
      omega
    change ((P n).card : ℝ) / n / 4 ≤ ((core n).card : ℝ) / n
    rw [div_right_comm]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast (by rw [Nat.mul_comm]; exact hcard)
  · intro s t
    let narrow : Clouds := fun n => (P n).filter (fun p => |H n p - s * X n p - t| < 1 / 4)
    have hsub : Subcloud U narrow P := Eventually.of_forall fun _ => filter_subset _ _
    apply le_of_tendsto_of_tendsto (mass_tendsto (hp.mono hsub)) ((mass_tendsto hp).div_const 2)
    filter_upwards [hgood] with n hn
    have hlt : (narrow n).card < m n := hn.2.2 s t
    have hcard : (narrow n).card * 2 ≤ (P n).card := by
      dsimp only [m] at hlt
      omega
    change ((narrow n).card : ℝ) / n ≤ ((P n).card : ℝ) / n / 2
    rw [div_right_comm ((P n).card : ℝ)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast hcard)

end BLBC
