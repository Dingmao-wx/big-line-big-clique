import BLBC.Listed
import Mathlib.Order.Interval.Finset.Nat

noncomputable section

open Finset

namespace BLBC

/-- The weak cut at a point gives its position in the affine ordering. -/
def posRank (P : Cloud) (f : Point → ℝ) (x : Point) : ℕ :=
  (P.filter fun y => f y ≤ f x).card

private theorem pos_mono {P : Cloud} {f : Point → ℝ} {x y : Point} (h : f x ≤ f y) :
    posRank P f x ≤ posRank P f y :=
  card_le_card fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans h⟩

theorem pos_strict {P : Cloud} {f : Point → ℝ} {x y : Point}
    (_hx : x ∈ P) (hy : y ∈ P) (hlt : f x < f y) : posRank P f x < posRank P f y := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hzP, hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hzP, hzx.trans hlt.le⟩
  · intro he
    have hy' : y ∈ P.filter (fun z => f z ≤ f y) := mem_filter.mpr ⟨hy, le_rfl⟩
    have hyx : y ∈ P.filter (fun z => f z ≤ f x) := he ▸ hy'
    exact (not_le_of_gt hlt) (mem_filter.mp hyx).2

theorem pos_inj {P : Cloud} {f : Point → ℝ} (h : Set.InjOn f (P : Set Point)) :
    Set.InjOn (posRank P f) (P : Set Point) := by
  intro x hx y hy he
  apply h hx hy
  rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
  · exact ((pos_strict hx hy hlt).ne he).elim
  · exact heq
  · exact ((pos_strict hy hx hgt).ne he.symm).elim

theorem Listed.read {P : Cloud} {f : Point → ℝ} {u : ℤ → ℝ}
    (hr : Listed P f u) (h : Set.InjOn f (P : Set Point)) {x : Point} (hx : x ∈ P) :
    u (posRank P f x) = f x := by
  have hpos : 0 < posRank P f x :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩
  have hle : posRank P f x ≤ P.card := card_le_card (filter_subset _ _)
  obtain ⟨⟨p, hp, hpval⟩, _, hweak⟩ :=
    hr.at_rank h (j := (posRank P f x : ℤ)) (by omega) (by omega)
  have hpeq : (posRank P f p : ℤ) = (posRank P f x : ℤ) := by
    simpa only [posRank, hpval] using hweak
  have hpx := pos_inj h hp hx (Int.ofNat.inj hpeq)
  simpa only [hpx] using hpval.symm

/-- The contiguous ranks a+1 through b form a restriction of exactly b−a points. -/
theorem pos_block {P : Cloud} {f : Point → ℝ} {u : ℤ → ℝ}
    (hr : Listed P f u) (h : Set.InjOn f (P : Set Point)) (hf : AffCoord f)
    {a b : ℕ} (hle : a ≤ b) (hn : b ≤ P.card) :
    ∃ D : Cloud, ClosedIn D P ∧ D.card = b - a ∧
      ∀ p, p ∈ D ↔ p ∈ P ∧ a < posRank P f p ∧ posRank P f p ≤ b := by
  let D := P.filter fun p => a < posRank P f p ∧ posRank P f p ≤ b
  have hD (p : Point) : p ∈ D ↔ p ∈ P ∧ a < posRank P f p ∧ posRank P f p ≤ b :=
    mem_filter
  have hsub : D ⊆ P := filter_subset _ _
  have hDclosed : ClosedIn D P := by
    refine ⟨hsub, ?_⟩
    intro x y z hx hy hz hseg
    obtain ⟨_, hxa, hxb⟩ := (hD x).mp hx
    obtain ⟨_, hya, hyb⟩ := (hD y).mp hy
    have hbetween := coord_between hf hseg
    apply (hD z).mpr
    rcases le_total (f x) (f y) with hxy | hyx
    · rw [min_eq_left hxy, max_eq_right hxy] at hbetween
      exact ⟨hz, hxa.trans_le (pos_mono hbetween.1), (pos_mono hbetween.2).trans hyb⟩
    · rw [min_eq_right hyx, max_eq_left hyx] at hbetween
      exact ⟨hz, hya.trans_le (pos_mono hbetween.1), (pos_mono hbetween.2).trans hxb⟩
  have himage : D.image (posRank P f) = Ioc a (a + (b - a)) := by
    rw [Nat.add_sub_of_le hle]
    ext j
    simp only [mem_image, mem_Ioc, hD]
    constructor
    · rintro ⟨p, ⟨_, hpa, hpb⟩, rfl⟩
      exact ⟨hpa, hpb⟩
    · rintro ⟨hja, hjb⟩
      obtain ⟨⟨p, hp, hpval⟩, _, hweak⟩ :=
        hr.at_rank h (j := (j : ℤ)) (by omega) (by omega)
      have hj : (posRank P f p : ℤ) = (j : ℤ) := by
        simpa only [posRank, hpval] using hweak
      have hpj := Int.ofNat.inj hj
      exact ⟨p, ⟨hp, by rw [hpj]; exact ⟨hja, hjb⟩⟩, hpj⟩
  have hinj : Set.InjOn (posRank P f) (D : Set Point) := (pos_inj h).mono hsub
  refine ⟨D, hDclosed, ?_, hD⟩
  rw [← card_image_of_injOn hinj, himage, Nat.card_Ioc, Nat.add_sub_cancel_left]

end BLBC
