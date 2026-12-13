import BLBC.BlockBound
import BLBC.LevelBlocks
import BLBC.PairBins
import BLBC.Untie
import BLBC.FanMap

open Finset
noncomputable section
namespace BLBC

theorem transfer_blocks {P : Cloud} {x y f : Point → ℝ} {c d : ℝ} {q L : ℕ}
    (hq : 2 ≤ q) (hinj : Set.InjOn f (P : Set Point))
    (hord : ∀ p ∈ P, ∀ r ∈ P, x p < x r → f p < f r) (I : Finset (ℝ × ℝ))
    (hI : ∀ z ∈ I, Crossing P x y c d q L z.1 z.2)
    (hdis : ∀ z ∈ I, ∀ w ∈ I, z ≠ w → Disjoint (slab P x z.1 z.2) (slab P x w.1 w.2)) :
    ∃ J : Finset (ℝ × ℝ), J.card = I.card ∧ (∀ z ∈ J, Crossing P f y c d q L z.1 z.2) ∧
      (∀ z ∈ J, ∀ w ∈ J, z ≠ w → Disjoint (slab P f z.1 z.2) (slab P f w.1 w.2)) := by
  classical
  have size (z) (hz : z ∈ I) : 1 < (slab P x z.1 z.2).card :=
    hq.trans (((hI z hz).2.2.1).trans (card_filter_le _ _))
  have pick (z) (hz : z ∈ I) :
      ∃ w : ℝ × ℝ, w.1 < w.2 ∧ slab P f w.1 w.2 = slab P x z.1 z.2 := by
    obtain ⟨p,hp,r,hr,hpr⟩ := one_lt_card.mp (size z hz)
    have hne : f p ≠ f r := fun h => hpr (hinj (mem_filter.mp hp).1 (mem_filter.mp hr).1 h)
    obtain ⟨a,b,hab,he⟩ := refine_slabs hord hp hr hne
    exact ⟨(a,b),hab,he⟩
  choose! g hg he using pick
  refine ⟨I.image g,card_image_of_injOn ?_,?_,?_⟩
  · intro z hz w hw heq
    by_contra hne
    obtain ⟨p,hp,r,_,_⟩ := one_lt_card.mp (size z hz)
    apply disjoint_left.mp (hdis z hz w hw hne) hp
    rw [← he w hw,← heq,he z hz]
    exact hp
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine ⟨hg _ hw,?_⟩
    rw [he _ hw]
    exact (hI _ hw).2
  · intro z hz w hw hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    rw [he i hi,he j hj]
    exact hdis _ hi _ hj (fun h => hne (congrArg g h))

/-- Uniform bound on the number of distinct levels carrying a separated pair
when the cloud is at most D times as large as the set of levels. -/
theorem vertical_bound {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K)
    (B d : ℝ) (hd : 0 < d) (D : ℕ) (hD : 0 < D) :
    ∃ H : ℕ, ∀ (P : Cloud) (x y : Point → ℝ) (S : Finset ℝ), Controlled m K P →
    AffCoord x → AffCoord y → Set.InjOn y (P : Set Point) → (∀ p ∈ P, |y p| ≤ B) →
    P.card ≤ D*S.card →
    (∀ t ∈ S, ∃ p ∈ P, ∃ q ∈ P, x p = t ∧ x q = t ∧ d ≤ y q-y p) → S.card ≤ H := by
  classical
  obtain ⟨q,hq,hbound⟩ := crossing_bound hm hk
  obtain ⟨J,hJ,hbins⟩ := pair_bins B d hd
  let E := D*J.card
  have hE : 1 ≤ E := Nat.mul_pos hD hJ
  have hL : 0 < 4*E*q := by have : 0 < q := by omega
                            have : 0 < E := hE
                            positivity
  choose H hH using fun a : ℝ => hbound B a (a+d/2) (by linarith) (4*E*q) hL
  refine ⟨J.card*((2*J.sup H+2)*q),?_⟩
  intro P x y S hc hx hy hj hb hdens hpair
  obtain ⟨a,ha,R,hsize,_,hp⟩ := hbins P x y S hb hpair
  have hmass : P.card ≤ E*R.card := by
    unfold E
    rw [Nat.mul_assoc]
    exact hdens.trans (Nat.mul_le_mul_left _ hsize)
  by_cases hlarge : (2*H a+2)*q ≤ R.card
  · obtain ⟨I,hi,hs,hdis⟩ := level_blocks hq hE R hlarge hmass hp
    obtain ⟨f,hf,hfi,hfo⟩ := refine_order P hx
    obtain ⟨W,hw,hw',hd'⟩ := transfer_blocks hq hfi hfo I hs hdis
    have hh := hH a P f y hc hf hy hfi hj hb W hw' hd'
    omega
  · have hn : H a ≤ J.sup H := Finset.le_sup ha
    have hr := (not_le.mp hlarge).le.trans (Nat.mul_le_mul_right q
      (show 2*H a+2 ≤ 2*J.sup H+2 by omega))
    exact hsize.trans (Nat.mul_le_mul_left _ hr)

end BLBC

