import BLBC.Before
import BLBC.ThinRatios
import BLBC.Divide
import BLBC.RelativeFlat

open Filter Finset
namespace BLBC

theorem Earlier.disjoint {U : Ultrafilter ℕ} {A B : Clouds} {X : Heights}
    (h : Earlier U A B X) : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n) := by
  filter_upwards [h] with n hn using disjoint_left.mpr fun p hp hq => (hn p hp p hq).false

theorem joined_dense {k l : ℕ} {U : Ultrafilter ℕ} {P A B : Clouds} {X : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (ih : Threshold k l) (h : SpreadCloud U (k+1) l P X)
    (ha : Subcloud U A P) (hb : ∀ᶠ n in (U : Filter ℕ), ClosedIn (B n) (P n))
    (hla : Large U A) (hlb : Large U B) (ho : Earlier U A B X) :
    Triad U l A P B ∧ DenseTriples U A P B := by
  have hs : Subcloud U B P := hb.mono fun _ hn => hn.sub
  have ht := ambient_triad h.bound (h.bad.mono fun _ hn => hn.1) ha (sub_refl _ _) hs ho.disjoint
  obtain ⟨N,hN⟩ := ih
  have hh : ∀ S : Cloud, N+1 ≤ S.card → BigLine S l ∨ BigClique S k := fun S h' =>
    hN S (by omega)
  have hm := cross_mass hU (by omega : 1 ≤ N+1) hh h.bound h.bad ha hb ho.disjoint
  have hpos := (mul_pos ((mass_pos_iff hU ht.ha).mpr hla)
    ((mass_pos_iff hU ht.hc).mpr hlb)).trans_le hm
  exact ⟨ht,(triMass_pos_iff hU ht).mp (pos_of_mul_pos_right hpos (by positivity))⟩

theorem band_shift {p z q : Point} {X Y : Point → ℝ} (hx : AffCoord X) (hy : AffCoord Y)
    (hp : 0 < X p) (hq : 0 < X q) (hseg : z ∈ openSegment ℝ p q)
    (hr : X z ≤ 1/16 * X q) (hs : 0 < Y p) (hclose : |Y q| ≤ 3*Y p) :
    Y p ≤ 2*Y z ∧ 2*Y z ≤ 4*Y p := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
  rw [hx p q a b hab] at hr
  have hb' : b ≤ 1/16 := le_of_mul_le_mul_right
    ((le_add_of_nonneg_left (mul_nonneg ha.le hp.le)).trans hr) hq
  rw [hy p q a b hab]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hclose).1 hb.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hclose).2 hb.le
  have h₃ := mul_le_mul_of_nonneg_right hb' hs.le
  have h₄ := congrArg (fun x => x*Y p) hab
  dsimp only at h₄
  rw [div_mul_eq_mul_div, one_mul] at h₃
  constructor <;> linarith

theorem spread_band {k l : ℕ} {U : Ultrafilter ℕ} {P A B : Clouds} {X Y : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (ih : Threshold k l) (h : SpreadCloud U (k+1) l P X)
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n))
    (ha : Subcloud U A P) (hb : ∀ᶠ n in (U : Filter ℕ), ClosedIn (B n) (P n))
    (hla : Large U A) (hlb : Large U B) (ho : Earlier U A B X)
    (hcomp : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, 0 < Y n p ∧ ∀ q ∈ B n, |Y n q| ≤ 3*Y n p) :
    ∃ (D : Clouds) (d : ℕ → ℝ), Large U D ∧ Subcloud U D A ∧
      (∀ᶠ n in (U : Filter ℕ), 0 < d n ∧ ∀ p ∈ D n, Y n p ≤ d n ∧ d n ≤ 4*Y n p) := by
  obtain ⟨ht,hd⟩ := joined_dense hU ih h ha hb hla hlb ho
  obtain ⟨z,D,q,_,hl,hs,hq,hr⟩ := thin_ratios hU h ht ha (sub_refl _ _)
    (hb.mono fun _ hn => hn.sub) ho hd
  refine ⟨D,fun n => 2*Y n (z n),hl,hs,?_⟩
  filter_upwards [hr (1/16) (by norm_num),hq,hcomp,h.pos,h.aff,hy,hs,ha,hb,hl.card_ge hU 1]
    with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hn
  have hall (p : Point) (hp : p ∈ D n) : Y n p ≤ 2*Y n (z n) ∧ 2*Y n (z n) ≤ 4*Y n p := by
    obtain ⟨hqn,hseg⟩ := h₂ p hp
    obtain ⟨hp',hh⟩ := h₃ p (h₇ hp)
    exact band_shift h₅ h₆ (h₄ p (h₈ (h₇ hp))) (h₄ _ (h₉.sub hqn)) hseg
      (h₁ p hp).2 hp' (hh _ hqn)
  obtain ⟨p,hp⟩ := card_pos.mp hn
  exact ⟨(h₃ p (h₇ hp)).1.trans_le (hall p hp).1,hall⟩

theorem Large.either {U : Ultrafilter ℕ} {A B C : Clouds} (hl : Large U A)
    (h : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, p ∈ B n ∨ p ∈ C n) :
    Large U B ∨ Large U C := by
  classical
  obtain ⟨c,hc⟩ := hl
  have hall : ∀ᶠ n in (U : Filter ℕ), n ≤ (2*c)*(B n).card ∨ n ≤ (2*c)*(C n).card := by
    filter_upwards [h,hc] with n hn hm
    have hsub : A n ⊆ B n ∪ C n := fun p hp => mem_union.mpr (hn p hp)
    have h' := hm.trans (Nat.mul_le_mul_left c ((card_le_card hsub).trans (card_union_le _ _)))
    rw [Nat.mul_add] at h'
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  exact (Ultrafilter.eventually_or.mp hall).imp (fun h' => ⟨_,h'⟩) (fun h' => ⟨_,h'⟩)

theorem neg_aff {Y : Point → ℝ} (hy : AffCoord Y) : AffCoord (fun p => -Y p) := by
  intro p q a b hab
  dsimp only
  rw [hy p q a b hab]
  ring

end BLBC
