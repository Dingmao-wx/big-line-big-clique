import BLBC.Pigeon
import BLBC.Center

open Finset
noncomputable section
namespace BLBC

/-- A collection of well-inside markers on opposite sides of a fixed
vertical separation replaces the conditional product-measure step. -/
theorem crowded_box {P D : Cloud} {x y : Point → ℝ} {m T L : ℕ} {ε : ℝ} {p : Point}
    (he : 0 < ε) (hD : D ⊆ P) (hc : InteriorPoint P x y m T L ε p)
    (hl : T+L ≤ (D.filter (fun q => x q < x p ∧ |y q - y p| ≤ ε)).card)
    (hr : T+L ≤ (D.filter (fun q => x p < x q ∧ |y q - y p| ≤ ε)).card) :
    ∃ a b c d, RichBox m (2*m+1) T P x y a b c d := by
  obtain ⟨a,b,c,d,hab,hs,hp,hc,hd,hcenter,hdown,hup⟩ := hc
  have hcnt : (flatBox P x y a b c d).card = 2*m+1 := by
    simpa only [slab,flatBox,filter_filter] using hcenter
  refine ⟨a,b,c,d,hab,by linarith,by omega,hcnt.le,?_,?_,?_,?_⟩
  · have hsub : D.filter (fun q => x q < x p ∧ |y q-y p| ≤ ε) ⊆
        (P.filter fun q => x q < a ∧ c ≤ y q ∧ y q ≤ d) ∪ slab P x a b := by
      intro q hq
      obtain ⟨hq,hx,hy⟩ := mem_filter.mp hq
      rcases lt_or_ge (x q) a with ht|ht
      · have hh := abs_le.mp hy
        exact mem_union_left _ (mem_filter.mpr ⟨hD hq,ht,by linarith,by linarith⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨hD hq,ht,hx.le.trans (mem_filter.mp hp).2.2⟩)
    have h := hl.trans ((card_le_card hsub).trans (card_union_le _ _))
    omega
  · have hsub : D.filter (fun q => x p < x q ∧ |y q-y p| ≤ ε) ⊆
        (P.filter fun q => b < x q ∧ c ≤ y q ∧ y q ≤ d) ∪ slab P x a b := by
      intro q hq
      obtain ⟨hq,hx,hy⟩ := mem_filter.mp hq
      rcases lt_or_ge b (x q) with ht|ht
      · have hh := abs_le.mp hy
        exact mem_union_left _ (mem_filter.mpr ⟨hD hq,ht,by linarith,by linarith⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨hD hq,(mem_filter.mp hp).2.1.trans hx.le,ht⟩)
    have h := hr.trans ((card_le_card hsub).trans (card_union_le _ _))
    omega
  · simpa only [slab,filter_filter,and_comm] using hdown
  · simpa only [slab,filter_filter,and_comm] using hup

theorem center_bound {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) :
    ∃ T : ℕ, ∀ (B ε : ℝ) (_ : 0 < ε) (L : ℕ), ∃ H : ℕ,
      ∀ (P D : Cloud) (x y : Point → ℝ), Controlled m K P →
        AffCoord x → AffCoord y → Set.InjOn x (P : Set Point) → D ⊆ P →
        (∀ p ∈ D, |y p| ≤ B) →
        (∀ p ∈ D, InteriorPoint P x y m T L ε p) → D.card < H := by
  obtain ⟨T,ht⟩ := box_bound hm hk (2*m+1)
  refine ⟨T,?_⟩
  intro B ε he L
  obtain ⟨H,hH⟩ := pigeon_middle B ε he (T+L)
  refine ⟨H,?_⟩
  intro P D x y hc hx hy hj hs hb hi
  by_contra! hmany
  obtain ⟨p,hp,hl,hr⟩ := hH D hmany x y (hj.mono hs) hb
  obtain ⟨a,b,c,d,hbox⟩ := crowded_box he hs (hi p hp) hl hr
  exact ht P hc x y hx hy a b c d hbox

/-- Uniform bound on the number of disjoint crossing slabs of bounded size.
Their centers have distinct abscissae and the ambient blockers never change. -/
theorem crossing_bound {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ (B c d : ℝ) (_ : c < d) (L : ℕ) (_ : 0 < L),
      ∃ H : ℕ, ∀ (P : Cloud) (x y : Point → ℝ), Controlled m K P →
      AffCoord x → AffCoord y → Set.InjOn x (P : Set Point) → Set.InjOn y (P : Set Point) →
      (∀ p ∈ P, |y p| ≤ B) → ∀ (I : Finset (ℝ × ℝ)),
      (∀ z ∈ I, Crossing P x y c d q L z.1 z.2) →
      (∀ z ∈ I, ∀ w ∈ I, z ≠ w → Disjoint (slab P x z.1 z.2) (slab P x w.1 w.2)) →
      I.card < H := by
  classical
  obtain ⟨T,hT⟩ := center_bound hm hk
  refine ⟨T+3*m+2,by omega,?_⟩
  intro B c d hcd L hL
  have hk0 : 0 < K := by linarith
  let ε := (d-c)/((L:ℝ)*K)
  obtain ⟨H,hH⟩ := hT B ε (div_pos (sub_pos.mpr hcd) (mul_pos (by positivity) hk0)) L
  refine ⟨H,?_⟩
  intro P x y hc hx hy hj hj' hb I hI hdis
  let D := P.filter (InteriorPoint P x y m T L ε)
  have hcnt : D.card < H := hH P D x y hc hx hy hj (filter_subset _ _)
    (fun p hp => hb p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)
  have hchoose (z : ℝ × ℝ) (hz : z ∈ I) :
      ∃ p ∈ slab P x z.1 z.2, InteriorPoint P x y m T L ε p :=
    crossing_has_center hm hk hc hx hy hj' hcd (hI z hz)
  choose! f hf hcenter using hchoose
  have hle : I.card ≤ D.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp (hf z hz)).1,hcenter z hz⟩
    · intro z hz w hw he
      by_contra hne
      have ha := hf z hz
      rw [he] at ha
      exact disjoint_left.mp (hdis z hz w hw hne) ha (hf w hw)
  exact hle.trans_lt hcnt

end BLBC

