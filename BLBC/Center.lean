import BLBC.BoxBound

noncomputable section
open Finset
namespace BLBC

def InteriorPoint (P : Cloud) (x y : Point → ℝ) (m T L : ℕ) (ε : ℝ) (p : Point) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ (slab P x a b).card ≤ L ∧ p ∈ slab P x a b ∧
    c ≤ y p - ε ∧ y p + ε ≤ d ∧
    ((slab P x a b).filter fun w => c ≤ y w ∧ y w ≤ d).card = 2*m+1 ∧
    T ≤ ((slab P x a b).filter fun w => y w < c).card ∧
    T ≤ ((slab P x a b).filter fun w => d < y w).card

theorem crossing_has_center {P : Cloud} {m T L : ℕ} {K c d a b : ℝ} {x y : Point → ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ K) (hc : Controlled m K P)
    (hx : AffCoord x) (hy : AffCoord y) (hinj : Set.InjOn y (P : Set Point))
    (hcd : c < d) (h : Crossing P x y c d (T+3*m+2) L a b) :
    ∃ p ∈ slab P x a b, InteriorPoint P x y m T L ((d-c)/((L:ℝ)*K)) p := by
  obtain ⟨hab,hs,hl,hh⟩ := h
  have hcl := slab_closed P hx a b
  obtain ⟨u,hu,hcomp⟩ := hc _ hcl y hy
  obtain ⟨j,hj,hj',hg,hg'⟩ := block_gap hm hk hcd hs hu hcomp hl hh
  have hsy : Set.InjOn y (slab P x a b : Set Point) := hinj.mono hcl.sub
  obtain ⟨⟨p,hp,he⟩,_⟩ := hu.at_rank hsy (j:=j) (by omega) (by omega)
  exact ⟨p,hp,a,b,u (j-m),u (j+m),hab,hs,hp,by rw [he]; linarith,
    by rw [he]; linarith,hu.middle hsy hj hj'⟩

end BLBC

