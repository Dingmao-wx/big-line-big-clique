import BLBC.OuterEdges
import BLBC.GapRatio
import BLBC.SampleLimit

namespace BLBC
open Finset

theorem sample_edges {P : Cloud} {X Y : Point → ℝ} {k l N F w s u L : ℕ} {M : ℝ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hb : Bad P (k+1) l) (hx : AffCoord X) (hi : Set.InjOn X (P : Set Point))
    (hy : AffCoord Y) (hc : Colorful P X Y F u) (hp : ∀ p ∈ P, 0 < X p)
    (hm : 1 ≤ M) (hbd : ∀ p ∈ P, |Y p| ≤ M) (hsp : ScaleSparse P X (16*M) L)
    (hu : 1 ≤ u) (hs : 1 ≤ s) (hw : 8*s*u ≤ w) (hsize : 8*w ≤ P.card)
    (hLu : L ≤ u)
    (hquota : ∀ a b e : ℕ, w ≤ F*a → u ≤ F*b → b ≤ u →
      a*(b/N) ≤ l*e + l*b*(8*s*u) + l*P.card*L →
      0 < e ∧ 8*(P.card+2*s*(l*u))*P.card ≤ s^2*e)
    (hspan : ∀ x∈P, ∀ y∈P, posRank P X x = 2*w → posRank P X y = 3*w →
      ∀ d : ℝ, 0 < d → 8*s^2 * ((rankWindow P X 0 (2*w)).filter
        fun p => d ≤ X p ∧ X p ≤ (16*M)^2 * (X y / X x)^2 * d).card ≤ P.card) : False := by
  classical
  have hw' : 1 ≤ w := (Nat.mul_pos (Nat.mul_pos (by decide) hs) hu).trans_le hw
  obtain ⟨x,hxP,hxr⟩ := pos_at hi (2*w) (by omega) (by omega)
  obtain ⟨y,hyP,hyr⟩ := pos_at hi (3*w) (by omega) (by omega)
  have hx₀ := hp x hxP
  have hy₀ := hp y hyP
  let T := 16*M*(X y/X x)
  have hT : 0 < T := by unfold T; positivity
  let R (z z' : Point) := z' ∈ rankWindow P X 0 (2*w) ∧ X z ≤ T*X z' ∧ X z' ≤ T*X z
  have hR (z : Point) (hz : z∈P) : 8*s^2*(P.filter fun z' => R z z').card ≤ P.card := by
    apply le_trans _ (hspan x hxP y hyP hxr hyr (X z/T) (div_pos (hp z hz) hT))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro z' h
    obtain ⟨hmem,h₁,h₂⟩ := (mem_filter.mp h).2
    refine mem_filter.mpr ⟨hmem,(div_le_iff₀ hT).mpr (by rwa [mul_comm]),h₂.trans ?_⟩
    rw [← mul_pow]
    change T*X z ≤ T^2*(X z/T)
    exact le_of_eq (by field_simp; ring)
  have h4 : ScaleSparse P X 4 L := by
    intro d hd
    apply le_trans _ (hsp d hd)
    apply card_le_card
    intro p h
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)⟩
  choose! E a b ha hb' hbu hcount hleft hright he using
    outer_edges ih hb hx hi hy hc hp h4 hu hs hw hsize
  let W (i : ℕ) := rankWindow P X (2*w+2*i*u) (2*w+2*i*u+u)
  have hqxy (i : ℕ) (hi' : i < 4*s) (q : Point) (hq : q ∈ W i) : X x ≤ X q ∧ X q ≤ X y := by
    obtain ⟨hq',h₁,h₂⟩ := mem_rankWindow.mp hq
    have hle : (2*i+1)*u ≤ 8*s*u := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,one_mul] at hle
    refine ⟨(pos_lt_ev (by omega : posRank P X x < posRank P X q)).le,?_⟩
    apply le_of_not_gt
    intro hlt
    have := pos_strict hyP hq' hlt
    omega
  have hout (i j : ℕ) (hij : i < j) (q r : Point) (hq : q ∈ W i) (hr : r ∈ W j) :
      16*M*X q < X r := by
    obtain ⟨hq',_,h₁⟩ := mem_rankWindow.mp hq
    obtain ⟨hr',h₂,_⟩ := mem_rankWindow.mp hr
    apply rank_ratio hsp hq' hr' (hp q hq')
    have ht := Nat.mul_le_mul_right u (show 2*i+2 ≤ 2*j by omega)
    rw [Nat.add_mul] at ht
    omega
  apply sample_limit hs ⟨x,hxP⟩ E (l*u) Y R hR
  · intro i hmem
    have hi' := mem_range.mp hmem
    obtain ⟨hpos,hbnd⟩ := hquota _ _ _ (ha i hi') (hb' i hi') (hbu i hi') (hcount i hi')
    refine ⟨?_,card_pos.mp hpos,hleft i hi',hright i hi',hbnd⟩
    intro e he'
    obtain ⟨h₁,h₂,_⟩ := he i hi' e he'
    exact mem_product.mpr ⟨h₁,(mem_rankWindow.mp h₂).1⟩
  · intro i hi' j hj' hij e he' f hf' hdiff
    have hi₀ := mem_range.mp hi'
    have hj₀ := mem_range.mp hj'
    obtain ⟨hep,hez,hel,hex,q,hq,hqh,hqs⟩ := he i hi₀ e he'
    obtain ⟨hfp,hfz,hfl,hfx,r,hr,hrh,hrs⟩ := he j hj₀ f hf'
    have hq' := (mem_rankWindow.mp hq).1
    have hr' := (mem_rankWindow.mp hr).1
    apply gaps_separated hm hx₀ (hp _ (mem_rankWindow.mp hez).1) (hp _ (mem_rankWindow.mp hfz).1)
      (hqxy i hi₀ q hq) (hqxy j hj₀ r hr)
      (gap_ratio hx hy (hp _ hep) hex hqs hel hqh (hbd _ hep) (hbd _ hq'))
      (gap_ratio hx hy (hp _ hfp) hfx hrs hfl hrh (hbd _ hfp) (hbd _ hr'))
    · rcases lt_or_gt_of_ne hij with h|h
      · exact Or.inl (hout i j h q r hq hr)
      · exact Or.inr (hout j i h r q hr hq)
    · rcases hdiff with h|h
      · exact Or.inl (congrArg X h)
      · right
        apply or_iff_not_imp_left.mpr
        intro hle
        exact lt_of_not_ge fun hge => h ⟨hfz,hge,le_of_not_gt hle⟩

end BLBC
