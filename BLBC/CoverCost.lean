import BLBC.GapRatio
import BLBC.Cross

namespace BLBC
open Finset

/-- An edge family whose two heights lie near chosen representatives is
controlled by the number of outer witnesses, height bins and blocker scales. -/
theorem cover_cost {P Q V : Cloud} {X Y : Point → ℝ} {G M : ℝ} {L l : ℕ}
    {E : Finset (Point × Point)} (hx : AffCoord X) (hy : AffCoord Y) (hm : 1 ≤ M) (hg : 0 < G)
    (hp : ∀ p ∈ P, 0 < X p ∧ |Y p| ≤ M) (hq : Q ⊆ P) (hsp : ScaleSparse P X (8 * M) L)
    (hE : ∀ e ∈ E, e.1 ∈ P ∧ e.2 ∈ P ∧ Y e.1 ≤ 0 ∧ 4 * X e.1 < X e.2 ∧
      (∃ v ∈ V, |Y e.1 - Y v| ≤ 2 * (2 * M / G)) ∧
      (∃ v ∈ V, |Y e.2 - Y v| ≤ 2 * (2 * M / G)) ∧
      ∃ q ∈ Q, 1 ≤ Y q ∧ e.2 ∈ openSegment ℝ e.1 q ∧ 64 * M * X q ≤ G * X e.2)
    (hb : ¬ BigLine P l) : E.card ≤ l * Q.card * V.card * V.card * L := by
  classical
  have hpick (e : Point × Point) (he : e ∈ E) : ∃ q v w : Point,
      q ∈ Q ∧ v ∈ V ∧ w ∈ V ∧ |Y e.1 - Y v| ≤ 2 * (2 * M / G) ∧
        |Y e.2 - Y w| ≤ 2 * (2 * M / G) ∧ 1 ≤ Y q ∧
        e.2 ∈ openSegment ℝ e.1 q ∧ 64 * M * X q ≤ G * X e.2 := by
    obtain ⟨_, _, _, _, ⟨v, hv, hvr⟩, ⟨w, hw, hwr⟩, q, hqQ, hYq, hseg, hscale⟩ := hE e he
    exact ⟨q, v, w, hqQ, hv, hw, hvr, hwr, hYq, hseg, hscale⟩
  choose! outer low high hchosen using hpick
  let bucket (e : Point × Point) : Point × Point × Point := (outer e, low e, high e)
  have hcard : E.card ≤ (l * L) * (Q ×ˢ V ×ˢ V).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := bucket)
    · intro e he
      obtain ⟨hqe, hl, hh, _⟩ := hchosen e he
      exact Finset.mem_product.mpr ⟨hqe, Finset.mem_product.mpr ⟨hl, hh⟩⟩
    · intro t ht
      let W := E.filter (fun e => bucket e = t)
      change W.card ≤ l * L
      by_cases hW : W.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty.mp hW]
        simp
      have hWE : W ⊆ E := Finset.filter_subset _ _
      have hsame (e : Point × Point) (he : e ∈ W) :
          outer e = t.1 ∧ low e = t.2.1 ∧ high e = t.2.2 := by
        have heq : (outer e, low e, high e) = t := (Finset.mem_filter.mp he).2
        exact ⟨congrArg Prod.fst heq, congrArg (fun a => a.2.1) heq, congrArg (fun a => a.2.2) heq⟩
      have htP : t.1 ∈ P := hq (Finset.mem_product.mp ht).1
      have htpos : 0 < X t.1 := (hp _ htP).1
      have hdata (e : Point × Point) (he : e ∈ W) :
          1 ≤ Y t.1 ∧ e.2 ∈ openSegment ℝ e.1 t.1 ∧ 64 * M * X t.1 ≤ G * X e.2 := by
        have h := (hchosen e (hWE he)).2.2.2.2.2
        rwa [(hsame e he).1] at h
      have hrat (e : Point × Point) (he : e ∈ W) :
          X e.2 / (2 * X t.1) ≤ |Y e.1 - Y e.2| ∧ |Y e.1 - Y e.2| ≤ 2 * M * (X e.2 / X t.1) := by
        obtain ⟨hpP, _, hlo, hX, _⟩ := hE e (hWE he)
        obtain ⟨hY, hseg, _⟩ := hdata e he
        exact gap_ratio hx hy (hp _ hpP).1 hX hseg hlo hY (hp _ hpP).2 (hp _ htP).2
      have hlarge_gap (e : Point × Point) (he : e ∈ W) : 32 * M / G ≤ |Y e.1 - Y e.2| := by
        refine le_trans ?_ (hrat e he).1
        apply (div_le_div_iff₀ hg (mul_pos (by norm_num) htpos)).mpr
        linarith only [(hdata e he).2.2]
      have hclose (e : Point × Point) (he : e ∈ W) :
          |(Y e.1 - Y e.2) - (Y t.2.1 - Y t.2.2)| ≤ 8 * M / G := by
        obtain ⟨_, _, _, hL, hH, _⟩ := hchosen e (hWE he)
        rw [(hsame e he).2.1] at hL
        rw [(hsame e he).2.2] at hH
        have htri := abs_sub_le (Y e.1 - Y t.2.1) 0 (Y e.2 - Y t.2.2)
        rw [sub_zero, zero_sub, abs_neg] at htri
        have heq : (Y e.1 - Y e.2) - (Y t.2.1 - Y t.2.2) =
            (Y e.1 - Y t.2.1) - (Y e.2 - Y t.2.2) := by ring
        rw [heq]
        simp only [mul_div_assoc] at hL hH ⊢
        linarith only [htri, hL, hH]
      obtain ⟨e₀, he₀, hmin⟩ := W.exists_min_image (fun e => X e.2) hW
      have hwithin (e : Point × Point) (he : e ∈ W) : X e.2 ≤ (8 * M) * X e₀.2 := by
        let r := Y t.2.1 - Y t.2.2
        have heR := abs_sub_le (Y e.1 - Y e.2) r 0
        have hRe₀ := abs_sub_le r (Y e₀.1 - Y e₀.2) 0
        rw [sub_zero, sub_zero] at heR hRe₀
        rw [abs_sub_comm r (Y e₀.1 - Y e₀.2)] at hRe₀
        have hc₁ : |(Y e.1 - Y e.2) - r| ≤ 8 * M / G := hclose e he
        have hc₂ : |(Y e₀.1 - Y e₀.2) - r| ≤ 8 * M / G := hclose e₀ he₀
        have hM : 0 ≤ M / G := div_nonneg (zero_le_one.trans hm) hg.le
        have hgap : |Y e.1 - Y e.2| ≤ 2 * |Y e₀.1 - Y e₀.2| := by
          have hlarge₀ := hlarge_gap e₀ he₀
          simp only [mul_div_assoc] at hc₁ hc₂ hlarge₀
          linarith only [heR, hRe₀, hc₁, hc₂, hM, hlarge₀]
        have hcross : X e.2 / (2 * X t.1) ≤ 4 * M * (X e₀.2 / X t.1) := by
          have h := mul_le_mul_of_nonneg_left (hrat e₀ he₀).2 (show (0 : ℝ) ≤ 2 by norm_num)
          linarith only [(hrat e he).1, hgap, h]
        calc
          _ ≤ (4 * M * (X e₀.2 / X t.1)) * (2 * X t.1) :=
            (div_le_iff₀ (mul_pos (by norm_num) htpos)).mp hcross
          _ = _ := by field_simp [htpos.ne']; ring
      let Z := W.image Prod.snd
      have hZ : Z.card ≤ L := by
        refine le_trans (Finset.card_le_card (t := P.filter (fun z => X e₀.2 ≤ X z ∧ X z ≤ 8*M*X e₀.2)) ?_)
          (hsp (X e₀.2) (hp _ (hE e₀ (hWE he₀)).2.1).1)
        intro z hz
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨(hE e (hWE he)).2.1, hmin e he, hwithin e he⟩
      let asTriple (e : Point × Point) : PointTriple := (e.1, t.1, e.2)
      let T := W.image asTriple
      have hTriple : ∀ r ∈ T, CollinearTripleIn P r := by
        intro r hr
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
        have hY : Y e.1 ≤ 0 := (hE e (hWE he)).2.2.1
        have hYt : 1 ≤ Y t.1 := (hdata e he).1
        have hne : e.1 ≠ t.1 := by
          intro heq
          rw [heq] at hY
          linarith only [hY, hYt]
        exact collinearTripleIn_of_blocker (hE e (hWE he)).1 htP (hE e (hWE he)).2.1 hne (hdata e he).2.1
      have hTcard : T.card = W.card := Finset.card_image_of_injective _ (by
        intro a b he
        have he' : (a.1, t.1, a.2) = (b.1, t.1, b.2) := he
        obtain ⟨hfirst, hrest⟩ := Prod.mk.inj he'
        exact Prod.ext hfirst (Prod.mk.inj hrest).2)
      have hcount := pair_maps_to_bound hb hTriple (i := 1) (j := 2) (by decide)
        (({t.1} : Cloud) ×ˢ Z) (fun r hr => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
          change (t.1, e.2) ∈ ({t.1} : Cloud) ×ˢ Z
          have heZ : e.2 ∈ Z := Finset.mem_image.mpr ⟨e, he, rfl⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, heZ⟩)
      rw [← hTcard]
      exact (by simpa only [Finset.card_product, Finset.card_singleton, one_mul] using hcount :
        T.card ≤ l * Z.card).trans (Nat.mul_le_mul_left _ hZ)
  calc
    _ ≤ (l * L) * (Q ×ˢ V ×ˢ V).card := hcard
    _ = _ := by simp only [Finset.card_product]; ring

end BLBC
