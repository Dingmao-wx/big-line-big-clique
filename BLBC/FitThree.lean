import BLBC.Fit
import BLBC.Small
import Mathlib.Data.Finset.Powerset

noncomputable section

open Finset

namespace BLBC

def residual (s t d : ℝ) (p : Point) : ℝ :=
  (p.2 - s * p.1 - t) / d

private theorem noncollinear_in_large_subset {P D : Cloud} {l : ℕ}
    (hline : ¬ BigLine P l) (hl : 4 ≤ l) (hD : D ⊆ P) (hcard : l ≤ D.card) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x.1 ≠ y.1 ∧
      (z.2 - x.2) * (y.1 - x.1) ≠ (y.2 - x.2) * (z.1 - x.1) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by omega)
  have hthird : ∃ y ∈ D, x.1 ≠ y.1 := by
    by_contra! h
    apply hline
    refine ⟨1, 0, x.1, D, Or.inl one_ne_zero, hD, hcard, ?_⟩
    intro y hy
    simpa using (h y hy).symm
  obtain ⟨y, hy, hxy⟩ := hthird
  have hlast : ∃ z ∈ D, (z.2 - x.2) * (y.1 - x.1) ≠ (y.2 - x.2) * (z.1 - x.1) := by
    by_contra! h
    apply hline
    refine (line_of_area hD (fun he => hxy (congrArg Prod.fst he)) ?_).mono hcard
    intro z hz
    have he : area x y z = (z.2 - x.2) * (y.1 - x.1) - (y.2 - x.2) * (z.1 - x.1) := by
      unfold area
      ring
    rw [he, h z hz, sub_self]
  obtain ⟨z, hz, hdet⟩ := hlast
  exact ⟨x, hx, y, hy, z, hz, hxy, hdet⟩

/-- Fit one band covering the prescribed number in each of three clouds.
After normalization every affine band of quarter width misses a quota. -/
theorem fit_three {A B C : Cloud} {l m₁ m₂ m₃ : ℕ}
    (hline : ¬ BigLine (A ∪ B ∪ C) l) (hl : 4 ≤ l)
    (hA : l ≤ m₁ ∧ m₁ ≤ A.card) (hB : l ≤ m₂ ∧ m₂ ≤ B.card) (hC : l ≤ m₃ ∧ m₃ ≤ C.card) :
    ∃ s t d : ℝ, 0 < d ∧
      m₁ ≤ (A.filter (fun p => |residual s t d p| ≤ 1)).card ∧
      m₂ ≤ (B.filter (fun p => |residual s t d p| ≤ 1)).card ∧
      m₃ ≤ (C.filter (fun p => |residual s t d p| ≤ 1)).card ∧
      ∀ u v : ℝ,
        (A.filter (fun p => |residual s t d p - u * p.1 - v| < 1 / 4)).card < m₁ ∨
        (B.filter (fun p => |residual s t d p - u * p.1 - v| < 1 / 4)).card < m₂ ∨
        (C.filter (fun p => |residual s t d p - u * p.1 - v| < 1 / 4)).card < m₃ := by
  classical
  let F := (A.powersetCard m₁ ×ˢ B.powersetCard m₂ ×ˢ C.powersetCard m₃).image
    (fun D : Cloud × Cloud × Cloud => D.1 ∪ D.2.1 ∪ D.2.2)
  have hFmem {A' B' C' : Cloud} (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hC' : C' ⊆ C)
      (ha : A'.card = m₁) (hb : B'.card = m₂) (hc : C'.card = m₃) :
      A' ∪ B' ∪ C' ∈ F := by
    exact mem_image.mpr ⟨(A', B', C'), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨hA', ha⟩,
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨hB', hb⟩, mem_powersetCard.mpr ⟨hC', hc⟩⟩⟩, rfl⟩
  have hFsplit {D : Cloud} (hD : D ∈ F) :
      ∃ A' B' C' : Cloud, A' ⊆ A ∧ B' ⊆ B ∧ C' ⊆ C ∧
        A'.card = m₁ ∧ B'.card = m₂ ∧ C'.card = m₃ ∧ D = A' ∪ B' ∪ C' := by
    obtain ⟨⟨A', B', C'⟩, hmem, heq⟩ := mem_image.mp hD
    obtain ⟨ha, hbc⟩ := mem_product.mp hmem
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    exact ⟨A', B', C', (mem_powersetCard.mp ha).1, (mem_powersetCard.mp hb).1,
      (mem_powersetCard.mp hc).1, (mem_powersetCard.mp ha).2,
      (mem_powersetCard.mp hb).2, (mem_powersetCard.mp hc).2, heq.symm⟩
  have hF : F.Nonempty := by
    obtain ⟨A', hA', ha⟩ := exists_subset_card_eq hA.2
    obtain ⟨B', hB', hb⟩ := exists_subset_card_eq hB.2
    obtain ⟨C', hC', hc⟩ := exists_subset_card_eq hC.2
    exact ⟨_, hFmem hA' hB' hC' ha hb hc⟩
  have hfamily (D : Cloud) (hD : D ∈ F) :
      D ⊆ A ∪ B ∪ C ∧ ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, x.1 ≠ y.1 ∧
        (z.2 - x.2) * (y.1 - x.1) ≠ (y.2 - x.2) * (z.1 - x.1) := by
    obtain ⟨A', B', C', hA', hB', hC', ha, _, _, rfl⟩ := hFsplit hD
    have hsub := union_subset_union (union_subset_union hA' hB') hC'
    have ha' : A' ⊆ A' ∪ B' ∪ C' :=
      fun p hp => mem_union_left _ (mem_union_left _ hp)
    exact ⟨hsub, noncollinear_in_large_subset hline hl hsub
      (hA.1.trans (ha.symm ▸ card_le_card ha'))⟩
  obtain ⟨s, t, d, hd, ⟨D, hD, hband⟩, hmin⟩ :=
    fit_band (A ∪ B ∪ C) Prod.fst Prod.snd F hF hfamily
  obtain ⟨A', B', C', hA', hB', hC', ha, hb, hc, hUnion⟩ := hFsplit hD
  have hcount {E E' : Cloud} (hE : E' ⊆ E) (hD' : E' ⊆ D) :
      E'.card ≤ (E.filter (fun p => |residual s t d p| ≤ 1)).card := by
    apply card_le_card
    intro p hp
    refine mem_filter.mpr ⟨hE hp, ?_⟩
    rw [residual, abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    exact hband p (hD' hp)
  refine ⟨s, t, d, hd, ha ▸ hcount hA' ?_, hb ▸ hcount hB' ?_, hc ▸ hcount hC' ?_, ?_⟩
  · rw [hUnion]
    exact fun p hp => mem_union_left _ (mem_union_left _ hp)
  · rw [hUnion]
    exact fun p hp => mem_union_left _ (mem_union_right _ hp)
  · rw [hUnion]
    exact fun p hp => mem_union_right _ hp
  · intro u v
    by_contra! hwide
    let Narrow (E : Cloud) :=
      E.filter (fun p => |residual s t d p - u * p.1 - v| < 1 / 4)
    obtain ⟨A₁, hA₁, ha₁⟩ := exists_subset_card_eq hwide.1
    obtain ⟨B₁, hB₁, hb₁⟩ := exists_subset_card_eq hwide.2.1
    obtain ⟨C₁, hC₁, hc₁⟩ := exists_subset_card_eq hwide.2.2
    have hF' := hFmem (hA₁.trans (filter_subset _ _)) (hB₁.trans (filter_subset _ _))
      (hC₁.trans (filter_subset _ _)) ha₁ hb₁ hc₁
    obtain ⟨p, hp, hlo⟩ := hmin (s + d * u) (t + d * v) _ hF'
    have hsub : A₁ ∪ B₁ ∪ C₁ ⊆ Narrow A ∪ Narrow B ∪ Narrow C :=
      union_subset_union (union_subset_union hA₁ hB₁) hC₁
    have hp' : |residual s t d p - u * p.1 - v| < 1 / 4 := by
      rcases mem_union.mp (hsub hp) with hab | hc
      · rcases mem_union.mp hab with ha | hb
        · exact (mem_filter.mp ha).2
        · exact (mem_filter.mp hb).2
      · exact (mem_filter.mp hc).2
    have he : residual s t d p - u * p.1 - v =
        (p.2 - (s + d * u) * p.1 - (t + d * v)) / d := by
      unfold residual
      field_simp [hd.ne']
      ring
    rw [he, abs_div, abs_of_pos hd, div_lt_iff₀ hd] at hp'
    linarith

end BLBC
