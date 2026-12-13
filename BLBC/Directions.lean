import BLBC.Quadrant
import BLBC.RankBands
import BLBC.GapCut
import BLBC.Rebox
import BLBC.LineCap

noncomputable section
namespace BLBC
open Finset

private theorem unbounded_pos {X : Sites} {W : Set Point} {u : Point → ℝ}
    (h : ∀ B : ℝ, ∃ i, X i ∈ W ∧ B < u (X i)) :
    {i | X i ∈ W ∧ 0 < u (X i)}.Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image (fun i => u (X i))).bddAbove
  obtain ⟨i,hi,hg⟩ := h (max 0 B)
  exact (not_lt_of_ge (hB ⟨i,⟨hi,(le_max_left _ _).trans_lt hg⟩,rfl⟩))
    ((le_max_right _ _).trans_lt hg)

theorem sector_cut {X : Sites} {W : Set Point} {u : Point → ℝ}
    (hw : Convex ℝ W) (hu : AffCoord u)
    (hpos : ∀ B : ℝ, ∃ i, X i ∈ W ∧ B < u (X i))
    (hneg : ∀ B : ℝ, ∃ i, X i ∈ W ∧ u (X i) < B)
    (hfin : ∀ R : ℝ, {i | X i ∈ W ∧ |u (X i)| ≤ R}.Finite)
    (n : ℕ) : ∃ D : Finset ℕ, Window X D ∧ (∀ i ∈ D, X i ∈ W) ∧
      n ≤ (D.filter (fun i => u (X i) ≤ 0)).card ∧
      n ≤ (D.filter (fun i => 0 < u (X i))).card := by
  obtain ⟨P,hP,hPc⟩ := (unbounded_pos hpos).exists_subset_card_eq n
  have hin : ∀ B : ℝ, ∃ i, X i ∈ W ∧ B < -u (X i) := by
    intro B
    obtain ⟨i,hi,hlt⟩ := hneg (-B)
    exact ⟨i,hi,by linarith⟩
  obtain ⟨N,hN,hNc⟩ := (unbounded_pos (u := fun p => -u p) hin).exists_subset_card_eq n
  obtain ⟨B,hB⟩ := ((P ∪ N : Finset ℕ).finite_toSet.image (fun i => |u (X i)|)).bddAbove
  let D := (hfin B).toFinset
  have hd (i) : i ∈ D ↔ X i ∈ W ∧ |u (X i)| ≤ B := (hfin B).mem_toFinset
  refine ⟨D,?_,fun i hi => ((hd i).mp hi).1,?_,?_⟩
  · refine ⟨W ∩ {p | |u p| ≤ B},hw.inter ?_,hd⟩
    intro x hx y hy a b ha hb hab
    change |u x| ≤ B at hx
    change |u y| ≤ B at hy
    change |u (a • x + b • y)| ≤ B
    rw [hu _ _ _ _ hab]
    calc
      _ ≤ |a*u x| + |b*u y| := abs_add_le _ _
      _ ≤ a*B+b*B := by
        rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = B := by rw [← add_mul,hab,one_mul]
  · rw [← hNc]
    apply card_le_card
    intro i hi
    have h : X i ∈ W ∧ 0 < -u (X i) := hN hi
    exact mem_filter.mpr ⟨(hd i).mpr ⟨h.1,hB ⟨i,mem_union_right _ hi,rfl⟩⟩,
      (neg_pos.mp h.2).le⟩
  · rw [← hPc]
    apply card_le_card
    intro i hi
    have h : X i ∈ W ∧ 0 < u (X i) := hP hi
    exact mem_filter.mpr ⟨(hd i).mpr ⟨h.1,hB ⟨i,mem_union_left _ hi,rfl⟩⟩,h.2⟩

/-- A finite-gap proof of Lemma 16. The last step trims the bottom of the
V-shaped region and applies the doubling inequality inside that convex crop. -/
theorem window_directions {X : Sites} {m : ℕ} {K : ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ K) (hx : X ∈ FrameClass m K) (d : Fin 4) (H : ℝ) :
    Dense (Cone.RaySlopes (Set.range X) d H) := by
  by_contra hn
  obtain ⟨W,u,v,c,A,hw,hu,hv,hc,ha,hpos,hneg,hh,hbox⟩ := missing_sector hx.2.1 d H hn
  have hfin (R : ℝ) : {i | X i ∈ W ∧ |u (X i)| ≤ R}.Finite := by
    obtain ⟨B,hB⟩ := hbox R
    exact (hx.1 B).subset fun i hi => hB i hi.1 hi.2
  let C := 4*K^3
  have hk0 : 0 < K := by linarith
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨M,hgap⟩ := gap_cut hm hk (2*A*C/c)
  let L := (4*A/c)*C
  let S := (hfin L).toFinset
  let N := S.card + m + M + 1
  obtain ⟨D,hD,hDw,hleft,hright⟩ := sector_cut hw hu hpos hneg hfin (3*N+1)
  obtain ⟨f,hf,hcomp⟩ := hx.2.2 D hD u hu
  obtain ⟨R,hR,hlo,hhi⟩ := rank_bands (N:=N) hk (by unfold N; omega)
    (by unfold N; omega) hf hcomp hleft hright
  let F := D.filter (fun i => |u (X i)| ≤ R)
  have hbig : L < R := by
    by_contra! h
    have hsub : (D.filter fun i => R/C ≤ u (X i) ∧ u (X i) ≤ R) ⊆ S := by
      intro i hi
      obtain ⟨hi,hl,hr⟩ := mem_filter.mp hi
      exact (hfin L).mem_toFinset.mpr ⟨hDw i hi,by rw [abs_of_nonneg ((div_pos hR hC).le.trans hl)]; exact hr.trans h⟩
    have hs : N ≤ S.card := hhi.trans (card_le_card hsub)
    unfold N at hs
    omega
  have hF : Window X F := by
    have h₁ := hD.upper hu (-R)
    have h₂ : AffCoord (fun p => -u p) := by
      intro x y a b hab
      dsimp only; rw [hu _ _ _ _ hab]; ring
    have h₃ := h₁.upper h₂ (-R)
    simpa only [F,filter_filter,neg_le_neg_iff,abs_le] using h₃
  let T := F.filter fun i => c*(R/C)-A ≤ v (X i)
  have hT : Window X T := hF.upper hv _
  have hlarge : 4*A < c*(R/C) := by
    have := (lt_div_iff₀ hC).mpr hbig
    linarith [(div_lt_iff₀ hc).mp this]
  let g := (c*(R/C)/2)/A
  have hg : 0 < g := by unfold g; positivity
  have hratio : R ≤ 2*A*C/c * g := by
    apply le_of_eq
    unfold g
    field_simp; ring
  have hb (i) (hi : i ∈ T) : g ≤ |u (X i)| ∧ |u (X i)| ≤ R := by
    obtain ⟨hi,hv'⟩ := mem_filter.mp hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    refine ⟨(div_le_iff₀ ha).mpr ?_,hr⟩
    linarith [(hh i (hDw i hi)).2]
  have keep (i) (hi : i ∈ D) (hl : R/C ≤ |u (X i)|) (hr : |u (X i)| ≤ R) :
      i ∈ T := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hr⟩,?_⟩
    linarith [(hh i (hDw i hi)).1,mul_le_mul_of_nonneg_left hl hc.le]
  have hmn : M < N := by unfold N; omega
  rcases hgap X hx T hT u hu R g hg hratio hb with h|h
  · apply (not_le_of_gt hmn)
    refine hlo.trans ((card_le_card ?_).trans h)
    intro i hi
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    have hneg' : u (X i) < 0 := h₂.trans_lt (neg_neg_of_pos (div_pos hR hC))
    refine mem_filter.mpr ⟨keep i hi ?_ ?_,hneg'⟩ <;> rw [abs_of_neg hneg'] <;>
      dsimp [C] at * <;> linarith
  · apply (not_le_of_gt hmn)
    refine hhi.trans ((card_le_card ?_).trans h)
    intro i hi
    obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
    have hpos' : 0 < u (X i) := (div_pos hR hC).trans_le h₁
    exact mem_filter.mpr ⟨keep i hi (by rw [abs_of_pos hpos']; exact h₁)
      (by rw [abs_of_pos hpos']; exact h₂),hpos'⟩

theorem frame_regular {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (X : Sites) (hX : X ∈ FrameClass m K) : Regular m X :=
  ⟨hX.1,window_line_cap hm hX,window_directions hm hK hX⟩

end BLBC

