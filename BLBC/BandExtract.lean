import BLBC.Bulk
import Mathlib.Data.Real.Archimedean

noncomputable section

open Finset

namespace BLBC

/-- Every sufficiently large bad cloud has a positive dyadic band of uniform density
in any positive affine coordinate. -/
def NoSpread (k l : ℕ) : Prop :=
  ∃ N C : ℕ, 1 ≤ C ∧ ∀ P : Cloud, Bad P k l → N ≤ P.card →
    ∀ f : Point → ℝ, AffCoord f → (∀ p ∈ P, 0 < f p) →
      ∃ d : ℝ, 0 < d ∧ P.card ≤ C * (P.filter fun p => d ≤ f p ∧ f p ≤ 2 * d).card

private theorem closed_below (P : Cloud) {f : Point → ℝ} (hf : AffCoord f) (c : ℝ) :
    ClosedIn (P.filter fun p => f p < c) P := by
  refine ⟨filter_subset _ _, ?_⟩
  intro x y z hx hy hz hseg
  exact mem_filter.mpr ⟨hz, (coord_between hf hseg).2.trans_lt
    (max_lt (mem_filter.mp hx).2 (mem_filter.mp hy).2)⟩

private theorem closed_above (P : Cloud) {f : Point → ℝ} (hf : AffCoord f) (c : ℝ) :
    ClosedIn (P.filter fun p => c < f p) P := by
  refine ⟨filter_subset _ _, ?_⟩
  intro x y z hx hy hz hseg
  exact mem_filter.mpr ⟨hz, (lt_min (mem_filter.mp hx).2
    (mem_filter.mp hy).2).trans_le (coord_between hf hseg).1⟩

/-- A subset of fixed positive density inherits a dyadic band of positive density
from the no-spread hypothesis on convex restrictions of the ambient cloud. -/
theorem band_extract {k l : ℕ} (h : NoSpread k l) (K : ℕ) (hK : 1 ≤ K) :
    ∃ N' C' : ℕ, 1 ≤ N' ∧ 1 ≤ C' ∧ ∀ P : Cloud, Bad P k l → N' ≤ P.card →
      ∀ f : Point → ℝ, AffCoord f → (∀ p ∈ P, 0 < f p) →
      ∀ D : Cloud, D ⊆ P → P.card ≤ K * D.card →
        ∃ d : ℝ, 0 < d ∧ D.card ≤ C' * (D.filter fun p => d ≤ f p ∧ f p ≤ 2 * d).card := by
  obtain ⟨N, C, hC, hband⟩ := h
  have hC₁ : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hCp : 0 < (C : ℝ) := zero_lt_one.trans_le hC₁
  have hKp : 0 < (K : ℝ) := by exact_mod_cast hK
  let ρ : ℝ := 1 - 1 / C
  have hρ : 0 ≤ ρ := sub_nonneg.mpr ((div_le_iff₀ hCp).mpr (by simpa using hC₁))
  have hρ₁ : ρ < 1 := sub_lt_self _ (one_div_pos.mpr hCp)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (show 0 < 4 * (K : ℝ) by positivity)) hρ₁
  let N' := 4 * K * 3 ^ j * N + 1
  let C' := 4 * 3 ^ j
  have hN' : 1 ≤ N' := by dsimp [N']; omega
  have hC' : 1 ≤ C' := Nat.succ_le_of_lt (by dsimp [C']; positivity)
  refine ⟨N', C', hN', hC', ?_⟩
  intro P hbad hn f hf hpos D hD hsize
  classical
  by_contra! hnone
  have hC'p : 0 < (C' : ℝ) := by exact_mod_cast hC'
  let β := (D.card : ℝ) / C'
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hC'p.le
  let band (d : ℝ) (Q : Cloud) := Q.filter fun p => d ≤ f p ∧ f p ≤ 2 * d
  have hDband (d : ℝ) (hd : 0 < d) : ((band d D).card : ℝ) ≤ β := by
    apply (le_div_iff₀ hC'p).mpr
    have hh : (C' : ℝ) * ((band d D).card : ℝ) < (D.card : ℝ) := by
      exact_mod_cast hnone d hd
    simpa only [mul_comm] using hh.le
  have hcover (r : ℕ) (Q : Cloud) (hQ : ClosedIn Q P) :
      ((D ∩ Q).card : ℝ) ≤ ρ ^ r * (Q.card : ℝ) + (3 : ℝ) ^ r * (β + N) := by
    induction r generalizing Q with
    | zero =>
      have hc : ((D ∩ Q).card : ℝ) ≤ (Q.card : ℝ) :=
        by exact_mod_cast card_le_card (inter_subset_right : D ∩ Q ⊆ Q)
      simpa only [pow_zero, one_mul] using
        hc.trans (le_add_of_nonneg_right (add_nonneg hβ (Nat.cast_nonneg N)))
    | succ r ih =>
      have hscale : 1 ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hβscale : β ≤ (3 : ℝ) ^ r * (β + N) :=
        (le_add_of_nonneg_right (Nat.cast_nonneg N)).trans
          (le_mul_of_one_le_left (add_nonneg hβ (Nat.cast_nonneg N)) hscale)
      by_cases hnq : N ≤ Q.card
      · obtain ⟨d, hd, hq⟩ := hband Q (hQ.bad hbad) hnq f hf (fun _ hp' => hpos _ (hQ.sub hp'))
        let L := Q.filter fun p => f p < d
        let H := Q.filter fun p => 2 * d < f p
        let R := Q.filter fun p => d ≤ f p
        have hparts₁ : L.card + R.card = Q.card := by
          simpa only [L, R, not_lt] using
            filter_card_add_filter_neg_card_eq_card (s := Q) (fun p => f p < d)
        have hmiddle : R.filter (fun p => f p ≤ 2 * d) = band d Q := by
          ext p
          simp only [R, band, mem_filter, and_assoc]
        have hright : R.filter (fun p => ¬ f p ≤ 2 * d) = H := by
          ext p
          simp only [R, H, mem_filter, not_le]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
            ⟨⟨h.1, (show d ≤ 2 * d by linarith).trans h.2.le⟩, h.2⟩⟩
        have hparts₂ := filter_card_add_filter_neg_card_eq_card (s := R) (fun p => f p ≤ 2 * d)
        rw [hmiddle, hright] at hparts₂
        have hsum : L.card + H.card + (band d Q).card = Q.card := by omega
        have hsum' : (L.card : ℝ) + (H.card : ℝ) + ((band d Q).card : ℝ) = Q.card := by
          exact_mod_cast hsum
        have hmass : (Q.card : ℝ) / C ≤ ((band d Q).card : ℝ) := by
          apply (div_le_iff₀ hCp).mpr
          have hq' : (Q.card : ℝ) ≤ (C : ℝ) * ((band d Q).card : ℝ) := by exact_mod_cast hq
          simpa only [mul_comm] using hq'
        have hrem : (L.card : ℝ) + (H.card : ℝ) ≤ ρ * (Q.card : ℝ) := calc
          _ = (Q.card : ℝ) - (band d Q).card := by linarith only [hsum']
          _ ≤ (Q.card : ℝ) - (Q.card : ℝ) / C := sub_le_sub_left hmass _
          _ = _ := by dsimp only [ρ]; rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
        have hpartD : D ∩ Q ⊆ (D ∩ L) ∪ (D ∩ H) ∪ band d D := by
          intro p hp'
          obtain ⟨hpD, hpQ⟩ := mem_inter.mp hp'
          by_cases hl : f p < d
          · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hpD, mem_filter.mpr ⟨hpQ, hl⟩⟩))
          · by_cases hh : 2 * d < f p
            · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hpD, mem_filter.mpr ⟨hpQ, hh⟩⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨hpD, le_of_not_gt hl, le_of_not_gt hh⟩)
        have hcardD : (D ∩ Q).card ≤ (D ∩ L).card + (D ∩ H).card + (band d D).card :=
          (card_le_card hpartD).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        calc
          _ ≤ ((D ∩ L).card : ℝ) + ((D ∩ H).card : ℝ) + ((band d D).card : ℝ) := by exact_mod_cast hcardD
          _ ≤ (ρ ^ r * (L.card : ℝ) + (3 : ℝ) ^ r * (β + N)) +
                (ρ ^ r * (H.card : ℝ) + (3 : ℝ) ^ r * (β + N)) + β :=
            add_le_add (add_le_add (ih L ((closed_below Q hf d).trans hQ))
              (ih H ((closed_above Q hf (2 * d)).trans hQ))) (hDband d hd)
          _ ≤ _ := by
            have hdec := mul_le_mul_of_nonneg_left hrem (pow_nonneg hρ r)
            rw [pow_succ, pow_succ]
            nlinarith only [hdec, hβscale]
      · have hsmall : ((D ∩ Q).card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (card_le_card (inter_subset_right : D ∩ Q ⊆ Q)).trans (le_of_not_ge hnq)
        have hscale' : 1 ≤ (3 : ℝ) ^ (r + 1) := one_le_pow₀ (by norm_num)
        calc
          _ ≤ (N : ℝ) := hsmall
          _ ≤ (3 : ℝ) ^ (r + 1) * (β + N) :=
            (le_add_of_nonneg_left hβ).trans
              (le_mul_of_one_le_left (add_nonneg hβ (Nat.cast_nonneg N)) hscale')
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (pow_nonneg hρ _) (Nat.cast_nonneg _))
  have hsize' : (P.card : ℝ) ≤ (K : ℝ) * (D.card : ℝ) := by exact_mod_cast hsize
  have hrem : ρ ^ j * (P.card : ℝ) ≤ (D.card : ℝ) / 4 := calc
    _ ≤ (1 / (4 * (K : ℝ))) * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _)
    _ ≤ (1 / (4 * (K : ℝ))) * ((K : ℝ) * (D.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsize' (by positivity)
    _ = _ := by
      field_simp [hKp.ne']
      ring
  have hcut : (4 : ℝ) * (K : ℝ) * 3 ^ j * (N : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (show 4 * K * 3 ^ j * N ≤ P.card from (Nat.le_succ _).trans hn)
  have hsmall : (3 : ℝ) ^ j * N ≤ (D.card : ℝ) / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    apply le_of_mul_le_mul_left _ hKp
    calc
      _ = (4 : ℝ) * (K : ℝ) * 3 ^ j * (N : ℝ) := by ring
      _ ≤ (K : ℝ) * (D.card : ℝ) := hcut.trans hsize'
  have hβeq : (3 : ℝ) ^ j * β = (D.card : ℝ) / 4 := by
    dsimp only [β, C']
    push_cast
    field_simp
    ring
  have hfinal := hcover j P (ClosedIn.refl P)
  rw [inter_eq_left.mpr hD, mul_add, hβeq] at hfinal
  have hPpos : 0 < (P.card : ℝ) := by exact_mod_cast hN'.trans hn
  have hDpos := pos_of_mul_pos_right (hPpos.trans_le hsize') hKp.le
  linarith only [hDpos, hfinal, hrem, hsmall]

/-- The same band extraction with a real density constant. -/
theorem band_extract_real {k l : ℕ} (h : NoSpread k l) (K : ℝ) (hK : 1 ≤ K) :
    ∃ N' C' : ℕ, 1 ≤ N' ∧ 1 ≤ C' ∧ ∀ P : Cloud, Bad P k l → N' ≤ P.card →
      ∀ f : Point → ℝ, AffCoord f → (∀ p ∈ P, 0 < f p) →
      ∀ D : Cloud, D ⊆ P → (P.card : ℝ) ≤ K * (D.card : ℝ) →
        ∃ d : ℝ, 0 < d ∧ D.card ≤ C' * (D.filter fun p => d ≤ f p ∧ f p ≤ 2 * d).card := by
  obtain ⟨M, hM⟩ := exists_nat_ge K
  have hM₁ : 1 ≤ M := by exact_mod_cast hK.trans hM
  obtain ⟨N', C', hN', hC', he⟩ := band_extract h M hM₁
  refine ⟨N', C', hN', hC', ?_⟩
  intro P hp hn f hf hpos D hD hsize
  apply he P hp hn f hf hpos D hD
  exact_mod_cast hsize.trans (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg D.card))

end BLBC
