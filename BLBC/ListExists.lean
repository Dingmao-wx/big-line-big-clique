import BLBC.CloudRank
import Mathlib.Data.Multiset.Sort

noncomputable section

namespace BLBC

/-- In a sorted list the entries satisfying a downward-closed test form an initial segment. -/
private theorem sorted_cut {L : List ℝ} (hs : L.Sorted (· ≤ ·))
    (p : ℝ → Prop) [DecidablePred p]
    (hp : ∀ a b : ℝ, a ≤ b → p b → p a) (i : ℕ) (hi : i < L.length) :
    p L[i] ↔ i < (L.filter fun x => decide (p x)).length := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    by_cases ha : p a
    · cases i with
      | zero => simp [ha]
      | succ i =>
        have hi' : i < L.length := by
          simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
        simpa [ha, Nat.succ_lt_succ_iff] using ih hs.of_cons i hi'
    · have hall : ∀ x ∈ a :: L, ¬ p x := by
        intro x hx hpx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha hpx
        · exact ha (hp a x (List.rel_of_sorted_cons hs x hx) hpx)
      have hempty : ((a :: L).filter fun x => decide (p x)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simpa only [decide_eq_true_eq] using hall x hx
      rw [hempty]
      exact iff_of_false (hall _ (List.getElem_mem hi)) (Nat.not_lt_zero _)

/-- Every finite cloud admits a list of its coordinate values in monotone order,
with each point counted even when several coordinates coincide. -/
theorem listed_exists (P : Cloud) (f : Point → ℝ) : ∃ u, Listed P f u := by
  by_cases hP : P.card = 0
  · refine ⟨fun _ => 0, monotone_const, ?_, ?_⟩ <;> intro i hi hn c <;> omega
  · let values := P.val.map f
    let L := values.sort (· ≤ ·)
    have hs : L.Sorted (· ≤ ·) := Multiset.sort_sorted _ _
    have hlen : L.length = P.card := by simp [L, values]
    have hlenpos : 0 < L.length := by omega
    have hcount (p : ℝ → Prop) [DecidablePred p] :
        (L.filter fun x => decide (p x)).length = (P.filter fun x => p (f x)).card := by
      rw [← Multiset.coe_card, ← Multiset.filter_coe, Multiset.sort_eq, Multiset.filter_map,
        Multiset.card_map]
      rfl
    let ix (i : ℤ) := min (i - 1).toNat (L.length - 1)
    have hix (i : ℤ) : ix i < L.length :=
      (min_le_right _ _).trans_lt (by omega)
    let u (i : ℤ) : ℝ := L[ix i]'(hix i)
    have hixmono : Monotone ix := by
      intro i j hij
      exact min_le_min_right _ (Int.toNat_le_toNat (sub_le_sub_right hij _))
    have hixval (i : ℤ) (hi : 1 ≤ i) (hn : i ≤ P.card) : (ix i : ℤ) = i - 1 := by
      have hbound : (i - 1).toNat ≤ L.length - 1 := by omega
      change ((min (i - 1).toNat (L.length - 1) : ℕ) : ℤ) = i - 1
      rw [min_eq_left hbound, Int.toNat_of_nonneg (by omega)]
    have hcut (i : ℤ) (hi : 1 ≤ i) (hn : i ≤ P.card) (p : ℝ → Prop) [DecidablePred p]
        (hp : ∀ a b : ℝ, a ≤ b → p b → p a) :
        p (u i) ↔ i ≤ ((P.filter fun x => p (f x)).card : ℤ) := by
      change p (L[ix i]'(hix i)) ↔ _
      rw [sorted_cut hs p hp (ix i) (hix i), hcount]
      have hx := hixval i hi hn
      omega
    refine ⟨u, ?_, ?_, ?_⟩
    · intro i j hij
      exact hs.rel_get_of_le (a := ⟨ix i, hix i⟩) (b := ⟨ix j, hix j⟩) (hixmono hij)
    · intro i hi hn c
      exact hcut i hi hn (fun x => x < c) (fun _ _ hab hbc => hab.trans_lt hbc)
    · intro i hi hn c
      exact hcut i hi hn (fun x => x ≤ c) (fun _ _ hab hbc => hab.trans hbc)

end BLBC
