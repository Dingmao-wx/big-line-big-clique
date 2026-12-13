import BLBC.BoxBound

namespace BLBC
open scoped BigOperators

/-- Consecutive blocks of `q` distinct levels give disjoint slabs. Under
the density bound at least `H` of these slabs have bounded cardinality. -/
theorem level_blocks {P : Cloud} {x y : Point → ℝ} {c d : ℝ} {q D H : ℕ}
    (hq : 2 ≤ q) (hD : 1 ≤ D) (S : Finset ℝ) (hcard : (2*H+2)*q ≤ S.card)
    (hdens : P.card ≤ D*S.card)
    (hpair : ∀ t ∈ S, (∃ p ∈ P, x p = t ∧ y p ≤ c) ∧ (∃ p ∈ P, x p = t ∧ d ≤ y p)) :
    ∃ I : Finset (ℝ × ℝ), H ≤ I.card ∧
      (∀ z ∈ I, Crossing P x y c d q (4*D*q) z.1 z.2) ∧
      (∀ z ∈ I, ∀ w ∈ I, z ≠ w → Disjoint (slab P x z.1 z.2) (slab P x w.1 w.2)) := by
  classical
  let k := S.card / q
  have hqpos : 0 < q := by omega
  have hk : 2 * H + 2 ≤ k := (Nat.le_div_iff_mul_le hqpos).mpr hcard
  let enum := S.orderEmbOfFin rfl
  let first : Fin q := ⟨0, hqpos⟩
  let last : Fin q := ⟨q - 1, by omega⟩
  let idx (i : Fin k) (j : Fin q) : Fin S.card := ⟨i.val * q + j.val, by
    have hi : (i.val + 1) * q ≤ k * q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have htotal : k * q ≤ S.card := Nat.div_mul_le_self _ _
    rw [Nat.add_mul, one_mul] at hi
    have hj := j.isLt
    omega⟩
  let ends (i : Fin k) : ℝ × ℝ := (enum (idx i first), enum (idx i last))
  let C (i : Fin k) := slab P x (ends i).1 (ends i).2
  have hproper (i : Fin k) : (ends i).1 < (ends i).2 := by
    apply enum.strictMono
    change i.val * q + 0 < i.val * q + (q - 1)
    omega
  have hsep {i j : Fin k} (hij : i < j) : (ends i).2 < (ends j).1 := by
    apply enum.strictMono
    change i.val * q + (q - 1) < j.val * q + 0
    have hmul : (i.val + 1) * q ≤ j.val * q := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hij)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hends : Function.Injective ends := by
    have hfst : StrictMono (fun i => (ends i).1) := fun i _ hij => (hproper i).trans (hsep hij)
    exact fun _ _ he => hfst.injective (congrArg Prod.fst he)
  have hdisjOrdered {i j : Fin k} (hij : i < j) : Disjoint (C i) (C j) := by
    refine Finset.disjoint_left.mpr fun _ hi hj => ?_
    exact (not_le_of_gt (hsep hij))
      ((Finset.mem_filter.mp hj).2.1.trans (Finset.mem_filter.mp hi).2.2)
  have hdisj {i j : Fin k} (hne : i ≠ j) : Disjoint (C i) (C j) := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hdisjOrdered hij
    · exact (hdisjOrdered hji).symm
  have hlevels (i : Fin k) (p : Point → Prop) [DecidablePred p]
      (hw : ∀ t ∈ S, ∃ z ∈ P, x z = t ∧ p z) : q ≤ ((C i).filter p).card := by
    let fromLevel : Fin q ↪ ℝ := ⟨fun j => enum (idx i j), by
      intro j j' h
      have hidx := congrArg Fin.val (enum.injective h)
      apply Fin.ext
      change i.val * q + j.val = i.val * q + j'.val at hidx
      omega⟩
    let levels := (Finset.univ : Finset (Fin q)).map fromLevel
    have hcardLevels : levels.card = q := by simp [levels]
    have hsub : levels ⊆ ((C i).filter p).image x := by
      intro t ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
      have hmem : enum (idx i j) ∈ S := S.orderEmbOfFin_mem rfl _
      obtain ⟨z, hz, hzx, hzp⟩ := hw (enum (idx i j)) hmem
      have hlo : (ends i).1 ≤ enum (idx i j) := by
        apply enum.monotone
        change i.val * q + 0 ≤ i.val * q + j.val
        omega
      have hhi : enum (idx i j) ≤ (ends i).2 := by
        apply enum.monotone
        change i.val * q + j.val ≤ i.val * q + (q - 1)
        have hj := j.isLt
        omega
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hz, hzx ▸ hlo, hzx ▸ hhi⟩, hzp⟩, hzx⟩
    exact hcardLevels ▸ (Finset.card_le_card hsub).trans Finset.card_image_le
  let cap := 4 * D * q
  let G := (Finset.univ : Finset (Fin k)).filter (fun i => (C i).card ≤ cap)
  let bad := (Finset.univ : Finset (Fin k)).filter (fun i => cap < (C i).card)
  have hpartition : G.card + bad.card = k := by
    simpa only [not_le, Finset.card_univ, Fintype.card_fin] using
      Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin k)))
        (fun i => (C i).card ≤ cap)
  have hmass : bad.card * cap ≤ P.card := calc
    _ = ∑ _i ∈ bad, cap := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, (C i).card := Finset.sum_le_sum (fun _ hi => (Finset.mem_filter.mp hi).2.le)
    _ = (bad.biUnion C).card := (Finset.card_biUnion (fun _ _ _ _ hne => hdisj hne)).symm
    _ ≤ P.card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpi).1
  have hstrict : P.card < D * (q * (k + 1)) := hdens.trans_lt <|
    (Nat.mul_lt_mul_left (by omega)).mpr (Nat.lt_mul_div_succ S.card hqpos)
  have hbad : 4 * bad.card < k + 1 := Nat.lt_of_mul_lt_mul_left (a := D*q) <| calc
    _ = bad.card * cap := by unfold cap; ring
    _ ≤ P.card := hmass
    _ < D * (q * (k + 1)) := hstrict
    _ = _ := by ring
  have hG : H ≤ G.card := by omega
  refine ⟨G.image ends, ?_, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ hends]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hproper i, (Finset.mem_filter.mp hi).2,
      hlevels i (fun p => y p ≤ c) (fun _ ht => (hpair _ ht).1),
      hlevels i (fun p => d ≤ y p) (fun _ ht => (hpair _ ht).2)⟩
  · intro z hz w hw hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact hdisj fun hij => hne (congrArg ends hij)

end BLBC
