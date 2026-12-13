import BLBC.FanCount
import BLBC.Ranks

noncomputable section

open Finset
open Classical

namespace BLBC

private theorem pos_rank_mem {P : Cloud} {f : Point → ℝ} {p : Point} (hp : p ∈ P) :
    0 < posRank P f p ∧ posRank P f p ≤ P.card :=
  ⟨card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, le_rfl⟩⟩, card_filter_le _ _⟩

private theorem pos_rank_le {P : Cloud} {f : Point → ℝ} {p q : Point} (h : f p ≤ f q) :
    posRank P f p ≤ posRank P f q :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h⟩)

private def rankSlice (P : Cloud) (f : Point → ℝ) (a b : ℕ) : Cloud :=
  P.filter (fun p => a < posRank P f p ∧ posRank P f p ≤ b)

private theorem rank_slice_closed (P : Cloud) {f : Point → ℝ} (hf : AffCoord f) (a b : ℕ) :
    ClosedIn (rankSlice P f a b) P := by
  refine ⟨filter_subset _ _, ?_⟩
  intro p q z hp hq hz hs
  obtain ⟨_, hp₁, hp₂⟩ := mem_filter.mp hp
  obtain ⟨_, hq₁, hq₂⟩ := mem_filter.mp hq
  have hbet := coord_between hf hs
  apply mem_filter.mpr
  rcases le_total (f p) (f q) with hpq | hqp
  · rw [min_eq_left hpq, max_eq_right hpq] at hbet
    exact ⟨hz, hp₁.trans_le (pos_rank_le hbet.1), (pos_rank_le hbet.2).trans hq₂⟩
  · rw [min_eq_right hqp, max_eq_left hqp] at hbet
    exact ⟨hz, hq₁.trans_le (pos_rank_le hbet.1), (pos_rank_le hbet.2).trans hp₂⟩

private theorem rank_slice_card {P : Cloud} {f : Point → ℝ}
    (h : Set.InjOn f (P : Set Point)) (a b : ℕ) (hb : b ≤ P.card) :
    (rankSlice P f a b).card = b - a := by
  let r := posRank P f
  have hr := pos_inj h
  have hcover : P.image r = Ioc 0 P.card := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      exact mem_Ioc.mpr (pos_rank_mem hp)
    · rw [card_image_of_injOn hr, Nat.card_Ioc, Nat.sub_zero]
  have himage : (rankSlice P f a b).image r = Ioc a b := by
    ext j
    constructor
    · intro hj
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
      exact mem_Ioc.mpr (mem_filter.mp hp).2
    · intro hj
      obtain ⟨hja, hjb⟩ := mem_Ioc.mp hj
      have hja₀ : 0 < j := (Nat.zero_le a).trans_lt hja
      have hmem : j ∈ P.image r := hcover ▸ mem_Ioc.mpr ⟨hja₀, hjb.trans hb⟩
      obtain ⟨p, hp, hpj⟩ := mem_image.mp hmem
      change posRank P f p = j at hpj
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, by rwa [hpj], by rwa [hpj]⟩, hpj⟩
  have hinj : Set.InjOn r (rankSlice P f a b : Set Point) :=
    hr.mono (filter_subset _ _)
  rw [← card_image_of_injOn hinj, himage, Nat.card_Ioc]

private theorem rank_bins_dense {P : Cloud} {f : Point → ℝ} (hf : AffCoord f)
    {J w n : ℕ} (hJ : 0 < J) (hw : 0 < w) (hcard : P.card = J * w) (hn : 1 ≤ n)
    {T : Finset PointTriple} (hT : ∀ t ∈ T,
      t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P ∧ t.2.2 ∈ openSegment ℝ t.1 t.2.1 ∧
      posRank P f t.1 + w ≤ posRank P f t.2.2 ∧ posRank P f t.2.2 + w ≤ posRank P f t.2.1)
    (hmany : J ^ 3 * n ^ 2 ≤ T.card) :
    ∃ A B C : Cloud, ClosedIn A P ∧ ClosedIn B P ∧ ClosedIn C P ∧
      (∀ p ∈ A, ∀ z ∈ B, f p < f z) ∧ (∀ z ∈ B, ∀ q ∈ C, f z < f q) ∧
      n ^ 2 ≤ ((A ×ˢ B ×ˢ C).filter
        (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)).card := by
  classical
  let r := posRank P f
  let bin (p : Point) := (r p - 1) / w
  let block (i : ℕ) := rankSlice P f (i * w) ((i + 1) * w)
  have hBin (p : Point) (hp : p ∈ P) : p ∈ block (bin p) ∧ bin p < J := by
    have ⟨hr₀, hrP⟩ := pos_rank_mem (f := f) hp
    have hLow := Nat.div_mul_le_self (r p - 1) w
    have hUp := Nat.lt_mul_div_succ (r p - 1) hw
    rw [mul_comm] at hUp
    refine ⟨mem_filter.mpr ⟨hp, ?_, ?_⟩, ?_⟩
    · change bin p * w < r p
      dsimp only [bin, r] at *
      omega
    · change r p ≤ (bin p + 1) * w
      dsimp only [bin, r] at *
      omega
    · apply (Nat.div_lt_iff_lt_mul hw).mpr
      dsimp only [r]
      omega
  have hGap {p q : Point} (hp : p ∈ P) (hq : q ∈ P) (hgap : r p + w ≤ r q) :
      bin p < bin q := by
    apply lt_of_not_ge
    intro h
    have hpL : bin p * w < r p := (mem_filter.mp (hBin p hp).1).2.1
    have hqU : r q ≤ (bin q + 1) * w := (mem_filter.mp (hBin q hq).1).2.2
    have hmul : (bin q + 1) * w ≤ (bin p + 1) * w := Nat.mul_le_mul_right w (Nat.succ_le_succ h)
    simp only [Nat.add_mul, one_mul] at hmul hqU
    omega
  have hSorted {i j : ℕ} (hij : i < j) (p : Point) (hp : p ∈ block i)
      (q : Point) (hq : q ∈ block j) : f p < f q := by
    have hpU : r p ≤ (i + 1) * w := (mem_filter.mp hp).2.2
    have hqL : j * w < r q := (mem_filter.mp hq).2.1
    have hmul : (i + 1) * w ≤ j * w := Nat.mul_le_mul_right w (by omega)
    exact lt_of_not_ge (fun h => (not_lt_of_ge (pos_rank_le h)) (hpU.trans_lt (hmul.trans_lt hqL)))
  let bins := range J ×ˢ range J ×ˢ range J
  let box (t : PointTriple) := (bin t.1, bin t.2.2, bin t.2.1)
  have hBox (t : PointTriple) (ht : t ∈ T) : box t ∈ bins := by
    obtain ⟨hp, hq, hz, _, _, _⟩ := hT t ht
    exact mem_product.mpr ⟨mem_range.mpr (hBin _ hp).2,
      mem_product.mpr ⟨mem_range.mpr (hBin _ hz).2, mem_range.mpr (hBin _ hq).2⟩⟩
  have hBcard : bins.card = J ^ 3 := by simp [bins, card_product, pow_succ, Nat.mul_assoc]
  have hTpos : 0 < T.card := (Nat.mul_pos (Nat.pow_pos hJ) (Nat.pow_pos (by omega))).trans_le hmany
  let size (b : ℕ × ℕ × ℕ) := (T.filter (fun t => box t = b)).card
  obtain ⟨t₀, ht₀⟩ := card_pos.mp hTpos
  obtain ⟨b, _, hmax⟩ := bins.exists_max_image size ⟨box t₀, hBox t₀ ht₀⟩
  have hbinpos : 0 < bins.card := card_pos.mpr ⟨box t₀, hBox t₀ ht₀⟩
  have hbound : T.card ≤ bins.card * size b := calc
    _ = ∑ a ∈ bins, size a := card_eq_sum_card_fiberwise hBox
    _ ≤ ∑ _a ∈ bins, size b := sum_le_sum hmax
    _ = _ := by simp [nsmul_eq_mul]
  have hbcount : n ^ 2 ≤ size b := by
    have hsum : bins.card * n ^ 2 ≤ T.card := by rwa [hBcard]
    exact Nat.le_of_mul_le_mul_left (hsum.trans hbound) hbinpos
  let S := T.filter (fun t => box t = b)
  have hSpos : 0 < S.card := (Nat.pow_pos (by omega)).trans_le hbcount
  obtain ⟨t, ht⟩ := card_pos.mp hSpos
  obtain ⟨htT, htbox⟩ := mem_filter.mp ht
  obtain ⟨hp, hq, hz, _, hgap₁, hgap₂⟩ := hT t htT
  have hb₁ : b.1 < b.2.1 := by
    rw [← htbox]
    exact hGap hp hz hgap₁
  have hb₂ : b.2.1 < b.2.2 := by
    rw [← htbox]
    exact hGap hz hq hgap₂
  refine ⟨block b.1, block b.2.1, block b.2.2, rank_slice_closed P hf _ _, rank_slice_closed P hf _ _,
    rank_slice_closed P hf _ _, hSorted hb₁, hSorted hb₂, hbcount.trans ?_⟩
  apply card_le_card_of_injOn (fun t : PointTriple => (t.1, t.2.2, t.2.1))
  · intro t ht
    obtain ⟨htT, htbox⟩ := mem_filter.mp ht
    obtain ⟨hp, hq, hz, hseg, _, _⟩ := hT t htT
    rw [← htbox]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(hBin _ hp).1,
      mem_product.mpr ⟨(hBin _ hz).1, (hBin _ hq).1⟩⟩, hseg⟩
  · intro t _ t' _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₂
    exact Prod.ext h₁ (Prod.ext h₄ h₃)

/-- A sufficiently large ordered cloud of size M*n has three disjoint ordered
closed blocks that support at least n^2 blocker triples. -/
theorem triple_block {k l N : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k) (hN : 1 ≤ N) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {n : ℕ} {P : Cloud} {f : Point → ℝ},
      1 ≤ n → Bad P (k + 1) l → AffCoord f → Set.InjOn f (P : Set Point) → P.card = M * n →
      ∃ A B C : Cloud, ClosedIn A P ∧ ClosedIn B P ∧ ClosedIn C P ∧
        (∀ p ∈ A, ∀ z ∈ B, f p < f z) ∧ (∀ z ∈ B, ∀ q ∈ C, f z < f q) ∧
        n ^ 2 ≤ ((A ×ˢ B ×ˢ C).filter
          (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)).card := by
  classical
  let H := (10 * l + 10) * N
  let J := 2 * H
  let M := J * J ^ 3
  have hH : 0 < H := Nat.mul_pos (by omega) (by omega)
  have hJ : 0 < J := Nat.mul_pos (by decide) hH
  refine ⟨M, Nat.mul_pos hJ (Nat.pow_pos hJ), ?_⟩
  intro n P f hn hb hf hinj hcard
  let w := J ^ 3 * n
  let mid := H * w
  have hw : 0 < w := Nat.mul_pos (Nat.pow_pos hJ) (by omega)
  have hcardJ : P.card = J * w := by rw [hcard]; simp only [M, w, Nat.mul_assoc]
  have hcardMid : P.card = 2 * mid := by rw [hcardJ]; simp only [J, mid, Nat.mul_assoc]
  let A := rankSlice P f 0 mid
  let B := rankSlice P f mid (2 * mid)
  have hA : A.card = mid := by
    dsimp only [A]
    rw [rank_slice_card hinj 0 mid (by omega), Nat.sub_zero]
  have hB : B.card = mid := by
    dsimp only [B]
    rw [rank_slice_card hinj mid (2 * mid) (by omega)]
    omega
  have hbig : (10 * l + 10) * w * N ≤ A.card := by
    rw [hA]
    dsimp only [mid, H]
    exact le_of_eq (by ring)
  have ha : A ⊆ P := filter_subset _ _
  have hbClosed : ClosedIn B P := rank_slice_closed P hf _ _
  let r := posRank P f
  have hbefore (p : Point) (hp : p ∈ A) (q : Point) (hq : q ∈ B) : r p < r q :=
    (mem_filter.mp hp).2.2.trans_lt (mem_filter.mp hq).2.1
  have hbet (p : Point) (hp : p ∈ A) (q : Point) (hq : q ∈ B) (z : Point) (hz : z ∈ P)
      (hs : z ∈ openSegment ℝ p q) : r p < r z ∧ r z < r q := by
    have hpq : f p < f q := lt_of_not_ge (fun h => (not_lt_of_ge (pos_rank_le h)) (hbefore p hp q hq))
    have ⟨hl, hh⟩ := coord_strict hf hs hpq
    exact ⟨pos_strict (ha hp) hz hl, pos_strict hz (hbClosed.sub hq) hh⟩
  obtain ⟨T, hcount, hT, _⟩ :=
    fan_count_many ih hb ha hbClosed hw (hA.trans hB.symm) hbig r (pos_inj hinj) hbefore hbet
  have hwn : n ≤ w := by
    have hJ₃ : 1 ≤ J ^ 3 := Nat.pow_pos hJ
    simpa only [one_mul] using Nat.mul_le_mul_right n hJ₃
  have hwA : w ≤ A.card := by
    rw [hA]
    simpa only [one_mul] using Nat.mul_le_mul_right w (show 1 ≤ H from hH)
  have hmany : J ^ 3 * n ^ 2 ≤ T.card := calc
    _ = w * n := by dsimp only [w]; ring
    _ ≤ A.card * w := Nat.mul_le_mul hwA hwn
    _ ≤ _ := hcount
  apply rank_bins_dense hf hJ hw hcardJ hn _ hmany
  intro t ht
  obtain ⟨hp, hq, hz, hseg, hl, hh⟩ := hT t ht
  exact ⟨ha hp, hbClosed.sub hq, hz, hseg, hl, hh⟩

end BLBC





