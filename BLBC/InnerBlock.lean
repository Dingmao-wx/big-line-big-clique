import BLBC.Stretch

noncomputable section

open Finset

namespace BLBC

private theorem inner_ratio_bound {J : ℕ} {G C K : ℝ}
    (hj : 1 ≤ J) (hc : 1 ≤ C) (hk : 1 ≤ K) (hg : K * C ^ 2 < G) :
    1 < G / C ∧ K * (G ^ J) ^ 2 < (G / C) ^ (4 * J) := by
  have hc₀ : 0 < C := zero_lt_one.trans_le hc
  have hc₂ : C ≤ C ^ 2 := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hc hc₀.le
  have hGC : C < G := hc₂.trans_lt ((le_mul_of_one_le_left (sq_nonneg C) hk).trans_lt hg)
  have hG : 0 < G := hc₀.trans hGC
  have hq : 1 < G / C := (lt_div_iff₀ hc₀).mpr (by simpa using hGC)
  have hsq : K * G < (G / C) ^ 2 := by
    have h := mul_lt_mul_of_pos_right hg hG
    rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hc₀)]
    convert h using 1 <;> ring
  have hkj : K ≤ K ^ (2 * J) := by
    simpa only [pow_one] using pow_le_pow_right₀ hk (show 1 ≤ 2 * J by omega)
  refine ⟨hq, ?_⟩
  calc
    _ ≤ K ^ (2 * J) * (G ^ J) ^ 2 := mul_le_mul_of_nonneg_right hkj (sq_nonneg _)
    _ = (K * G) ^ (2 * J) := by rw [mul_pow, ← pow_mul, Nat.mul_comm J 2]
    _ < ((G / C) ^ 2) ^ (2 * J) :=
      pow_lt_pow_left₀ hsq (mul_nonneg (zero_le_one.trans hk) hG.le) (by omega)
    _ = _ := by rw [← pow_mul, ← Nat.mul_assoc]

/-- A sufficiently large bounded-ratio interval contains a consecutive
block whose coordinates are comparable and whose intersection with `B` is small. -/
theorem inner_block {P B : Cloud} {X : Point → ℝ} {w J t H : ℕ} {G M K d : ℝ}
    (hi : Set.InjOn X (P : Set Point)) (_hp : ∀ p ∈ P, 0 < X p)
    (hj : 1 ≤ J) (ht : 1 ≤ t) (_hh : 1 ≤ H) (hm : 1 ≤ M) (hk : 1 ≤ K)
    (hg : K * (64 * M) ^ 2 < G) (hd : 0 < d)
    (hbig : 16 * J * t ≤ ((rankWindow P X 0 (2 * w)).filter
      fun p => d ≤ X p ∧ X p ≤ K * (G ^ J) ^ 2 * d).card)
    (hbad : H * B.card ≤ J * t) (hsize : 2 * w ≤ P.card) :
    ∃ i : ℕ, i + 2 * t ≤ 2 * w ∧ H * ((rankWindow P X i (i + 2 * t)) ∩ B).card ≤ t ∧
      ∀ p ∈ rankWindow P X i (i + 2 * t), ∀ q ∈ rankWindow P X i (i + 2 * t),
        64 * M * X q ≤ G * X p := by
  classical
  let C : ℝ := 64 * M
  let Q : ℝ := G / C
  obtain ⟨hQ, hratio⟩ := inner_ratio_bound hj (show 1 ≤ C by dsimp [C]; linarith) hk hg
  have hC : 0 < C := by dsimp [C]; linarith
  have hG : 0 < G := hC.trans (by simpa only [one_mul] using (lt_div_iff₀ hC).mp hQ)
  let band := (rankWindow P X 0 (2 * w)).filter fun p => d ≤ X p ∧ X p ≤ K * (G ^ J) ^ 2 * d
  let N := 8 * J
  let step := 2 * t
  have hmultip : N * step = 16 * J * t := by dsimp only [N, step]; ring
  have hwide : N * step ≤ band.card := hmultip.symm ▸ hbig
  have hband : band.Nonempty := card_pos.mp ((Nat.mul_pos (by dsimp [N]; omega)
    (by dsimp [step]; omega)).trans_le hwide)
  obtain ⟨p₀, hp₀, hmin⟩ := band.exists_min_image (posRank P X) hband
  obtain ⟨p₁, hp₁, hmax⟩ := band.exists_max_image (posRank P X) hband
  obtain ⟨hp₀P, hp₀Rank, hp₀Top⟩ := mem_rankWindow.mp (mem_filter.mp hp₀).1
  obtain ⟨hp₁P, _, hp₁Top⟩ := mem_rankWindow.mp (mem_filter.mp hp₁).1
  let start := posRank P X p₀ - 1
  let stop := posRank P X p₁
  have hloRank : start + 1 = posRank P X p₀ := by dsimp only [start]; omega
  have hstart : start ≤ stop := by have h := hmax p₀ hp₀; omega
  have hspan : N * step ≤ stop - start := by
    have hsub : band ⊆ rankWindow P X start stop := by
      intro p hpb
      exact mem_rankWindow.mpr ⟨(mem_rankWindow.mp (mem_filter.mp hpb).1).1,
        by have h := hmin p hpb; omega, hmax p hpb⟩
    have hc := card_le_card hsub
    rw [rankWindow_card hi hstart (hp₁Top.trans hsize)] at hc
    exact hwide.trans hc
  let index (j : ℕ) := start + j * step
  have hindex (j : ℕ) : index (j + 1) = index j + step := by dsimp only [index]; ring
  have hindMono : Monotone index := fun _ _ h =>
    Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hcap (j : ℕ) (hj : j ≤ N) : index j ≤ stop := by
    have h := hindMono hj
    have h' : index N ≤ stop := by dsimp only [index]; omega
    exact h.trans h'
  have hends (j : ℕ) (hj : j < N) : ∃ p q : Point, p ∈ P ∧ q ∈ P ∧
      posRank P X p = index j + 1 ∧ posRank P X q = index (j + 1) := by
    have htop : index (j + 1) ≤ P.card := (hcap _ (Nat.succ_le_of_lt hj)).trans (hp₁Top.trans hsize)
    have hlt : index j + 1 ≤ index (j + 1) := by rw [hindex]; dsimp only [step]; omega
    obtain ⟨p, hpr, hpr'⟩ := pos_at hi (index j + 1) (by omega) (hlt.trans htop)
    obtain ⟨q, hqr, hqr'⟩ := pos_at hi (index (j + 1)) (by omega) htop
    exact ⟨p, q, hpr, hqr, hpr', hqr'⟩
  choose! p q hpP hqP hpR hqR using hends
  let block (j : ℕ) := rankWindow P X (index j) (index (j + 1))
  have hple {a b : Point} (ha : a ∈ P) (hb : b ∈ P) (h : posRank P X a ≤ posRank P X b) :
      X a ≤ X b := le_of_not_gt (fun h' => (not_lt_of_ge h) (pos_strict hb ha h'))
  have hleft (j : ℕ) (hj : j < N) : d ≤ X (p j) := by
    apply (mem_filter.mp hp₀).2.1.trans
    apply hple hp₀P (hpP j hj)
    rw [← hloRank, hpR j hj]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) 1
  have hright (j : ℕ) (hj : j < N) : X (q j) ≤ K * (G ^ J) ^ 2 * d := by
    apply le_trans _ (mem_filter.mp hp₁).2.2
    apply hple (hqP j hj) hp₁P
    rw [hqR j hj]
    exact hcap _ (Nat.succ_le_of_lt hj)
  have hsep (j : ℕ) (hj : j + 1 < N) : X (q j) ≤ X (p (j + 1)) := by
    apply hple (hqP j (by omega)) (hpP (j + 1) hj)
    rw [hqR j (by omega), hpR (j + 1) hj]
    omega
  let good (j : ℕ) : Prop := H * (block j ∩ B).card ≤ t
  let bad := (range N).filter fun j => t < H * (block j ∩ B).card
  let count (n : ℕ) := ((range n).filter good).card
  have hpartition : count N + bad.card = N := by
    simpa only [count, bad, good, not_le, card_range] using
      (filter_card_add_filter_neg_card_eq_card (s := range N) good)
  have hdisj {j k : ℕ} (hjk : j < k) : Disjoint (block j ∩ B) (block k ∩ B) := by
    refine disjoint_left.mpr fun _ hj hk => ?_
    have hj' := (mem_rankWindow.mp (mem_inter.mp hj).1).2.2
    have hk' := (mem_rankWindow.mp (mem_inter.mp hk).1).2.1
    exact (not_lt_of_ge (hj'.trans (hindMono (Nat.succ_le_of_lt hjk)))) hk'
  -- Disjoint blocks can charge each point of B at most once.
  have hbadCard : bad.card * t ≤ J * t := calc
    _ = ∑ _j ∈ bad, t := by simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ bad, H * (block j ∩ B).card := sum_le_sum fun _ hj => (mem_filter.mp hj).2.le
    _ = H * (bad.biUnion fun j => block j ∩ B).card := by
      rw [card_biUnion, mul_sum]
      intro j _ k _ hne
      rcases lt_or_gt_of_ne hne with hjk | hkj
      · exact hdisj hjk
      · exact (hdisj hkj).symm
    _ ≤ H * B.card := Nat.mul_le_mul_left _ (card_le_card (by
      intro z hz
      obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hz
      exact (mem_inter.mp hzj).2))
    _ ≤ _ := hbad
  have hcount : 4 * J ≤ count N := by
    have hbJ : bad.card ≤ J := (Nat.le_of_mul_le_mul_right hbadCard (by omega))
    change count N + bad.card = 8 * J at hpartition
    omega
  apply Classical.byContradiction
  intro hno
  push_neg at hno
  have hfail (j : ℕ) (hj : j < N) (hjg : good j) : Q * X (p j) ≤ X (q j) := by
    obtain ⟨u, hu, v, hv, hbadRatio⟩ := hno (index j) (by
      rw [← hindex]
      exact (hcap _ (Nat.succ_le_of_lt hj)).trans hp₁Top) (by simpa only [good, block, hindex, step] using hjg)
    have hpu : X (p j) ≤ X u := by
      apply hple (hpP j hj) (mem_rankWindow.mp hu).1
      rw [hpR j hj]
      have h := (mem_rankWindow.mp hu).2.1
      omega
    have hvq : X v ≤ X (q j) := by
      apply hple (mem_rankWindow.mp hv).1 (hqP j hj)
      rw [hqR j hj, hindex]
      exact (mem_rankWindow.mp hv).2.2
    have hlt : G * X (p j) < C * X (q j) := calc
      _ ≤ G * X u := mul_le_mul_of_nonneg_left hpu hG.le
      _ < C * X v := hbadRatio
      _ ≤ C * X (q j) := mul_le_mul_of_nonneg_left hvq hC.le
    apply le_of_lt
    dsimp only [Q]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hC, mul_comm (X (q j)) C]
    exact hlt
  let F (n : ℕ) : ℝ := if n = 0 then d else X (q (n - 1))
  -- Each good block contributes one multiplicative factor to the span.
  have hacc (n : ℕ) (hn : n ≤ N) : Q ^ count n * d ≤ F n := by
    induction n with
    | zero => simp [F, count]
    | succ n ih =>
      have hn' : n < N := by omega
      have hstep : F n ≤ X (p n) := by
        cases n with
        | zero => simpa [F] using hleft 0 hn'
        | succ n => simpa [F] using hsep n hn'
      have hprev := (ih hn'.le).trans hstep
      have hFn : F (n + 1) = X (q n) := by simp [F]
      rw [hFn]
      by_cases hnG : good n
      · have hc : count (n + 1) = count n + 1 := by
          simp [count, range_succ, filter_insert, hnG]
        rw [hc, show Q ^ (count n + 1) * d = Q * (Q ^ count n * d) by rw [pow_succ]; ring]
        exact (mul_le_mul_of_nonneg_left hprev (zero_lt_one.trans hQ).le).trans (hfail n hn' hnG)
      · have hc : count (n + 1) = count n := by simp [count, range_succ, filter_insert, hnG]
        rw [hc]
        refine hprev.trans (hple (hpP n hn') (hqP n hn') ?_)
        rw [hpR n hn', hqR n hn', hindex]
        dsimp only [step]
        omega
  have hnpos : 0 < N := by dsimp only [N]; omega
  have hupper : F N ≤ K * (G ^ J) ^ 2 * d := by
    simpa [F, hnpos.ne'] using hright (N - 1) (by omega)
  have hpow : Q ^ (4 * J) * d ≤ K * (G ^ J) ^ 2 * d := calc
    _ ≤ Q ^ count N * d := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ.le hcount) hd.le
    _ ≤ F N := hacc N le_rfl
    _ ≤ _ := hupper
  exact (not_lt_of_ge hpow) (mul_lt_mul_of_pos_right hratio hd)

end BLBC
