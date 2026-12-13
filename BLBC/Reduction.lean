import BLBC.Normalize
import BLBC.FanCount
import BLBC.FanBound
import BLBC.Small

namespace BLBC

def Uniform (k l : ℕ) : Prop :=
  ∃ m : ℕ, ∃ K : ℝ, 1 ≤ m ∧ 1 ≤ K ∧ ∀ P : Cloud, Bad P k l → Controlled m K P

theorem threshold_succ_of_uniform {k l : ℕ} (hl : 0 < l) (ih : Threshold k l)
    (hu : Uniform (k+1) l) : Threshold (k+1) l := by
  obtain ⟨N, hN⟩ := ih
  obtain ⟨m, K, hm, hk, hctrl⟩ := hu
  let s := (10*l+10)*N+4
  have hs : 4 ≤ s := by unfold s; omega
  obtain ⟨d, hd, hnorm⟩ := norm_ranks hm hs hk
  obtain ⟨H, hH⟩ := fan_bound (D := 6*s) hm hk hl hd (by omega) hctrl
  let n := m+H+1
  have hn : 1 ≤ n := by unfold n; omega
  have hsn : 0 < s*n := Nat.mul_pos (by omega) hn
  refine ⟨6*s*n, fun P' hbig => ?_⟩
  by_contra h
  obtain ⟨P, hc, hb⟩ := size_monotone (show Bad P' (k+1) l from not_or.mp h) _ hbig
  obtain ⟨u, ha, hi, hsep⟩ := hnorm n (by unfold n; omega) P hc (hctrl P hb)
  obtain ⟨v, hv, _⟩ := hctrl P hb P (ClosedIn.refl P) u.ev u.aff
  have hc' : P.card = 6*(s*n) := hc.trans (Nat.mul_assoc _ _ _)
  obtain ⟨A, hAc, hAs, hA⟩ := pos_block hv hi u.aff (a := s*n) (b := 2*(s*n))
    (by omega) (by omega)
  obtain ⟨B, hBc, hBs, hB⟩ := pos_block hv hi u.aff (a := 4*(s*n)) (b := 5*(s*n))
    (by omega) (by omega)
  have hcard : A.card = s*n := by omega
  have hmass : (10*l+10)*n*N ≤ A.card := by
    rw [hcard, show (10*l+10)*n*N = (10*l+10)*N*n by ring]
    exact Nat.mul_le_mul_right _ (by unfold s; omega)
  let r := posRank P u.ev
  have hbefore : ∀ p ∈ A, ∀ q ∈ B, r p < r q := by
    intro p hp q hq
    exact lt_of_le_of_lt ((hA p).mp hp).2.2
      (lt_of_le_of_lt (by omega : 2*(s*n) ≤ 4*(s*n)) ((hB q).mp hq).2.1)
  have hbet : ∀ p ∈ A, ∀ q ∈ B, ∀ z ∈ P, z ∈ openSegment ℝ p q → r p < r z ∧ r z < r q := by
    intro p hp q hq z hz hzseg
    have hp' := hAc.sub hp
    have hq' := hBc.sub hq
    have hpq : u.ev p < u.ev q := by
      by_contra! hle
      apply not_le.mpr (hbefore p hp q hq)
      unfold r posRank
      exact Finset.card_le_card fun _ ht => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans hle⟩
    obtain ⟨h₁, h₂⟩ := coord_strict u.aff hzseg hpq
    exact ⟨pos_strict hp' hz h₁, pos_strict hz hq' h₂⟩
  obtain ⟨p, hp, Q, hQ, hcount, hblock⟩ :=
    fan_count hN hb hAc.sub hBc hn (by omega) hmass (by omega) r (pos_inj hi) hbefore hbet
  have bound : Q.card ≤ H := by
    apply hH P Q u p hb ha hi (fun _ hq => hBc.sub (hQ hq))
    · rw [hc]
      exact Nat.mul_le_mul_left _ hcount
    intro q hq
    obtain ⟨z, hz, hzseg, hpz, hzq⟩ := hblock q hq
    obtain ⟨hpp, hpr, _⟩ := (hA p).mp hp
    obtain ⟨hqp, _, hqr⟩ := (hB q).mp (hQ hq)
    change posRank P u.ev p + n ≤ posRank P u.ev z at hpz
    change posRank P u.ev z + n ≤ posRank P u.ev q at hzq
    rw [← Nat.mul_assoc] at hqr
    exact ⟨z, hz, hzseg, (hsep p hpp z hz hpr.le hpz (by omega)).1,
      (hsep z hz q hqp (by omega) hzq hqr).1, (hsep p hpp q hqp hpr.le (by omega) hqr).2⟩
  unfold n at hcount
  omega

theorem conjecture_of_uniform (bound : ∀ k l : ℕ, 4 ≤ k → 4 ≤ l →
    Threshold (k-1) l → ¬ Threshold k l → Uniform k l) : Conjecture := by
  intro k l hk hl
  by_cases hsmall : l ≤ 3
  · exact threshold_small_line k l hsmall
  induction k with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 => exact threshold_one l
    | 1 => exact threshold_two l
    | 2 => exact threshold_three l
    | j+3 =>
      have prev := ih (by omega)
      by_contra hf
      exact hf (threshold_succ_of_uniform hl prev (bound _ _ (by omega) (by omega) prev hf))

end BLBC
