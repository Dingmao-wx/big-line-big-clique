import BLBC.ListExists
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section

open Finset

namespace BLBC

private theorem exists_sample_median (S : Cloud) (hS : S.Nonempty) (v : Point → ℝ) :
    ∃ z : ℝ, (∀ t : ℝ, z ≤ t ↔ (S.card + 1) / 2 ≤ (S.filter fun p => v p ≤ t).card) ∧
      (∃ p ∈ S, v p = z) ∧
      S.card ≤ (S.filter fun p => v p ≤ z).card * 2 ∧
      S.card ≤ (S.filter fun p => z ≤ v p).card * 2 := by
  let k := (S.card + 1) / 2
  have hpos : 0 < S.card := card_pos.mpr hS
  have hk : 1 ≤ (k : ℤ) := by dsimp [k]; omega
  have hkS : (k : ℤ) ≤ S.card := by dsimp [k]; omega
  obtain ⟨u, hu⟩ := listed_exists S v
  let z := u k
  have hle (t : ℝ) : z ≤ t ↔ k ≤ (S.filter fun p => v p ≤ t).card := by
    simpa only [Int.ofNat_le] using hu.lecut (k : ℤ) hk hkS t
  have hweak : k ≤ (S.filter fun p => v p ≤ z).card := (hle z).mp le_rfl
  have hstrict : (S.filter fun p => v p < z).card < k := by
    apply lt_of_not_ge
    intro h
    exact (lt_irrefl z) ((hu.ltcut (k : ℤ) hk hkS z).mpr (by exact_mod_cast h))
  have hpoint : ∃ p ∈ S, v p = z := by
    by_contra! hnone
    have heq : (S.filter fun p => v p ≤ z) = S.filter (fun p => v p < z) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 (hnone p h.1)⟩, fun h => ⟨h.1, h.2.le⟩⟩
    rw [heq] at hweak
    omega
  have hpart := filter_card_add_filter_neg_card_eq_card (s := S) (fun p => v p < z)
  simp only [not_lt] at hpart
  refine ⟨z, hle, hpoint, ?_, ?_⟩
  · dsimp only [k] at hweak
    omega
  · dsimp only [k] at hstrict
    omega

private theorem continuous_medians (S : Cloud) (hS : S.Nonempty) (f g : Point → ℝ) :
    ∃ μ : ℝ → ℝ, Continuous μ ∧ ∀ s : ℝ,
      (∃ p ∈ S, g p - s * f p = μ s) ∧
      S.card ≤ (S.filter fun p => g p - s * f p ≤ μ s).card * 2 ∧
      S.card ≤ (S.filter fun p => μ s ≤ g p - s * f p).card * 2 := by
  let v (s : ℝ) (p : Point) := g p - s * f p
  have hmed (s : ℝ) := exists_sample_median S hS (v s)
  choose μ hμ using hmed
  refine ⟨μ, ?_, fun s => (hμ s).2⟩
  obtain ⟨M, hM⟩ := (S.finite_toSet.image (fun p => |f p|)).bddAbove
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (p : Point) (hp : p ∈ S) : |f p| ≤ C :=
    (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  have hval (s t : ℝ) (p : Point) (hp : p ∈ S) :
      |v s p - v t p| ≤ C * |s - t| := by
    rw [show v s p - v t p = -(s - t) * f p by dsimp [v]; ring, abs_mul, abs_neg, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound p hp) (abs_nonneg _)
  have hμle (s t : ℝ) : μ s ≤ μ t + C * |s - t| := by
    apply ((hμ s).1 _).mpr
    have hcount := ((hμ t).1 (μ t)).mp le_rfl
    refine hcount.trans (card_le_card ?_)
    intro p hp
    obtain ⟨hpS, hpt⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hpS, ?_⟩
    linarith only [le_abs_self (v s p - v t p), hval s t p hpS, hpt]
  have hLip : LipschitzWith ⟨C, hC⟩ μ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    change dist (μ s) (μ t) ≤ C * dist s t
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    constructor
    · have h := hμle t s
      rw [abs_sub_comm t s] at h
      linarith only [h]
    · linarith only [hμle s t]
  exact hLip.continuous

/-- Two finite clouds strictly separated by f admit a common bisector of
the form g − s*f = t. Each closed side contains at least half of each cloud. -/
theorem bisect {A B : Cloud} (hA : A.Nonempty) (hB : B.Nonempty) (f g : Point → ℝ)
    (hsep : ∀ p ∈ A, ∀ q ∈ B, f p < f q) :
    ∃ s t : ℝ, ∀ S : Cloud, S = A ∨ S = B →
      S.card ≤ (S.filter fun p => g p - s * f p ≤ t).card * 2 ∧
      S.card ≤ (S.filter fun p => t ≤ g p - s * f p).card * 2 := by
  obtain ⟨μA, hcontA, hμA⟩ := continuous_medians A hA f g
  obtain ⟨μB, hcontB, hμB⟩ := continuous_medians B hB f g
  let ratio (pq : Point × Point) := (g pq.2 - g pq.1) / (f pq.2 - f pq.1)
  let slopes := (A ×ˢ B).finite_toSet.image ratio
  obtain ⟨L, hL⟩ := slopes.bddBelow
  obtain ⟨R, hR⟩ := slopes.bddAbove
  have hcross (p : Point) (hp : p ∈ A) (q : Point) (hq : q ∈ B) :
      (g p - L * f p ≤ g q - L * f q) ∧ (g q - R * f q ≤ g p - R * f p) := by
    have hpos := sub_pos.mpr (hsep p hp q hq)
    have hmem : ratio (p, q) ∈ ratio '' (↑(A ×ˢ B) : Set (Point × Point)) :=
      ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, rfl⟩
    have hlo := (le_div_iff₀ hpos).mp (hL hmem)
    have hhi := (div_le_iff₀ hpos).mp (hR hmem)
    constructor
    · nlinarith only [hlo]
    · nlinarith only [hhi]
  have hlo : μA L ≤ μB L := by
    obtain ⟨p, hp, hpval⟩ := (hμA L).1
    obtain ⟨q, hq, hqval⟩ := (hμB L).1
    rw [← hpval, ← hqval]
    exact (hcross p hp q hq).1
  have hhi : μB R ≤ μA R := by
    obtain ⟨p, hp, hpval⟩ := (hμA R).1
    obtain ⟨q, hq, hqval⟩ := (hμB R).1
    rw [← hpval, ← hqval]
    exact (hcross p hp q hq).2
  obtain ⟨s, hs⟩ := intermediate_value_univ₂ hcontA hcontB hlo hhi
  refine ⟨s, μA s, ?_⟩
  intro S hS
  rcases hS with rfl | rfl
  · exact (hμA s).2
  · rw [hs]
    exact (hμB s).2

end BLBC
