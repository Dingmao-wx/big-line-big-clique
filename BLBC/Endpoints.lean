import BLBC.Fifths
import BLBC.Squash
import BLBC.SlabSize
import BLBC.ListExists

namespace BLBC

theorem fifths_of_end_bound {k l : ℕ} (h : EndBound k l) : FifthBound k l := by
  obtain ⟨N, δ, hd, he⟩ := h
  refine ⟨N, 1 + 1/δ^2, le_add_of_nonneg_right (by positivity), ?_⟩
  intro P hb hn f hf hp a b ha hlo hhi
  apply le_of_not_gt
  intro hbig
  obtain ⟨Q, g, hq, hg, hc, hpos, hcount⟩ := squash_bad hb hf hp (div_pos ha hd)
  apply he Q hq (by omega) g hg
  refine ⟨hpos, ?_, ?_⟩
  · rw [hc, hcount (fun x => x ≤ δ)]
    refine hlo.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro p h
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hm, (div_le_iff₀ (add_pos (div_pos ha hd) (hp p hm))).mpr ?_⟩
    rw [mul_add, mul_div_cancel₀ _ hd.ne']
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg hd.le (hp p hm).le))
  · rw [hc, hcount (fun x => 1-δ ≤ x)]
    refine hhi.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro p h
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hm, (le_div_iff₀ (add_pos (div_pos ha hd) (hp p hm))).mpr ?_⟩
    have hsmall : a / δ^2 ≤ f p := by
      rw [add_mul, add_mul, one_mul, div_mul_eq_mul_div, one_mul] at hbig
      linarith
    have hsmall' : a/δ ≤ δ*f p := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [(div_le_iff₀ (sq_pos_of_pos hd)).mp hsmall]
    rw [sub_mul, one_mul, mul_add, mul_div_cancel₀ _ hd.ne']
    linarith

theorem uniform_of_fifths {k l : ℕ} (h : FifthBound k l) : Uniform k l := by
  obtain ⟨N, K, hk, hbound⟩ := h
  refine ⟨N+l+1, K, by omega, hk, ?_⟩
  intro P hb D hc f hf
  obtain ⟨u, hr⟩ := listed_exists D f
  refine ⟨u, hr, ?_⟩
  intro i m hm hi hend
  apply rank_comparison_of_slab hk (hc.bad hb) hf hr hbound (by omega : (N : ℤ) ≤ m) hi hend
  intro a ha hlast hne
  exact listed_slab (hc.bad hb) hf hr ha (by omega) (by omega) hlast hne

theorem conjecture_of_end_bound (bound : ∀ k l : ℕ, 4 ≤ k → 4 ≤ l →
    Threshold (k-1) l → ¬ Threshold k l → EndBound k l) : Conjecture := by
  apply conjecture_of_uniform
  intro k l hk hl ih hbad
  exact uniform_of_fifths (fifths_of_end_bound (bound k l hk hl ih hbad))

end BLBC
