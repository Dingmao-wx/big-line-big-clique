import BLBC.Bulk
import BLBC.Diagonal

open Filter Finset

namespace BLBC

theorem choose_sign {U : Ultrafilter ℕ} {A : Clouds} (ha : Large U A) (f : Heights) :
    ∃ (B : Clouds) (σ : ℝ), Large U B ∧ Subcloud U B A ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ B n, 0 ≤ σ * f n p := by
  obtain ⟨c, hc⟩ := ha
  let X : Clouds := fun n => (A n).filter fun p => 0 ≤ f n p
  let Y : Clouds := fun n => (A n).filter fun p => ¬ 0 ≤ f n p
  have h : ∀ᶠ n in (U : Filter ℕ), n ≤ (2*c)*(X n).card ∨ n ≤ (2*c)*(Y n).card := by
    filter_upwards [hc] with n hn
    have he : (X n).card + (Y n).card = (A n).card := filter_card_add_filter_neg_card_eq_card _
    rw [← he, Nat.mul_add] at hn
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  rcases Ultrafilter.eventually_or.mp h with hx|hy
  · refine ⟨X, 1, ⟨2*c,hx⟩, Eventually.of_forall fun n => filter_subset _ _,
      Or.inl rfl, Eventually.of_forall ?_⟩
    intro n p hp
    simpa only [one_mul] using (mem_filter.mp hp).2
  · refine ⟨Y, -1, ⟨2*c,hy⟩, Eventually.of_forall fun n => filter_subset _ _,
      Or.inr rfl, Eventually.of_forall ?_⟩
    intro n p hp
    have hlt : f n p < 0 := lt_of_not_ge (mem_filter.mp hp).2
    linarith

theorem pull_cluster {U : Ultrafilter ℕ} {D : Clouds} {f W : Heights} {σ b : ℝ}
    (hs : σ = 1 ∨ σ = -1)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ),
      ∀ p ∈ D n, |W n p - (σ * f n p + b)| ≤ ε)
    (hw : HasCluster U D W) : HasCluster U D f := by
  obtain ⟨C,hc,hsub,x,hx⟩ := hw
  refine ⟨C,hc,hsub,σ * (x-b), ?_⟩
  intro ε he
  filter_upwards [hsub,hx (ε/2) (by linarith), happrox (ε/2) (by linarith)] with n hsn a d
  intro p hp
  have h₁ := abs_le.mp (a p hp)
  have h₂ := abs_le.mp (d p (hsn hp))
  rcases hs with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith

theorem tilt_mass {U : Ultrafilter ℕ} {P A D : Clouds} {X f : Heights}
    {s : ℕ → ℕ} (hs : Tendsto s (U : Filter ℕ) atTop)
    (ha : Large U A) (has : Subcloud U A P) (hds : Subcloud U D P)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n))
    (ho : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, 1/2 ≤ X n p)
    (hi : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n,
      0 < X n p ∧ X n p ≤ 1 / ((s n : ℝ)+2)^2)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n))
    (hbd : ∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, |f n p| ≤ M) :
    ∃ (Q B : Clouds) (W : Heights), (∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n)) ∧
      (∀ᶠ n in (U : Filter ℕ), AffCoord (W n)) ∧ Large U B ∧ Subcloud U B Q ∧
      Subcloud U D Q ∧ (∀ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ B n, M ≤ W n p) ∧
      (∀ᶠ n in (U : Filter ℕ), ∀ p ∈ Q n, 0 < W n p) ∧
      (∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, W n p ≤ M) ∧
      (HasCluster U D W → HasCluster U D f) := by
  obtain ⟨M, hm⟩ := hbd
  obtain ⟨B, σ, hb, hba, hsign, hσ⟩ := choose_sign ha f
  let r : ℕ → ℝ := fun n => (s n : ℝ)+2
  have hr (n : ℕ) : 2 ≤ r n := by unfold r; simp
  have hr' (n : ℕ) : 0 < r n := by linarith [hr n]
  have hlarge (t : ℝ) : ∀ᶠ n in (U : Filter ℕ), t ≤ r n := by
    obtain ⟨j,hj⟩ := exists_nat_gt t
    filter_upwards [hs.eventually (eventually_ge_atTop j)] with n hn
    have : (j : ℝ) ≤ s n := by exact_mod_cast hn
    dsimp [r]
    linarith
  let W : Heights := fun n p => σ * f n p + (M+1) + r n * X n p
  let Q : Clouds := fun n => (P n).filter fun p => 0 < W n p
  have hw : ∀ᶠ n in (U : Filter ℕ), AffCoord (W n) := by
    filter_upwards [hf,hx] with n a b
    intro p q u v huv
    dsimp only [W]
    rw [a p q u v huv, b p q u v huv]
    have he := congrArg (fun x : ℝ => x*(M+1)) huv
    dsimp at he
    linarith
  have hdiv (t : ℝ) : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ B n, t ≤ W n p := by
    filter_upwards [hσ,ho,hba,hlarge (2*(t-(M+1)))] with n hsg hout hsub hbig
    intro p hp
    dsimp only [W]
    have hl : r n * (1/2 : ℝ) ≤ r n * X n p :=
      mul_le_mul_of_nonneg_left (hout p (hsub hp)) (hr' n).le
    rw [← mul_div_assoc, mul_one] at hl
    have h' : t - (M+1) ≤ r n / 2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by rw [mul_comm]; exact hbig)
    exact (sub_le_iff_le_add'.mp (h'.trans hl)).trans (by linarith [hsg p hp])
  have herr (n : ℕ) (p : Point) (h : 0 < X n p ∧ X n p ≤ 1 / (r n)^2) :
      0 ≤ r n * X n p ∧ r n * X n p ≤ 1 / r n := by
    refine ⟨mul_nonneg (hr' n).le h.1.le, (le_div_iff₀ (hr' n)).mpr ?_⟩
    nlinarith only [(le_div_iff₀ (sq_pos_of_pos (hr' n))).mp h.2]
  refine ⟨Q,B,W,?_,hw,hb,?_,?_,hdiv,Eventually.of_forall (fun _ _ hp => (mem_filter.mp hp).2),
    ⟨2*M+2,?_⟩,pull_cluster (b := M+1) hsign ?_⟩
  · filter_upwards [hw] with n hn
    refine ⟨filter_subset _ _, ?_⟩
    intro p q z hp hq hz hseg
    exact mem_filter.mpr ⟨hz,(lt_min (mem_filter.mp hp).2 (mem_filter.mp hq).2).trans_le
      (coord_between hn hseg).1⟩
  · filter_upwards [hdiv 1,hba,has] with n ht h₁ h₂
    intro p hp
    exact mem_filter.mpr ⟨h₂ (h₁ hp),zero_lt_one.trans_le (ht p hp)⟩
  · filter_upwards [hds,hm,hi] with n hsub hfn hin
    intro p hp
    refine mem_filter.mpr ⟨hsub hp, ?_⟩
    dsimp only [W]
    have he := (herr n p (hin p hp)).1
    have h₁ := abs_le.mp (hfn p hp)
    rcases hsign with rfl|rfl <;> linarith
  · filter_upwards [hm,hi] with n hfn hin
    intro p hp
    dsimp only [W]
    have he := (herr n p (hin p hp)).2.trans
      ((div_le_iff₀ (hr' n)).mpr (by linarith [hr n]) : 1 / r n ≤ 1)
    have h₁ := abs_le.mp (hfn p hp)
    rcases hsign with rfl|rfl <;> linarith
  · intro ε he
    filter_upwards [hi,hlarge (1/ε)] with n hin ht
    intro p hp
    dsimp only [W]
    rw [add_sub_cancel_left, abs_of_nonneg (herr n p (hin p hp)).1]
    exact (herr n p (hin p hp)).2.trans ((div_le_iff₀ (hr' n)).mpr
      (by linarith [(div_le_iff₀ he).mp ht]))

end BLBC
