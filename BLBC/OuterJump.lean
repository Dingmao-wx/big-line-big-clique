import BLBC.Stretch
import BLBC.GapRatio

noncomputable section

open Finset

namespace BLBC

/-- The largest jump on the outer rank grid controls both the central
ratio and every point in the following rank window. -/
theorem outer_jump {P : Cloud} {X : Point → ℝ} {w J r : ℕ} {x y : Point} {T : ℝ}
    (hj : 1 ≤ J) (hr : 1 ≤ r) (hrw : J * r ≤ w) (hwr : w ≤ 2 * J * r)
    (hm : 8 * w ≤ P.card) (hi : Set.InjOn X (P : Set Point))
    (hx : x ∈ P) (hy : y ∈ P) (hx' : posRank P X x = 2 * w) (hy' : posRank P X y = 3 * w)
    (hp : ∀ p ∈ P, 0 < X p) (ht : 1 ≤ T) (hs : ScaleSparse P X T (r - 1)) :
    ∃ (a b : ℕ) (G : ℝ), 2 * w ≤ a ∧ a + r ≤ b ∧ b ≤ a + 2 * r ∧ b + r ≤ P.card ∧
      T < G ∧ X y ≤ G ^ J * X x ∧
      (∀ z ∈ P, posRank P X z ≤ a → ∀ q ∈ rankWindow P X b (b + r), G * X z ≤ X q) := by
  classical
  have hrw' : r ≤ w := (show r ≤ J * r by
    simpa only [one_mul] using Nat.mul_le_mul_right r hj).trans hrw
  let index (i : ℕ) := 2 * w + (2 * r) * i
  have hidx (i : ℕ) : index (i + 1) = index i + 2 * r := by dsimp only [index]; ring
  have hidxMono : Monotone index := fun _ _ h =>
    Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have hidxJ : index J = 2 * w + 2 * (J * r) := by dsimp only [index]; ring
  have hlast : index J + r ≤ P.card := by rw [hidxJ]; omega
  have hpick (i : ℕ) (hiJ : i ≤ J) : ∃ p ∈ P, posRank P X p = index i := by
    have hbound := hidxMono hiJ
    have hfirst : 2 * w ≤ index i := Nat.le_add_right _ _
    exact pos_at hi (index i) (by omega) (by omega)
  choose! g hg hRank using hpick
  have h₀ : g 0 = x := pos_inj hi (hg 0 (Nat.zero_le _)) hx (by
    rw [hRank 0 (Nat.zero_le _), hx']
    simp [index])
  have ev_mono {z q : Point} (hz : z ∈ P) (hq : q ∈ P)
      (hrank : posRank P X z ≤ posRank P X q) : X z ≤ X q :=
    le_of_not_gt fun h => (not_lt_of_ge hrank) (pos_strict hq hz h)
  have hyJ : X y ≤ X (g J) := ev_mono hy (hg J le_rfl) (by
    rw [hy', hRank J le_rfl, hidxJ]
    have h := show w ≤ 2 * (J * r) by simpa only [Nat.mul_assoc] using hwr
    omega)
  let ratio (i : ℕ) := X (g (i + 1)) / X (g i)
  have hratio (i : ℕ) (hiJ : i < J) : T < ratio i := by
    have hp₁ := hg i hiJ.le
    have hp₂ := hg (i + 1) (Nat.succ_le_of_lt hiJ)
    have hgap : posRank P X (g i) + (r - 1) < posRank P X (g (i + 1)) := by
      rw [hRank i hiJ.le, hRank (i + 1) (Nat.succ_le_of_lt hiJ), hidx]
      omega
    exact (lt_div_iff₀ (hp _ hp₁)).mpr (rank_ratio hs hp₁ hp₂ (hp _ hp₁) hgap)
  obtain ⟨j, hjrange, hmax⟩ := (range J).exists_max_image ratio
    ⟨0, mem_range.mpr (show 0 < J from hj)⟩
  have hjJ : j < J := mem_range.mp hjrange
  let G := ratio j
  have hGT : T < G := hratio j hjJ
  have hG : 0 < G := (zero_lt_one.trans_le ht).trans hGT
  have hgrid (i : ℕ) (hiJ : i ≤ J) : X (g i) ≤ G ^ i * X x := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      have hless : i < J := by omega
      have hrG : ratio i ≤ G := hmax i (mem_range.mpr hless)
      have hnext : X (g (i + 1)) ≤ G * X (g i) :=
        (div_le_iff₀ (hp _ (hg i hless.le))).mp hrG
      calc
        _ ≤ G * X (g i) := hnext
        _ ≤ G * (G ^ i * X x) := mul_le_mul_of_nonneg_left (ih hless.le) hG.le
        _ = _ := by rw [pow_succ]; ring
  have hbj : index (j + 1) + r ≤ P.card :=
    (Nat.add_le_add_right (hidxMono (Nat.succ_le_of_lt hjJ)) r).trans hlast
  refine ⟨index j, index (j + 1), G, Nat.le_add_right _ _, by rw [hidx]; omega,
    by rw [hidx], hbj, hGT, hyJ.trans (hgrid J le_rfl), ?_⟩
  intro z hz hzRank q hq
  obtain ⟨hqP, hqRank, _⟩ := mem_rankWindow.mp hq
  have hzLe : X z ≤ X (g j) := ev_mono hz (hg j hjJ.le) (by rw [hRank j hjJ.le]; exact hzRank)
  have hqLe : X (g (j + 1)) ≤ X q := ev_mono (hg (j + 1) (Nat.succ_le_of_lt hjJ)) hqP
    (by rw [hRank _ (Nat.succ_le_of_lt hjJ)]; exact hqRank.le)
  calc
    _ ≤ G * X (g j) := mul_le_mul_of_nonneg_left hzLe hG.le
    _ = X (g (j + 1)) := div_mul_cancel₀ _ (hp _ (hg j hjJ.le)).ne'
    _ ≤ _ := hqLe

end BLBC
