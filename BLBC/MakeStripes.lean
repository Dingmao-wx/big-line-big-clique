import BLBC.Stripes
import BLBC.Propagate

noncomputable section

open Filter Finset Topology

namespace BLBC

private theorem upper_window_interval {P Q : Cloud} {X : Point → ℝ} {i j : ℕ}
    (hQP : Q ⊆ P) (hX : Set.InjOn X (P : Set Point))
    (hup : ∀ q ∈ Q, ∀ p ∈ P, X q < X p → p ∈ Q)
    (hne : (rankWindow Q X i j).Nonempty) :
    ∃ a b : ℝ, rankWindow Q X i j = P.filter (fun p => a ≤ X p ∧ X p ≤ b) ∧
      ∃ p ∈ rankWindow Q X i j, X p = a := by
  obtain ⟨p, hp, hmin⟩ := exists_min_image _ X hne
  obtain ⟨q, hq, hmax⟩ := exists_max_image _ X hne
  have hmono {r s : Point} (h : X r ≤ X s) : posRank Q X r ≤ posRank Q X s :=
    card_le_card fun _ hh => mem_filter.mpr ⟨(mem_filter.mp hh).1, (mem_filter.mp hh).2.trans h⟩
  refine ⟨X p, X q, ?_, p, hp, rfl⟩
  ext r
  constructor
  · intro hr
    exact mem_filter.mpr ⟨hQP (mem_rankWindow.mp hr).1, hmin r hr, hmax r hr⟩
  · intro hr
    obtain ⟨hrP, hrl, hru⟩ := mem_filter.mp hr
    obtain ⟨hpQ, hpi, _⟩ := mem_rankWindow.mp hp
    have hrQ : r ∈ Q := by
      rcases lt_or_eq_of_le hrl with hlt | he
      · exact hup p hpQ r hrP hlt
      · exact hX (hQP hpQ) hrP he ▸ hpQ
    exact mem_rankWindow.mpr ⟨hrQ, hpi.trans_le (hmono hrl),
      (hmono hru).trans (mem_rankWindow.mp hq).2.2⟩

private theorem every_window_low {U : Ultrafilter ℕ} {P Q A : Clouds} {X Y : Heights} {k l N : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (h : SpreadCloud U (k + 1) l P X)
    (hy : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n))
    (hbd : ∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, |Y n p| ≤ M)
    (hQ : ∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n) ∧
      ∀ q ∈ Q n, ∀ p ∈ P n, X n q < X n p → p ∈ Q n)
    (hQL : Large U Q) (hAP : Subcloud U A P) (hAL : Large U A) (hBefore : Earlier U A Q X)
    {a b : ℝ} (hab : a < b) (hYlow : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, Y n p ≤ a)
    (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n in (U : Filter ℕ), ∀ i j : ℕ, i + (Q n).card / m ≤ j → j ≤ (Q n).card →
      j - i ≤ (4 * N * l) * ((rankWindow (Q n) (X n) i j).filter (fun p => Y n p ≤ b)).card := by
  classical
  by_contra hbad
  let badWindow (n : ℕ) (ij : ℕ × ℕ) : Prop :=
    ij.1 + (Q n).card / m ≤ ij.2 ∧ ij.2 ≤ (Q n).card ∧
      (4 * N * l) * ((rankWindow (Q n) (X n) ij.1 ij.2).filter (fun p => Y n p ≤ b)).card < ij.2 - ij.1
  have hbadEx : ∀ᶠ n in (U : Filter ℕ), ∃ ij, badWindow n ij := by
    filter_upwards [Ultrafilter.eventually_not.mpr hbad] with n hn
    push_neg at hn
    obtain ⟨i, j, h₁, h₂, h₃⟩ := hn
    exact ⟨(i, j), h₁, h₂, h₃⟩
  let cut (n : ℕ) : ℕ × ℕ := Classical.epsilon (badWindow n)
  have hcut : ∀ᶠ n in (U : Filter ℕ), badWindow n (cut n) :=
    hbadEx.mono fun _ hn => Classical.epsilon_spec hn
  let W : Clouds := fun n => rankWindow (Q n) (X n) (cut n).1 (cut n).2
  let E : Clouds := fun n => (W n).filter (fun p => Y n p ≤ b)
  have hWP : Subcloud U W P := hQ.mono fun n hn =>
    (rankWindow_subset (Q n) (X n) (cut n).1 (cut n).2).trans hn.1.sub
  have hbW := h.bound.mono hWP
  have hbE : BoundedSize U E := hbW.mono (Eventually.of_forall fun _ => filter_subset _ _)
  have hCard : ∀ᶠ n in (U : Filter ℕ), (W n).card = (cut n).2 - (cut n).1 := by
    filter_upwards [hcut, hQ, h.inj] with n hcn hqn hxn
    have hc := hcn.1
    exact rankWindow_card (hxn.mono hqn.1.sub) (by omega) hcn.2.1
  have hWlarge : Large U W := by
    have hQmin := hQL.card_ge hU m
    obtain ⟨c, hc⟩ := hQL
    refine ⟨c * (2 * m), ?_⟩
    filter_upwards [hcut, hCard, hc, hQmin] with n hcn hwn hcn' hmQ
    have hroom : 1 ≤ (Q n).card / m :=
      (Nat.le_div_iff_mul_le (show 0 < m by omega)).mpr (by simpa only [one_mul] using hmQ)
    have hlast := Nat.lt_mul_div_succ (Q n).card (show 0 < m by omega)
    have hlen : (Q n).card / m ≤ (W n).card := by
      have hh := hcn.1
      omega
    have hbound : (Q n).card ≤ (2 * m) * (W n).card := calc
      _ ≤ m * ((Q n).card / m + 1) := hlast.le
      _ ≤ m * (2 * (W n).card) := Nat.mul_le_mul_left m (by omega)
      _ = _ := by ring
    exact hcn'.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c hbound)
  have hWpos : 0 < mass U W := (mass_pos_iff hU hbW).mpr hWlarge
  let slabTest (n : ℕ) (uv : ℝ × ℝ) : Prop :=
    W n = (P n).filter (fun p => uv.1 ≤ X n p ∧ X n p ≤ uv.2) ∧
      ∃ p ∈ W n, X n p = uv.1
  have hSlabEx : ∀ᶠ n in (U : Filter ℕ), ∃ uv, slabTest n uv := by
    filter_upwards [hQ, h.inj, hWlarge.card_ge hU 1] with n hn hxn hcard
    have hne : (W n).Nonempty := card_pos.mp hcard
    obtain ⟨u, v, hwin, hmin⟩ := upper_window_interval hn.1.sub hxn hn.2 hne
    exact ⟨(u, v), hwin, hmin⟩
  let ends (n : ℕ) : ℝ × ℝ := Classical.epsilon (slabTest n)
  have hEnds : ∀ᶠ n in (U : Filter ℕ), slabTest n (ends n) :=
    hSlabEx.mono fun _ hn => Classical.epsilon_spec hn
  have hLeft : Large U (fun n => (P n).filter (fun p => X n p < (ends n).1 ∧ Y n p ≤ a)) := by
    apply hAL.mono
    filter_upwards [hAP, hBefore, hEnds, hYlow] with n han hbn hen hYn
    intro p hp
    obtain ⟨q, hq, hqe⟩ := hen.2
    exact mem_filter.mpr ⟨han hp, hqe ▸ hbn p hp q (rankWindow_subset _ _ _ _ hq), hYn p hp⟩
  have hProp : mass U W ≤ (2 * (N : ℝ) * (l : ℝ)) * mass U E :=
    propagate hU hl hN ih h hy hbd hab (hEnds.mono (fun _ hn => hn.1)) hLeft
  have hOpp : (4 * (N : ℝ) * (l : ℝ)) * mass U E ≤ mass U W := by
    apply le_of_tendsto_of_tendsto ((mass_tendsto hbE).const_mul _) (mass_tendsto hbW)
    filter_upwards [hcut, hCard] with n hn hcn
    have hnat : (4 * N * l) * (E n).card ≤ (W n).card := hcn.symm ▸ hn.2.2.le
    change (4 * (N : ℝ) * (l : ℝ)) * (((E n).card : ℝ) / n) ≤ ((W n).card : ℝ) / n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (Nat.cast_nonneg _)
  nlinarith only [hWpos, hProp, hOpp]

private theorem large_sdiff_of_mass_lt {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {A B : Clouds} (hA : BoundedSize U A) (hB : BoundedSize U B) (hlt : mass U B < mass U A) :
    Large U (fun n => A n \ B n) := by
  classical
  let I : Clouds := fun n => A n ∩ B n
  have hI := mass_mono (sub_inter_right U A B) hB
  have he : (fun n => A n \ B n) = (fun n => A n \ I n) := by
    funext n
    ext p
    simp only [I, mem_sdiff, mem_inter]
    tauto
  rw [he]
  apply (mass_pos_iff hU (hA.mono (Eventually.of_forall fun _ => sdiff_subset))).mp
  rw [mass_sdiff hA (sub_inter_left U A B)]
  linarith only [hlt, hI]

/-- Failure of flatness yields a right-end spread cloud whose every macroscopic
rank window contains fixed positive proportions on both sides of the height gap. -/
theorem make_stripes {k l : ℕ} (hl : 1 ≤ l) (ih : Threshold k l) (hf : ¬ Flat (k + 1) l) :
    ∃ (U : Ultrafilter ℕ) (P : Clouds) (X Y : Heights) (F : ℕ) (M : ℝ),
      (U : Filter ℕ) ≤ atTop ∧ Striped U (k + 1) l P X Y F M := by
  classical
  unfold Flat at hf
  push_neg at hf
  obtain ⟨U, P, X, Z, hU, hP, hz, hbounded, a, b, hab, hLow, hHigh⟩ := hf
  obtain ⟨n₀, hn₀⟩ := ih
  let N := n₀ + 1
  have hN : 1 ≤ N := Nat.succ_pos n₀
  have hih (S : Cloud) (hS : N ≤ S.card) : BigLine S l ∨ BigClique S k :=
    hn₀ S ((Nat.le_succ n₀).trans hS)
  let low : Clouds := fun n => (P n).filter (fun p => Z n p ≤ a)
  let high : Clouds := fun n => (P n).filter (fun p => b ≤ Z n p)
  have hloP : Subcloud U low P := Eventually.of_forall fun _ => filter_subset _ _
  have hhiP : Subcloud U high P := Eventually.of_forall fun _ => filter_subset _ _
  have hbLo := hP.bound.mono hloP
  have hbHi := hP.bound.mono hhiP
  have hmLo : 0 < mass U low := (mass_pos_iff hU hbLo).mpr hLow
  have hmHi : 0 < mass U high := (mass_pos_iff hU hbHi).mpr hHigh.1
  let ρ := min (mass U low) (mass U high) / 2
  have hρ : 0 < ρ := half_pos (lt_min hmLo hmHi)
  have hρLo : ρ < mass U low := (half_lt_self (lt_min hmLo hmHi)).trans_le (min_le_left _ _)
  have hρHi : ρ < mass U high := (half_lt_self (lt_min hmLo hmHi)).trans_le (min_le_right _ _)
  obtain ⟨Q, hQmass, hQ⟩ := high_slice hU hP.bound hP.aff hρ
    (hρLo.trans_le (mass_mono hloP hP.bound))
  have hQclosed := hQ.mono fun _ hn => hn.1
  have hQP : Subcloud U Q P := hQclosed.mono fun _ hn => hn.sub
  have hbQ := hP.bound.mono hQP
  have hQL : Large U Q := (mass_pos_iff hU hbQ).mp (hQmass ▸ hρ)
  let L : Clouds := fun n => low n \ Q n
  let R : Clouds := fun n => high n \ Q n
  have hLL : Large U L := large_sdiff_of_mass_lt hU hbLo hbQ (hQmass ▸ hρLo)
  have hRL : Large U R := large_sdiff_of_mass_lt hU hbHi hbQ (hQmass ▸ hρHi)
  have hLP : Subcloud U L P := (show Subcloud U L low from
    Eventually.of_forall fun _ => sdiff_subset).trans hloP
  have hRP : Subcloud U R P := (show Subcloud U R high from
    Eventually.of_forall fun _ => sdiff_subset).trans hhiP
  have earlier (A : Clouds) (hAP : Subcloud U A P)
      (hAQ : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, p ∉ Q n) : Earlier U A Q X := by
    filter_upwards [hAP, hAQ, hQ, hP.inj] with n hn hAn hQn hInj
    intro p hp q hq
    apply lt_of_not_ge
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hAn p hp (hQn.2 q hq p (hn hp) hlt)
    · exact hAn p hp (hInj (hQn.1.sub hq) (hn hp) heq ▸ hq)
  have hLearlier : Earlier U L Q X :=
    earlier L hLP (Eventually.of_forall fun _ _ hp => (mem_sdiff.mp hp).2)
  have hRearlier : Earlier U R Q X :=
    earlier R hRP (Eventually.of_forall fun _ _ hp => (mem_sdiff.mp hp).2)
  have hba : 0 < b - a := sub_pos.mpr hab
  let Y : Heights := fun n p => 3 * (Z n p - a) / (b - a) - 1
  have hY : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n) := by
    filter_upwards [hz] with n hn
    intro p q t u htu
    dsimp only [Y]
    rw [hn _ _ _ _ htu, show t = 1 - u by linarith only [htu]]
    simp only [div_eq_mul_inv]
    ring
  have hLlo : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ L n, Y n p ≤ -1 := by
    apply Eventually.of_forall
    intro n p hp
    have hpZ := (mem_filter.mp (mem_sdiff.mp hp).1).2
    dsimp only [Y]
    have hh : 3 * (Z n p - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith only [hpZ]) hba.le
    linarith only [hh]
  have hRhi : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ R n, -Y n p ≤ -2 := by
    apply Eventually.of_forall
    intro n p hp
    have hpZ := (mem_filter.mp (mem_sdiff.mp hp).1).2
    dsimp only [Y]
    have hh : 3 ≤ 3 * (Z n p - a) / (b - a) :=
      (le_div_iff₀ hba).mpr (by linarith only [hpZ])
    linarith only [hh]
  obtain ⟨B, hB⟩ := hbounded
  let M := 3 * (max B 0 + |a|) / (b - a) + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hMP : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, |Y n p| ≤ M := by
    filter_upwards [hB] with n hn
    intro p hp
    have hh : |Z n p - a| ≤ max B 0 + |a| :=
      (abs_sub _ _).trans (add_le_add_right ((hn p hp).trans (le_max_left _ _)) _)
    calc
      _ ≤ |3 * (Z n p - a) / (b - a)| + |(1 : ℝ)| := abs_sub _ _
      _ = 3 * |Z n p - a| / (b - a) + 1 := by
        rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_pos hba, abs_one]
      _ ≤ M := add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh (by norm_num)) hba.le) _
  have hYneg : ∀ᶠ n in (U : Filter ℕ), AffCoord (fun p => -Y n p) := hY.mono fun _ hn => neg_aff hn
  have hNegBd : ∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, |(-Y n p)| ≤ M :=
    ⟨M, hMP.mono fun _ hn p hp => by simpa only [abs_neg] using hn p hp⟩
  refine ⟨U, Q, X, Y, 4 * N * l, M, hU,
    ⟨hP.restrict hQL hQclosed, hY, (hMP.and hQP).mono (fun _ hn p hp => hn.1 p (hn.2 hp)),
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) hN) hl), hM, ?_⟩⟩
  intro j hj
  have hLower := every_window_low hU hl hN hih hP hY ⟨M, hMP⟩ hQ hQL hLP hLL hLearlier
    (show (-1 : ℝ) < 0 by norm_num) hLlo j hj
  have hUpper := every_window_low hU hl hN hih hP hYneg hNegBd hQ hQL hRP hRL hRearlier
    (show (-2 : ℝ) < -1 by norm_num) hRhi j hj
  filter_upwards [hLower, hUpper] with n hln hun
  intro i k hi hk
  refine ⟨hln i k hi hk, ?_⟩
  simpa only [neg_le_neg_iff] using hun i k hi hk

end BLBC
