import BLBC.Before
import BLBC.Invert
import BLBC.Bisect
import BLBC.RankWindow
import BLBC.EqualLevel

noncomputable section

open Filter Finset

namespace BLBC

private theorem rankWindow_lt {P : Cloud} {g : Point → ℝ} {i j a b : ℕ}
    (hsep : j ≤ a) {p q : Point}
    (hp : p ∈ rankWindow P g i j) (hq : q ∈ rankWindow P g a b) : g p < g q := by
  have hlt := ((mem_rankWindow.mp hp).2.2.trans hsep).trans_lt (mem_rankWindow.mp hq).2.1
  apply lt_of_not_ge
  intro h
  have hle : posRank P g q ≤ posRank P g p := card_le_card fun _ hr =>
    mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.trans h⟩
  exact (not_le_of_gt hlt) hle

private theorem affine_equal_pair {f : Point → ℝ} (hf : AffCoord f) :
    ∃ p q : Point, p ≠ q ∧ f p = f q := by
  by_cases h : f (1, 0) = f 0
  · refine ⟨(1, 0), 0, ?_, h⟩
    intro he
    have hfst := congrArg Prod.fst he
    norm_num at hfst
  · let a := (f (0, 1) - f 0) / (f (1, 0) - f 0)
    refine ⟨a • ((1, 0) : Point), (0, 1), ?_, ?_⟩
    · intro he
      have hsnd := congrArg Prod.snd he
      change a * 0 = 1 at hsnd
      norm_num at hsnd
    · have hscale := hf (1, 0) 0 a (1 - a) (by ring)
      rw [smul_zero, add_zero] at hscale
      rw [hscale]
      have hmul : a * (f (1, 0) - f 0) = f (0, 1) - f 0 :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr h)
      nlinarith only [hmul]

private theorem strict_bisect_counts {P A : Cloud} {Y : Point → ℝ} {k l : ℕ}
    (hbad : Bad P k l) (hA : A ⊆ P) (ha : 4 * l ≤ A.card)
    (hY : AffCoord Y) (hne : ∃ p q, Y p ≠ Y q)
    (hn : A.card ≤ (A.filter (fun p => Y p ≤ 0)).card * 2)
    (hp : A.card ≤ (A.filter (fun p => 0 ≤ Y p)).card * 2) :
    A.card ≤ 4 * (A.filter (fun p => Y p < 0)).card ∧
      A.card ≤ 4 * (A.filter (fun p => 0 < Y p)).card := by
  let Z := A.filter (fun p => Y p = 0)
  let L := A.filter (fun p => Y p < 0)
  let R := A.filter (fun p => 0 < Y p)
  have hZ : Z.card ≤ l :=
    (card_le_card (filter_subset_filter _ hA)).trans (level_bound hbad hY hne 0).le
  have hsubL : A.filter (fun p => Y p ≤ 0) ⊆ L ∪ Z := by
    intro p hp'
    obtain ⟨hpA, hle⟩ := mem_filter.mp hp'
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact mem_union_left _ (mem_filter.mpr ⟨hpA, hlt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpA, heq⟩)
  have hsubR : A.filter (fun p => 0 ≤ Y p) ⊆ R ∪ Z := by
    intro p hp'
    obtain ⟨hpA, hle⟩ := mem_filter.mp hp'
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact mem_union_left _ (mem_filter.mpr ⟨hpA, hlt⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpA, heq.symm⟩)
  have hL := (card_le_card hsubL).trans (card_union_le L Z)
  have hR := (card_le_card hsubR).trans (card_union_le R Z)
  change A.card ≤ 4 * L.card ∧ A.card ≤ 4 * R.card
  omega

/-- The first and last fifths admit a common affine bisector with large
strict halves. A disjoint middle fifth stays large and ordered between them. -/
theorem fifths_bisect {U : Ultrafilter ℕ} {P : Clouds} {X : Heights} {k l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (h : SpreadCloud U k l P X) :
    ∃ (L M R : Clouds) (Y : Heights),
      (∀ᶠ n in (U : Filter ℕ), ClosedIn (L n) (P n) ∧ ClosedIn (M n) (P n) ∧ ClosedIn (R n) (P n)) ∧
      Large U M ∧ Earlier U L M X ∧ Earlier U M R X ∧ BalancedOn U L Y ∧ BalancedOn U R Y ∧
      ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n) ∧ Function.Injective (fun p => (X n p, Y n p)) := by
  classical
  let q (n : ℕ) := (P n).card / 5
  let L : Clouds := fun n => rankWindow (P n) (X n) 0 (q n)
  let M : Clouds := fun n => rankWindow (P n) (X n) (2 * q n) (3 * q n)
  let R : Clouds := fun n => rankWindow (P n) (X n) ((P n).card - q n) (P n).card
  have hq₅ (n : ℕ) : 5 * q n ≤ (P n).card := by
    simpa only [q, Nat.mul_comm 5] using Nat.div_mul_le_self (P n).card 5
  have hblocks : ∀ᶠ n in (U : Filter ℕ), ClosedIn (L n) (P n) ∧
      ClosedIn (M n) (P n) ∧ ClosedIn (R n) (P n) := h.aff.mono fun n hn =>
    ⟨rankWindow_closed hn _ _, rankWindow_closed hn _ _, rankWindow_closed hn _ _⟩
  have hLM : Earlier U L M X := Eventually.of_forall fun n _ hp _ hp' =>
    rankWindow_lt (by omega : q n ≤ 2 * q n) hp hp'
  have hMR : Earlier U M R X := Eventually.of_forall fun n _ hp _ hp' =>
    rankWindow_lt (by have := hq₅ n; omega : 3 * q n ≤ (P n).card - q n) hp hp'
  have hLR : Earlier U L R X := Eventually.of_forall fun n _ hp _ hp' =>
    rankWindow_lt (by have := hq₅ n; omega : q n ≤ (P n).card - q n) hp hp'
  have hcounts : ∀ᶠ n in (U : Filter ℕ),
      (L n).card = q n ∧ (M n).card = q n ∧ (R n).card = q n := by
    filter_upwards [h.inj] with n hn
    have hq' := hq₅ n
    refine ⟨?_, ?_, ?_⟩
    · change (rankWindow (P n) (X n) 0 (q n)).card = q n
      rw [rankWindow_card hn (Nat.zero_le _) (by omega), Nat.sub_zero]
    · change (rankWindow (P n) (X n) (2 * q n) (3 * q n)).card = q n
      rw [rankWindow_card hn (by omega) (by omega)]
      omega
    · change (rankWindow (P n) (X n) ((P n).card - q n) (P n).card).card = q n
      rw [rankWindow_card hn (Nat.sub_le _ _) le_rfl]
      omega
  obtain ⟨c, hc⟩ := h.large
  let m := c + 1
  have hm : 0 < m := Nat.succ_pos c
  have hq : ∀ᶠ n in (U : Filter ℕ), 1 ≤ q n ∧ 4 * l ≤ q n ∧ n ≤ (10 * m) * q n := by
    filter_upwards [hc, (eventually_ge_atTop (m * (5 * max 1 (4 * l)))).filter_mono hU]
      with n hn hidx
    have hnm : n ≤ m * (P n).card := hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hb := Nat.le_of_mul_le_mul_left (hidx.trans hnm) hm
    have hqt : max 1 (4 * l) ≤ q n := by dsimp only [q]; omega
    have hq₀ := (le_max_left 1 (4 * l)).trans hqt
    have hscale : (P n).card ≤ 10 * q n := by dsimp only [q] at hq₀ ⊢; omega
    refine ⟨hq₀, (le_max_right _ _).trans hqt, ?_⟩
    calc
      n ≤ m * (P n).card := hnm
      _ ≤ m * (10 * q n) := Nat.mul_le_mul_left m hscale
      _ = (10 * m) * q n := by ring
  have hMlarge : Large U M := by
    refine ⟨10 * m, ?_⟩
    filter_upwards [hq, hcounts] with n hn hc
    rw [hc.2.1]
    exact hn.2.2
  let good (n : ℕ) (Y : Point → ℝ) : Prop :=
    (AffCoord Y ∧ Function.Injective (fun p => (X n p, Y p))) ∧
      (q n ≤ 4 * ((L n).filter (fun p => Y p < 0)).card ∧ q n ≤ 4 * ((L n).filter (fun p => 0 < Y p)).card) ∧
      (q n ≤ 4 * ((R n).filter (fun p => Y p < 0)).card ∧ q n ≤ 4 * ((R n).filter (fun p => 0 < Y p)).card)
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ Y, good n Y := by
    filter_upwards [h.aff, h.inj, h.bad, hLR, hcounts, hq] with n hxn hxi hbad hLRn hcn hqn
    have hPsize : 2 ≤ (P n).card := by have := hq₅ n; omega
    obtain ⟨g, hg, hpair⟩ := complement_coordinate hxn hxi hPsize
    have hLne : (L n).Nonempty := card_pos.mp (hcn.1.symm ▸ hqn.1)
    have hRne : (R n).Nonempty := card_pos.mp (hcn.2.2.symm ▸ hqn.1)
    obtain ⟨s, t, hbis⟩ := bisect hLne hRne (X n) g hLRn
    let Y (p : Point) := g p - s * X n p - t
    have hYa : AffCoord Y := by
      intro p q a b hab
      dsimp only [Y]
      rw [hg _ _ _ _ hab, hxn _ _ _ _ hab, show a = 1 - b by linarith only [hab]]
      ring
    have hYinj : Function.Injective (fun p => (X n p, Y p)) := by
      intro p q he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      apply hpair (Prod.ext he₁ ?_)
      dsimp only [Y] at he₂
      rw [he₁] at he₂
      linarith only [he₂]
    obtain ⟨p, p', hneq, heq⟩ := affine_equal_pair hxn
    have hYne : ∃ p p', Y p ≠ Y p' := ⟨p, p', fun hy => hneq (hYinj (Prod.ext heq hy))⟩
    have hstrict (A : Cloud) (hA : A = L n ∨ A = R n) (hAP : A ⊆ P n) (hcA : A.card = q n) :
        q n ≤ 4 * (A.filter (fun p => Y p < 0)).card ∧
          q n ≤ 4 * (A.filter (fun p => 0 < Y p)).card := by
      obtain ⟨hlo, hhi⟩ := hbis A hA
      rw [← hcA]
      exact strict_bisect_counts hbad hAP (hcA.symm ▸ hqn.2.1) hYa hYne
        (by simpa only [Y, sub_nonpos] using hlo) (by simpa only [Y, sub_nonneg] using hhi)
    exact ⟨Y, ⟨hYa, hYinj⟩, hstrict (L n) (Or.inl rfl) (rankWindow_subset _ _ _ _) hcn.1,
      hstrict (R n) (Or.inr rfl) (rankWindow_subset _ _ _ _) hcn.2.2⟩
  let Y : Heights := fun n => Classical.epsilon (good n)
  have hY : ∀ᶠ n in (U : Filter ℕ), good n (Y n) := hex.mono fun _ hn => Classical.epsilon_spec hn
  have hLarge (B : Clouds) (hB : ∀ᶠ n in (U : Filter ℕ), q n ≤ 4 * (B n).card) : Large U B := by
    refine ⟨40 * m, ?_⟩
    filter_upwards [hq, hB] with n hn hBn
    calc
      _ ≤ (10 * m) * q n := hn.2.2
      _ ≤ (10 * m) * (4 * (B n).card) := Nat.mul_le_mul_left _ hBn
      _ = _ := by ring
  exact ⟨L, M, R, Y, hblocks, hMlarge, hLM, hMR,
    ⟨hLarge _ (hY.mono fun _ hn => hn.2.1.1), hLarge _ (hY.mono fun _ hn => hn.2.1.2)⟩,
    ⟨hLarge _ (hY.mono fun _ hn => hn.2.2.1), hLarge _ (hY.mono fun _ hn => hn.2.2.2)⟩,
    hY.mono fun _ hn => hn.1⟩

end BLBC
