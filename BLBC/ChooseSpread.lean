import BLBC.Dispersion
import BLBC.Diagonal
import BLBC.Untie

noncomputable section

open Filter Finset

namespace BLBC

private theorem refine_positive_coord (P : Cloud) {f : Point → ℝ} (hf : AffCoord f)
    (hp : ∀ p ∈ P, 0 < f p) :
    ∃ x : Point → ℝ, AffCoord x ∧ Set.InjOn x (P : Set Point) ∧
      ∀ p ∈ P, f p / 2 ≤ x p ∧ x p ≤ (3 / 2) * f p := by
  obtain ⟨g, hg, hginj, hgorder⟩ := refine_order P hf
  let ratio (p : Point) := |g p| / f p
  obtain ⟨B, hB⟩ := (P.finite_toSet.image ratio).bddAbove
  let C := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let c := 1 / (2 * C)
  have hc : 0 < c := by dsimp only [c]; positivity
  let x (p : Point) := f p + c * g p
  have hxAff : AffCoord x := by
    intro p q a b hab
    simp only [x, hf p q a b hab, hg p q a b hab]
    ring
  have horder (p : Point) (hpP : p ∈ P) (q : Point) (hqP : q ∈ P) (h : f p < f q) :
      x p < x q := add_lt_add h (mul_lt_mul_of_pos_left (hgorder p hpP q hqP h) hc)
  have hxinj : Set.InjOn x (P : Set Point) := by
    intro p hpP q hqP h
    rcases lt_trichotomy (f p) (f q) with hl | he | hr
    · exact ((horder p hpP q hqP hl).ne h).elim
    · apply hginj hpP hqP
      dsimp only [x] at h
      rw [he] at h
      exact mul_left_cancel₀ hc.ne' (add_left_cancel h)
    · exact ((horder q hqP p hpP hr).ne h.symm).elim
  refine ⟨x, hxAff, hxinj, ?_⟩
  intro p hpP
  have hratio : |g p| ≤ C * f p :=
    (div_le_iff₀ (hp p hpP)).mp ((hB ⟨p, hpP, rfl⟩).trans (le_max_left _ _))
  have hErr : |c * g p| ≤ f p / 2 := calc
    _ = c * |g p| := by rw [abs_mul, abs_of_pos hc]
    _ ≤ c * (C * f p) := mul_le_mul_of_nonneg_left hratio hc.le
    _ = _ := by
      dsimp only [c]
      field_simp [hC.ne']
      ring
  have herr := abs_le.mp hErr
  dsimp only [x]
  exact ⟨by linarith only [herr.1], by linarith only [herr.2]⟩

private theorem dyadic_count_pow (P : Cloud) (f : Point → ℝ) (m : ℝ)
    (hband : ∀ d : ℝ, 0 < d →
      ((P.filter (fun p => d ≤ f p ∧ f p ≤ 2 * d)).card : ℝ) ≤ m) :
    ∀ r : ℕ, ∀ d : ℝ, 0 < d →
      ((P.filter (fun p => d ≤ f p ∧ f p ≤ (2 : ℝ) ^ (r + 1) * d)).card : ℝ) ≤
        ((r : ℝ) + 1) * m := by
  intro r
  induction r with
  | zero =>
    intro d hd
    simpa only [pow_one, Nat.cast_zero, zero_add, one_mul] using hband d hd
  | succ r ih =>
    intro d hd
    let e := (2 : ℝ) ^ (r + 1) * d
    have he : 0 < e := by dsimp only [e]; positivity
    have hplus : (2 : ℝ) ^ (r + 1 + 1) * d = 2 * e := by rw [pow_succ]; unfold e; ring
    let First := P.filter (fun p => d ≤ f p ∧ f p ≤ e)
    let Next := P.filter (fun p => e ≤ f p ∧ f p ≤ 2 * e)
    have hsub : P.filter (fun p => d ≤ f p ∧ f p ≤ 2 * e) ⊆ First ∪ Next := by
      intro p hp
      obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
      rcases le_total (f p) e with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hpP, hlo, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hpP, h, hhi⟩)
    have htotal := (card_le_card hsub).trans (card_union_le First Next)
    have htotal' : ((P.filter (fun p => d ≤ f p ∧ f p ≤ 2 * e)).card : ℝ) ≤
        (First.card : ℝ) + Next.card := by exact_mod_cast htotal
    have hfirst : (First.card : ℝ) ≤ ((r : ℝ) + 1) * m := ih d hd
    have hnext : (Next.card : ℝ) ≤ m := hband e he
    rw [hplus]
    exact htotal'.trans (by push_cast; linarith only [hfirst, hnext])

/-- Failure of a uniform band-density bound gives a spread cloud indexed by
its cardinalities, with positive injective affine coordinates. -/
theorem choose_spread {k l : ℕ} (h : ¬ NoSpread k l) :
    ∃ (U : Ultrafilter ℕ) (P : Clouds) (X : Heights),
      (U : Filter ℕ) ≤ atTop ∧ SpreadCloud U k l P X := by
  classical
  unfold NoSpread at h
  push_neg at h
  have hpick (j : ℕ) : ∃ (Q : Cloud) (f x : Point → ℝ),
      j ≤ Q.card ∧ Bad Q k l ∧ AffCoord x ∧ Set.InjOn x (Q : Set Point) ∧
      (∀ p ∈ Q, 0 < f p ∧ f p / 2 ≤ x p ∧ x p ≤ (3 / 2) * f p) ∧
      ∀ d : ℝ, 0 < d → ((Q.filter (fun p => d ≤ f p ∧ f p ≤ 2 * d)).card : ℝ) ≤
        (Q.card : ℝ) / ((j : ℝ) + 1) := by
    obtain ⟨Q, hbad, hsize, f, hf, hfp, hband⟩ := h j (j + 1) (by omega)
    obtain ⟨x, hx, hxi, hnear⟩ := refine_positive_coord Q hf hfp
    refine ⟨Q, f, x, hsize, hbad, hx, hxi, fun p hp => ⟨hfp p hp, hnear p hp⟩, ?_⟩
    intro d hd
    apply (le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mpr
    have hh := (hband d hd).le
    rw [mul_comm]
    exact_mod_cast hh
  choose Q f x hsize hbad haff hinj hnear hband using hpick
  obtain ⟨V, hV⟩ := exists_ultrafilter_atTop
  let size (j : ℕ) := (Q j).card
  let U := V.map size
  have hU : (U : Filter ℕ) ≤ atTop := by
    change Tendsto size (V : Filter ℕ) atTop
    apply tendsto_atTop.mpr
    intro j
    exact ((eventually_ge_atTop j).filter_mono hV).mono (fun i hi => hi.trans (hsize i))
  let source (n : ℕ) := (Finset.range (n + 1)).filter (fun j => size j = n)
  let s (n : ℕ) := if hn : (source n).Nonempty then (source n).max' hn else 0
  have hselect (i : ℕ) : i ≤ s (size i) ∧ size (s (size i)) = size i := by
    have hi : i ∈ source (size i) := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hsize i)), rfl⟩
    have hne : (source (size i)).Nonempty := ⟨i, hi⟩
    rw [show s (size i) = (source (size i)).max' hne from dif_pos hne]
    exact ⟨(source (size i)).le_max' i hi, (mem_filter.mp (max'_mem _ hne)).2⟩
  have hs : Tendsto s (U : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro j
    change ∀ᶠ i in (V : Filter ℕ), j ≤ s (size i)
    exact ((eventually_ge_atTop j).filter_mono hV).mono (fun i hi => hi.trans (hselect i).1)
  let P : Clouds := fun n => Q (s n)
  let X : Heights := fun n => x (s n)
  have hcount : ∀ᶠ n in (U : Filter ℕ), (P n).card = n := by
    change ∀ᶠ i in (V : Filter ℕ), size (s (size i)) = size i
    exact Eventually.of_forall fun i => (hselect i).2
  refine ⟨U, P, X, hU, ⟨⟨1, ?_⟩, ⟨1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hcount.mono fun _ hn => by rw [one_mul, hn]
  · exact hcount.mono fun _ hn => by rw [one_mul, hn]
  · exact Eventually.of_forall fun n => hbad (s n)
  · exact Eventually.of_forall fun n => haff (s n)
  · exact Eventually.of_forall fun n => hinj (s n)
  · exact Eventually.of_forall fun n p hp =>
      (half_pos (hnear (s n) p hp).1).trans_le (hnear (s n) p hp).2.1
  · intro K ε hK hε
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (3 * K) (by norm_num : (1 : ℝ) < 2)
    have hpow : 3 * K ≤ (2 : ℝ) ^ (r + 1) :=
      hr.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    obtain ⟨L, hL⟩ := exists_nat_ge (((r : ℝ) + 1) / ε)
    have hlarge : ∀ᶠ n in (U : Filter ℕ), L ≤ s n := (tendsto_atTop.mp hs) L
    filter_upwards [hcount, hlarge] with n hn hnL
    intro d hd
    let d' := (2 / 3 : ℝ) * d
    have hd' : 0 < d' := mul_pos (by norm_num) hd
    have hcover : (P n).filter (fun p => d ≤ X n p ∧ X n p ≤ K * d) ⊆
        (P n).filter (fun p => d' ≤ f (s n) p ∧ f (s n) p ≤ (2 : ℝ) ^ (r + 1) * d') := by
      intro p hp
      obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
      have hv := (hnear (s n) p hpP).2
      have hupper : 2 * K * d ≤ (2 : ℝ) ^ (r + 1) * d' := calc
        _ = 3 * K * d' := by dsimp only [d']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow hd'.le
      refine mem_filter.mpr ⟨hpP, ?_, ?_⟩
      · dsimp only [d']
        linarith only [hlo, hv.2]
      · linarith only [hhi, hv.1, hupper]
    have hdyadic := dyadic_count_pow (P n) (f (s n))
      (((P n).card : ℝ) / ((s n : ℝ) + 1)) (hband (s n)) r d' hd'
    have hcoeff : ((r : ℝ) + 1) / ((s n : ℝ) + 1) ≤ ε := by
      have hLn : (L : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hnL
      have h := (div_le_iff₀ hε).mp (hL.trans (hLn.trans (le_add_of_nonneg_right zero_le_one)))
      apply (div_le_iff₀ (by positivity : 0 < (s n : ℝ) + 1)).mpr
      simpa only [mul_comm] using h
    calc
      _ ≤ (((P n).filter (fun p => d' ≤ f (s n) p ∧ f (s n) p ≤ (2 : ℝ) ^ (r + 1) * d')).card : ℝ) :=
        by exact_mod_cast card_le_card hcover
      _ ≤ ((r : ℝ) + 1) * (((P n).card : ℝ) / ((s n : ℝ) + 1)) := hdyadic
      _ = (((r : ℝ) + 1) / ((s n : ℝ) + 1)) * (n : ℝ) := by rw [hn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)

end BLBC
