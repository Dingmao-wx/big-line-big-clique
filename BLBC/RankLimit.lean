import BLBC.Sequence

noncomputable section

open Filter Finset Topology

namespace BLBC

private noncomputable def subsetMaximum (f : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  if h : S.Nonempty then S.sup' h f else 0

/-- The kth smallest value is the least maximum of a k-element subset. -/
private noncomputable def rankValue (A : Finset ℕ) (f : ℕ → ℝ) (k : ℕ)
    (hk : k ≤ A.card) : ℝ :=
  (A.powersetCard k).inf' (powersetCard_nonempty.mpr hk) (subsetMaximum f)

private theorem rankValue_cut (A : Finset ℕ) (f : ℕ → ℝ) (k : ℕ)
    (hk₀ : 0 < k) (hk : k ≤ A.card) (P : ℝ → Prop) [DecidablePred P]
    (hP : ∀ {x y : ℝ}, x ≤ y → P y → P x) :
    P (rankValue A f k hk) ↔ k ≤ (A.filter (fun i => P (f i))).card := by
  constructor
  · intro h
    obtain ⟨S, hS, hmin⟩ := exists_mem_eq_inf' (powersetCard_nonempty.mpr hk) (subsetMaximum f)
    have hdata := mem_powersetCard.mp hS
    have hSn : S.Nonempty := card_pos.mp (hdata.2 ▸ hk₀)
    rw [rankValue, hmin, subsetMaximum, dif_pos hSn] at h
    rw [← hdata.2]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨hdata.1 hi, hP (le_sup' f hi) h⟩
  · intro h
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h
    have hSn : S.Nonempty := card_pos.mp (hc ▸ hk₀)
    have hmem : S ∈ A.powersetCard k :=
      mem_powersetCard.mpr ⟨hS.trans (filter_subset _ _), hc⟩
    have hmin : rankValue A f k hk ≤ subsetMaximum f S := inf'_le (subsetMaximum f) hmem
    obtain ⟨i, hi, heq⟩ := exists_mem_eq_sup' hSn f
    apply hP hmin
    rw [subsetMaximum, dif_pos hSn, heq]
    exact (mem_filter.mp (hS hi)).2

private theorem rankValue_le_add (A : Finset ℕ) (f g : ℕ → ℝ) (k : ℕ)
    (hk₀ : 0 < k) (hk : k ≤ A.card) (ε : ℝ) (h : ∀ i ∈ A, f i ≤ g i + ε) :
    rankValue A f k hk ≤ rankValue A g k hk + ε := by
  let r := rankValue A g k hk
  apply (rankValue_cut A f k hk₀ hk (· ≤ r + ε) (fun hxy hy => hxy.trans hy)).mpr
  have hg : k ≤ (A.filter (fun i => g i ≤ r)).card :=
    (rankValue_cut A g k hk₀ hk (· ≤ r) (fun hxy hy => hxy.trans hy)).mp le_rfl
  refine hg.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hiA, hir⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hiA, (h i hiA).trans (add_le_add_right hir ε)⟩

private theorem rankValue_tendsto {A : Finset ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ i ∈ A, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ A.card) :
    Tendsto (fun n => rankValue A (f n) k hk) atTop (𝓝 (rankValue A g k hk)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hclose : ∀ᶠ n in atTop, ∀ i ∈ A, |f n i - g i| < ε / 2 :=
    (eventually_all_finset A).mpr (fun i hi => by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (h i hi)) _ (half_pos hε))
  filter_upwards [hclose] with n hn
  have hfg := rankValue_le_add A (f n) g k hk₀ hk (ε / 2) (fun i hi => by
    linarith [(le_abs_self (f n i - g i)).trans_lt (hn i hi)])
  have hgf := rankValue_le_add A g (f n) k hk₀ hk (ε / 2) (fun i hi => by
    linarith [(neg_abs_le (f n i - g i)), hn i hi])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A finite ranked window inherits the adjacent-span comparisons of a
pointwise convergent sequence. -/
theorem ranked_limit {A : Finset ℕ} {m : ℕ} {K : ℝ} {f : ℕ → ℕ → ℝ}
    {g : ℕ → ℝ} (h : ∀ i ∈ A, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (hu : ∀ᶠ n in atTop, ∃ u : ℤ → ℝ, Ranked A (f n) u ∧
      Rank.WindowComparison u K m 1 A.card) :
    ∃ u : ℤ → ℝ, Ranked A g u ∧ Rank.WindowComparison u K m 1 A.card := by
  by_cases hA : A.Nonempty
  swap
  · have hcard : A.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hA)
    refine ⟨fun _ => 0, ⟨monotone_const, ?_, ?_⟩, ?_⟩
    · intro i hi hiA
      omega
    · intro i hi hiA
      omega
    · intro i j hj hi hiA
      omega
  have hcard : 0 < A.card := card_pos.mpr hA
  let k (i : ℤ) := (max 1 (min i (A.card : ℤ))).toNat
  have hk₀ (i : ℤ) : 0 < k i := by
    dsimp only [k]
    have hmax := le_max_left (1 : ℤ) (min i (A.card : ℤ))
    omega
  have hk (i : ℤ) : k i ≤ A.card := by
    dsimp only [k]
    have hmax : max 1 (min i (A.card : ℤ)) ≤ (A.card : ℤ) :=
      max_le (by exact_mod_cast hcard) (min_le_right _ _)
    omega
  have hki (i : ℤ) (hi : 1 ≤ i) (hiA : i ≤ (A.card : ℤ)) : (k i : ℤ) = i := by
    dsimp only [k]
    rw [min_eq_left hiA, max_eq_right hi]
    omega
  let values (F : ℕ → ℝ) (i : ℤ) := rankValue A F (k i) (hk i)
  have hcut (F : ℕ → ℝ) (i : ℤ) (hi : 1 ≤ i) (hiA : i ≤ (A.card : ℤ))
      (P : ℝ → Prop) [DecidablePred P] (hP : ∀ {x y : ℝ}, x ≤ y → P y → P x) :
      P (values F i) ↔ i ≤ ((A.filter (fun j => P (F j))).card : ℤ) := by
    refine (rankValue_cut A F (k i) (hk₀ i) (hk i) P hP).trans ?_
    have hcast := hki i hi hiA
    omega
  have hmono : Monotone (values g) := by
    intro i j hij
    have hkij : k i ≤ k j := by
      dsimp only [k]
      exact Int.toNat_le_toNat (max_le_max_left _ (min_le_min_right _ hij))
    have hj := (rankValue_cut A g (k j) (hk₀ j) (hk j)
      (· ≤ values g j) (fun hab hb => hab.trans hb)).mp le_rfl
    exact (rankValue_cut A g (k i) (hk₀ i) (hk i)
      (· ≤ values g j) (fun hab hb => hab.trans hb)).mpr (hkij.trans hj)
  have heq (F : ℕ → ℝ) (u : ℤ → ℝ) (hr : Ranked A F u) (i : ℤ)
      (hi : 1 ≤ i) (hiA : i ≤ (A.card : ℤ)) : values F i = u i := by
    have hle (c : ℝ) : values F i ≤ c ↔ u i ≤ c :=
      (hcut F i hi hiA (· ≤ c) (fun hab hb => hab.trans hb)).trans (hr.lecut i hi hiA c).symm
    exact le_antisymm ((hle (u i)).mpr le_rfl) ((hle (values F i)).mp le_rfl)
  refine ⟨values g, ⟨hmono, ?_, ?_⟩, ?_⟩
  · intro i hi hiA c
    exact hcut g i hi hiA (· < c) (fun hxy hy => hxy.trans_lt hy)
  · intro i hi hiA c
    exact hcut g i hi hiA (· ≤ c) (fun hxy hy => hxy.trans hy)
  · intro i j hj hi hiA
    have hconv (r : ℤ) : Tendsto (fun n => values (f n) r) atTop (𝓝 (values g r)) :=
      rankValue_tendsto h (k r) (hk₀ r) (hk r)
    have hcompare : ∀ᶠ n in atTop, Rank.ComparableAt (values (f n)) K i j := by
      filter_upwards [hu] with n hn
      obtain ⟨u, hr, hC⟩ := hn
      have hc := hC i j hj hi hiA
      have hj₀ : 0 ≤ j := by omega
      unfold Rank.ComparableAt Rank.span at hc ⊢
      rw [heq (f n) u hr i (by omega) (by omega),
        heq (f n) u hr (i + j) (by omega) (by omega),
        heq (f n) u hr (i + j + j) (by omega) (by omega)]
      exact hc
    have hspan₁ := (hconv (i + j)).sub (hconv i)
    have hspan₂ := (hconv (i + j + j)).sub (hconv (i + j))
    exact ⟨le_of_tendsto_of_tendsto (hspan₁.div_const K) hspan₂ (hcompare.mono (fun _ hn => hn.1)),
      le_of_tendsto_of_tendsto hspan₂ (hspan₁.const_mul K) (hcompare.mono (fun _ hn => hn.2))⟩

end BLBC

