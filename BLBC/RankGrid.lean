import BLBC.RankWindow
import BLBC.Diffuse

noncomputable section

open Filter Finset Topology

namespace BLBC

private def gridWidth (P : Cloud) (J : ℕ) : ℕ := P.card / J + 1

private def gridIndex (P : Cloud) (g : Point → ℝ) (J : ℕ) (p : Point) : ℕ :=
  (posRank P g p - 1) / gridWidth P J

private def gridBlock (P : Cloud) (g : Point → ℝ) (J a : ℕ) : Cloud :=
  rankWindow P g (min (a * gridWidth P J) P.card) (min ((a + 1) * gridWidth P J) P.card)

private theorem pos_rank_bounds {P : Cloud} {g : Point → ℝ} {p : Point} (hp : p ∈ P) :
    0 < posRank P g p ∧ posRank P g p ≤ P.card :=
  ⟨card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, le_rfl⟩⟩, card_filter_le _ _⟩

private theorem mem_gridBlock {P : Cloud} {g : Point → ℝ} {J a : ℕ} {p : Point} :
    p ∈ gridBlock P g J a ↔ p ∈ P ∧ gridIndex P g J p = a := by
  let w := gridWidth P J
  let r := posRank P g p
  have hw : 0 < w := Nat.succ_pos _
  have hinterval (hp : p ∈ P) : a * w < r ∧ r ≤ (a + 1) * w ↔ gridIndex P g J p = a := by
    have hpos : 0 < r := (pos_rank_bounds (g := g) hp).1
    change a * w < r ∧ r ≤ (a + 1) * w ↔ (r - 1) / w = a
    constructor
    · rintro ⟨hlo, hhi⟩
      have hl := (Nat.le_div_iff_mul_le hw).mpr (show a * w ≤ r - 1 by omega)
      have hh := (Nat.div_lt_iff_lt_mul hw).mpr (show r - 1 < (a + 1) * w by omega)
      omega
    · intro he
      have hlo := Nat.div_mul_le_self (r - 1) w
      have hhi := Nat.lt_mul_div_succ (r - 1) hw
      rw [he] at hlo hhi
      rw [mul_comm w] at hhi
      exact ⟨by omega, by omega⟩
  change p ∈ rankWindow P g (min (a * w) P.card) (min ((a + 1) * w) P.card) ↔
    p ∈ P ∧ gridIndex P g J p = a
  rw [mem_rankWindow]
  change p ∈ P ∧ min (a * w) P.card < r ∧ r ≤ min ((a + 1) * w) P.card ↔ _
  constructor
  · rintro ⟨hp, hl, hh⟩
    have hrP : r ≤ P.card := (pos_rank_bounds (g := g) hp).2
    exact ⟨hp, (hinterval hp).mp ⟨(min_lt_iff.mp hl).resolve_right (not_lt_of_ge hrP),
      hh.trans (min_le_left _ _)⟩⟩
  · rintro ⟨hp, he⟩
    have hrP : r ≤ P.card := (pos_rank_bounds (g := g) hp).2
    have ⟨hl, hh⟩ := (hinterval hp).mpr he
    exact ⟨hp, (min_le_left _ _).trans_lt hl, le_min hh hrP⟩

private theorem grid_index_lt {P : Cloud} {g : Point → ℝ} {J : ℕ} (hJ : 0 < J)
    {p : Point} (hp : p ∈ P) : gridIndex P g J p < J := by
  have hr := (pos_rank_bounds (g := g) hp).2
  have hwidth := Nat.lt_mul_div_succ P.card hJ
  change P.card < J * gridWidth P J at hwidth
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ((Nat.sub_le _ _).trans_lt (hr.trans_lt hwidth))

private theorem grid_card_le {P : Cloud} {g : Point → ℝ}
    (hg : Set.InjOn g (P : Set Point)) (J a : ℕ) : (gridBlock P g J a).card ≤ gridWidth P J := by
  let w := gridWidth P J
  change (rankWindow P g (min (a * w) P.card) (min ((a + 1) * w) P.card)).card ≤ w
  have hm : a * w ≤ (a + 1) * w := Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [rankWindow_card hg (min_le_min_right _ hm) (min_le_right _ _)]
  by_cases h : a * w ≤ P.card
  · rw [min_eq_left h]
    have hh := min_le_left ((a + 1) * w) P.card
    simp only [Nat.add_mul, one_mul] at hh ⊢
    omega
  · rw [min_eq_right (le_of_not_ge h)]
    have hh := min_le_right ((a + 1) * w) P.card
    omega

private theorem grid_order {P : Cloud} {f g : Point → ℝ}
    (hg : ∀ p ∈ P, ∀ q ∈ P, f p < f q → g p < g q)
    {J a b : ℕ} (hab : a < b) {p q : Point}
    (hp : p ∈ gridBlock P g J a) (hq : q ∈ gridBlock P g J b) : f p ≤ f q := by
  apply le_of_not_gt
  intro hqp
  have hPp := (mem_gridBlock.mp hp).1
  have hPq := (mem_gridBlock.mp hq).1
  have hr := pos_strict hPq hPp (hg q hPq p hPp hqp)
  have hmono : gridIndex P g J q ≤ gridIndex P g J p :=
    Nat.div_le_div_right (Nat.sub_le_sub_right hr.le 1)
  rw [(mem_gridBlock.mp hp).2, (mem_gridBlock.mp hq).2] at hmono
  exact (not_lt_of_ge hmono) hab

private theorem grid_count {P E : Cloud} {g : Point → ℝ} {J : ℕ} {S : Finset ℕ}
    (hE : E ⊆ P) (hmap : ∀ p ∈ E, gridIndex P g J p ∈ S) :
    E.card = ∑ a ∈ S, (gridBlock P g J a ∩ E).card := by
  classical
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro a ha
  congr 1
  ext p
  simp only [mem_filter, mem_inter, mem_gridBlock]
  exact ⟨fun h => ⟨⟨hE h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

private theorem count_grid_sub {P E : Cloud} {g : Point → ℝ} {J : ℕ}
    (hE : E ⊆ P) (S : Finset ℕ) : (∑ a ∈ S, (gridBlock P g J a ∩ E).card) ≤ E.card := by
  classical
  let E' := E.filter (fun p => gridIndex P g J p ∈ S)
  have hE' : E' ⊆ P := fun p hp => hE (mem_filter.mp hp).1
  have heq := grid_count hE' (fun p hp => (mem_filter.mp hp).2)
  have hmatch (a : ℕ) (ha : a ∈ S) : gridBlock P g J a ∩ E' = gridBlock P g J a ∩ E := by
    ext p
    simp only [E', mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (mem_gridBlock.mp h.1).2.symm ▸ ha⟩⟩
  rw [sum_congr rfl (fun a ha => congrArg Finset.card (hmatch a ha))] at heq
  exact heq.symm.le.trans (card_filter_le _ _)

private def richBlocks (P D : Cloud) (g : Point → ℝ) (J : ℕ) (γ : ℝ) : Finset ℕ :=
  (range J).filter fun a => γ * (gridBlock P g J a).card ≤ (gridBlock P g J a ∩ D).card

private def gridSample (P A D : Cloud) (g : Point → ℝ) (J : ℕ) (γ : ℝ) : Cloud :=
  A.filter fun p => gridIndex P g J p ∈ richBlocks P D g J γ

private theorem grid_sample_card {P A D : Cloud} {g : Point → ℝ} {J : ℕ} (hJ : 0 < J)
    (hA : A ⊆ P) (hD : D ⊆ P) {ε γ err : ℝ} (hε : 0 ≤ ε)
    (hγ : 0 ≤ γ) (herr : 0 ≤ err)
    (hAcard : ∀ a ∈ range J, ε * (gridBlock P g J a).card ≤ (gridBlock P g J a ∩ A).card + err) :
    ε * ((D.card : ℝ) - γ * P.card) ≤ (gridSample P A D g J γ).card + J * err := by
  classical
  let G := gridBlock P g J
  let rich := richBlocks P D g J γ
  let E := gridSample P A D g J γ
  have hrich : rich ⊆ range J := filter_subset _ _
  have hPsum : (P.card : ℝ) = ∑ a ∈ range J, ((G a).card : ℝ) := by
    have h := grid_count (g := g) (J := J) (Subset.rfl : P ⊆ P)
      (fun _ hp => mem_range.mpr (grid_index_lt (g := g) hJ hp))
    have hi (a : ℕ) : gridBlock P g J a ∩ P = gridBlock P g J a :=
      inter_eq_left.mpr (rankWindow_subset _ _ _ _)
    simp only [hi] at h
    exact_mod_cast h
  have hDsum : (D.card : ℝ) = ∑ a ∈ range J, ((G a ∩ D).card : ℝ) := by
    have h := grid_count (g := g) (J := J) hD
      (fun _ hp => mem_range.mpr (grid_index_lt (g := g) hJ (hD hp)))
    exact_mod_cast h
  have hEsum : (E.card : ℝ) = ∑ a ∈ rich, ((G a ∩ A).card : ℝ) := by
    have heA : E ⊆ A := filter_subset _ _
    have h := grid_count (g := g) (J := J) (heA.trans hA)
      (fun p hp => (mem_filter.mp hp).2)
    have heq (a : ℕ) (ha : a ∈ rich) : G a ∩ E = G a ∩ A := by
      ext p
      simp only [mem_inter]
      constructor
      · exact fun h => ⟨h.1, heA h.2⟩
      · intro h
        refine ⟨h.1, mem_filter.mpr ⟨h.2, ?_⟩⟩
        rw [(mem_gridBlock.mp h.1).2]
        exact ha
    rw [sum_congr rfl (fun a ha => congrArg Finset.card (heq a ha))] at h
    exact_mod_cast h
  have hDtotal : (D.card : ℝ) ≤ (∑ a ∈ rich, ((G a).card : ℝ)) + γ * P.card := by
    calc
      _ = ∑ a ∈ range J, ((G a ∩ D).card : ℝ) := hDsum
      _ ≤ ∑ a ∈ range J, ((if a ∈ rich then ((G a).card : ℝ) else 0) + γ * (G a).card) := by
        apply sum_le_sum
        intro a ha
        by_cases h : a ∈ rich
        · rw [if_pos h]
          have hcount : ((G a ∩ D).card : ℝ) ≤ ((G a).card : ℝ) := by
            exact_mod_cast card_le_card (inter_subset_left : G a ∩ D ⊆ G a)
          exact hcount.trans (le_add_of_nonneg_right (by positivity))
        · rw [if_neg h, zero_add]
          apply le_of_lt
          refine lt_of_not_ge fun hc => h ?_
          exact mem_filter.mpr ⟨ha, hc⟩
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← hPsum, ← sum_filter]
        have hf : (range J).filter (fun a => a ∈ rich) = rich := by
          ext a
          simp only [mem_filter, and_iff_right_iff_imp]
          exact fun h => hrich h
        rw [hf]
  calc
    _ ≤ ε * (∑ a ∈ rich, ((G a).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hDtotal]) hε
    _ = ∑ a ∈ rich, ε * ((G a).card : ℝ) := mul_sum _ _ _
    _ ≤ ∑ a ∈ rich, (((G a ∩ A).card : ℝ) + err) :=
      sum_le_sum (fun a ha => hAcard a (hrich ha))
    _ = (E.card : ℝ) + (rich.card : ℝ) * err := by
      rw [sum_add_distrib, ← hEsum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc : (rich.card : ℝ) ≤ (J : ℝ) := by
        exact_mod_cast (card_le_card hrich).trans_eq (card_range J)
      exact add_le_add_left (mul_le_mul_of_nonneg_right hc herr) _

private theorem grid_sample_cluster {P A D R : Cloud} {f g : Point → ℝ} {J : ℕ}
    (hg : Set.InjOn g (P : Set Point))
    (hfg : ∀ p ∈ P, ∀ q ∈ P, f p < f q → g p < g q)
    (hA : A ⊆ P) (hD : D ⊆ P) {γ x δ : ℝ} (hγ : 0 ≤ γ)
    (hR : R ⊆ gridSample P A D g J γ) (hRne : R.Nonempty)
    (hne : ∀ p ∈ R, |f p - x| ≤ δ) :
    γ * ((R.card : ℝ) - 2 * gridWidth P J) ≤ ((D.filter (fun p => |f p - x| ≤ δ)).card : ℝ) := by
  classical
  let G := gridBlock P g J
  let idx := gridIndex P g J
  let S := R.image idx
  have hS : S.Nonempty := hRne.image _
  let lo := S.min' hS
  let hi := S.max' hS
  have hlo : lo ∈ S := S.min'_mem _
  have hhi : hi ∈ S := S.max'_mem _
  let I := (S.erase lo).erase hi
  let R' := R \ (G lo ∪ G hi)
  let D' := D.filter (fun p => |f p - x| ≤ δ)
  have hRP : R ⊆ P := hR.trans ((filter_subset _ _).trans hA)
  have hRsum : (R'.card : ℝ) ≤ ∑ a ∈ I, ((G a).card : ℝ) := by
    have hm (p : Point) (hp : p ∈ R') : idx p ∈ I := by
      obtain ⟨hpR, hout⟩ := mem_sdiff.mp hp
      have hn := not_mem_union.mp hout
      have hno (b : ℕ) (hb : p ∉ G b) : idx p ≠ b :=
        fun he => hb (mem_gridBlock.mpr ⟨hRP hpR, he⟩)
      exact mem_erase.mpr ⟨hno hi hn.2, mem_erase.mpr ⟨hno lo hn.1, mem_image_of_mem _ hpR⟩⟩
    have h := grid_count (sdiff_subset.trans hRP) hm
    exact_mod_cast h.le.trans (sum_le_sum (fun a _ => card_le_card inter_subset_left))
  have hRbound : (R.card : ℝ) ≤ (R'.card : ℝ) + 2 * gridWidth P J := by
    have hU : (G lo ∪ G hi).card ≤ 2 * gridWidth P J := by
      have h := (card_union_le (G lo) (G hi)).trans
        (Nat.add_le_add (grid_card_le hg J lo) (grid_card_le hg J hi))
      omega
    have h := (card_le_card_sdiff_add_card (s := R) (t := G lo ∪ G hi)).trans
      (Nat.add_le_add_left hU _)
    exact_mod_cast h
  have hDsum : ∑ a ∈ I, γ * ((G a).card : ℝ) ≤ (D'.card : ℝ) := by
    have hint (a : ℕ) (ha : a ∈ I) : lo < a ∧ a < hi ∧ a ∈ S := by
      obtain ⟨hahi, ha⟩ := mem_erase.mp ha
      obtain ⟨halo, ha⟩ := mem_erase.mp ha
      exact ⟨lt_of_le_of_ne (S.min'_le _ ha) halo.symm, lt_of_le_of_ne (S.le_max' _ ha) hahi, ha⟩
    have hrich (a : ℕ) (ha : a ∈ I) : γ * ((G a).card : ℝ) ≤ (G a ∩ D).card := by
      obtain ⟨p, hp, hpa⟩ := mem_image.mp (hint a ha).2.2
      have hpE := (mem_filter.mp (hR hp)).2
      rw [show gridIndex P g J p = a from hpa] at hpE
      exact (mem_filter.mp hpE).2
    obtain ⟨p₀, hp₀, hp₀b⟩ := mem_image.mp hlo
    obtain ⟨p₁, hp₁, hp₁b⟩ := mem_image.mp hhi
    have hp₀G : p₀ ∈ G lo := mem_gridBlock.mpr ⟨hRP hp₀, hp₀b⟩
    have hp₁G : p₁ ∈ G hi := mem_gridBlock.mpr ⟨hRP hp₁, hp₁b⟩
    have hsub (a : ℕ) (ha : a ∈ I) : G a ∩ D ⊆ G a ∩ D' := by
      intro p hp
      obtain ⟨hpG, hpD⟩ := mem_inter.mp hp
      have hlow := grid_order hfg (hint a ha).1 hp₀G hpG
      have hhigh := grid_order hfg (hint a ha).2.1 hpG hp₁G
      have hnear₀ := (abs_le.mp (hne p₀ hp₀)).1
      have hnear₁ := (abs_le.mp (hne p₁ hp₁)).2
      exact mem_inter.mpr ⟨hpG, mem_filter.mpr ⟨hpD, abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩
    calc
      _ ≤ ∑ a ∈ I, ((G a ∩ D).card : ℝ) := sum_le_sum hrich
      _ ≤ ∑ a ∈ I, ((G a ∩ D').card : ℝ) :=
        sum_le_sum (fun a ha => by exact_mod_cast card_le_card (hsub a ha))
      _ ≤ _ := by
        exact_mod_cast count_grid_sub (E := D') (g := g) (J := J) ((filter_subset _ _).trans hD) I
  rw [← mul_sum] at hDsum
  exact (mul_le_mul_of_nonneg_left (by linarith only [hRsum, hRbound]) hγ).trans hDsum

private theorem grid_width_small {U : Ultrafilter ℕ} {P : Clouds} {J : ℕ → ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hP : BoundedSize U P)
    (hJ : Tendsto J (U : Filter ℕ) atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (U : Filter ℕ), (gridWidth (P n) (J n) : ℝ) ≤ δ * n := by
  obtain ⟨K, hK⟩ := hP
  have hhalf := half_pos hδ
  obtain ⟨j, hj⟩ := exists_nat_gt ((K : ℝ) / (δ / 2))
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (δ / 2))
  have hj₀ : 0 < j := Nat.cast_pos.mp ((div_nonneg (Nat.cast_nonneg _) hhalf.le).trans_lt hj)
  filter_upwards [hK, tendsto_atTop.mp hJ j, (eventually_ge_atTop m).filter_mono hU]
    with n hKn hJn hn
  have hjPos : 0 < (J n : ℝ) := Nat.cast_pos.mpr (hj₀.trans_le hJn)
  have hKJ : (K : ℝ) ≤ (δ / 2) * (J n : ℝ) := by
    have hlt := (div_lt_iff₀ hhalf).mp (hj.trans_le (Nat.cast_le.mpr hJn))
    simpa only [mul_comm] using hlt.le
  have hquot : (((P n).card / J n : ℕ) : ℝ) * (J n : ℝ) ≤ (K : ℝ) * n := by
    exact_mod_cast (Nat.div_mul_le_self (P n).card (J n)).trans hKn
  have hq : (((P n).card / J n : ℕ) : ℝ) ≤ (δ / 2) * n := by
    apply (mul_le_mul_iff_of_pos_right hjPos).mp
    refine hquot.trans ?_
    calc
      _ ≤ ((δ / 2) * (J n : ℝ)) * n := mul_le_mul_of_nonneg_right hKJ (Nat.cast_nonneg _)
      _ = _ := by ring
  have hone : (1 : ℝ) ≤ (δ / 2) * n := by
    have hlt := (div_lt_iff₀ hhalf).mp (hm.trans_le (Nat.cast_le.mpr hn))
    simpa only [mul_comm] using hlt.le
  dsimp only [gridWidth]
  push_cast
  linarith only [hq, hone]

/-- If the complement of A is large and diffuse, some positive rank window
has arbitrarily small relative A-mass. -/
theorem sparse_window {U : Ultrafilter ℕ} {P A : Clouds} {f g : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (ha : Subcloud U A P)
    (hd : Large U (fun n => P n \ A n)) (hdiff : ¬ HasCluster U (fun n => P n \ A n) f)
    (hat : ∀ E : Clouds, Large U E → Subcloud U E A → HasCluster U E f)
    (hg : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (g n) (P n : Set Point) ∧
      ∀ p ∈ P n, ∀ q ∈ P n, f n p < f n q → g n p < g n q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ i j : ℕ → ℕ, (∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ (P n).card) ∧
      0 < mass U (fun n => rankWindow (P n) (g n) (i n) (j n)) ∧
      mass U (fun n => rankWindow (P n) (g n) (i n) (j n) ∩ A n) ≤
        ε * mass U (fun n => rankWindow (P n) (g n) (i n) (j n)) := by
  classical
  by_contra hnone
  let D : Clouds := fun n => P n \ A n
  have hDP : Subcloud U D P := Eventually.of_forall (fun _ => sdiff_subset)
  have hbD := hp.mono hDP
  obtain ⟨c, hcd⟩ := hd
  obtain ⟨K, hKP⟩ := hp
  have hp : BoundedSize U P := ⟨K, hKP⟩
  let c₀ : ℝ := (c : ℝ) + 1
  let K₀ : ℝ := (K : ℝ) + 1
  let α : ℝ := 1 / c₀
  let γ : ℝ := α / (2 * K₀)
  let η : ℝ := ε * α / 4
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  have hα : 0 < α := one_div_pos.mpr hc₀
  have hγ : 0 < γ := div_pos hα (by positivity)
  have hη : 0 < η := div_pos (mul_pos he hα) (by norm_num)
  have hγK : γ * K₀ = α / 2 := by
    dsimp only [γ]
    field_simp [hK₀.ne']
    ring
  have hnpos : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n :=
    (eventually_gt_atTop 0).filter_mono hU
  have hBlock (J b : ℕ) :
      ε * mass U (fun n => gridBlock (P n) (g n) J b) ≤
        mass U (fun n => gridBlock (P n) (g n) J b ∩ A n) := by
    let i (n : ℕ) := min (b * gridWidth (P n) J) (P n).card
    let j (n : ℕ) := min ((b + 1) * gridWidth (P n) J) (P n).card
    let W : Clouds := fun n => gridBlock (P n) (g n) J b
    have hWP : Subcloud U W P := Eventually.of_forall (fun n => rankWindow_subset _ _ _ _)
    have hbW := hp.mono hWP
    have hcap : Subcloud U (fun n => W n ∩ A n) W :=
      Eventually.of_forall (fun _ => inter_subset_left)
    change ε * mass U W ≤ mass U (fun n => W n ∩ A n)
    by_cases hpos : 0 < mass U W
    · apply le_of_not_gt
      intro hlt
      have hevent : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ (P n).card :=
        Eventually.of_forall (fun n => ⟨min_le_min_right _
          (Nat.mul_le_mul_right _ (Nat.le_succ _)), min_le_right _ _⟩)
      exact hnone ⟨i, j, hevent, hpos, hlt.le⟩
    · rw [le_antisymm (le_of_not_gt hpos) (mass_nonneg hbW), mul_zero]
      exact mass_nonneg (hbW.mono hcap)
  have hlocal (J b : ℕ) (hJ : 0 < J) : ∀ᶠ n in (U : Filter ℕ),
      ε * ((gridBlock (P n) (g n) J b).card : ℝ) ≤
        ((gridBlock (P n) (g n) J b ∩ A n).card : ℝ) + (η / (J : ℝ)) * n := by
    let W : Clouds := fun n => gridBlock (P n) (g n) J b
    have hWP : Subcloud U W P :=
      Eventually.of_forall (fun n => rankWindow_subset _ _ _ _)
    have hbW := hp.mono hWP
    have hcap : Subcloud U (fun n => W n ∩ A n) W :=
      Eventually.of_forall (fun _ => inter_subset_left)
    have hpos : 0 < η / (J : ℝ) := div_pos hη (Nat.cast_pos.mpr hJ)
    have hlt : ε * mass U W < mass U (fun n => W n ∩ A n) + η / (J : ℝ) := by
      linarith only [hBlock J b, hpos]
    have hnear := ((mass_tendsto hbW).const_mul ε).eventually_lt
      ((mass_tendsto (hbW.mono hcap)).add_const (η / (J : ℝ))) hlt
    filter_upwards [hnear, hnpos] with n hn hn₀
    have hnP : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
    change ε * ((W n).card / (n : ℝ)) < ((W n ∩ A n).card / (n : ℝ)) + η / (J : ℝ) at hn
    have hh := mul_lt_mul_of_pos_right hn hnP
    rw [add_mul, mul_assoc ε, div_mul_cancel₀ _ hnP.ne', div_mul_cancel₀ _ hnP.ne'] at hh
    exact hh.le
  have htest (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), ∀ b ∈ range (j + 1),
      ε * ((gridBlock (P n) (g n) (j + 1) b).card : ℝ) ≤
        ((gridBlock (P n) (g n) (j + 1) b ∩ A n).card : ℝ) + (η / ((j + 1 : ℕ) : ℝ)) * n :=
    (eventually_all_finset _).mpr (fun b _ => hlocal (j + 1) b (Nat.succ_pos j))
  obtain ⟨s, hs, hsTest⟩ := slow_index hU htest
  let J (n : ℕ) := s n + 1
  have hJtop : Tendsto J (U : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact (tendsto_atTop.mp hs b).mono (fun n hn => hn.trans (Nat.le_succ _))
  let E : Clouds := fun n => gridSample (P n) (A n) (D n) (g n) (J n) γ
  have hEA : Subcloud U E A := Eventually.of_forall (fun _ => filter_subset _ _)
  have hbE := hp.mono (hEA.trans ha)
  have hEmass : η ≤ mass U E := by
    apply ge_of_tendsto (mass_tendsto hbE)
    filter_upwards [hcd, hKP, ha, hsTest, hnpos] with n hDn hPn hAn hTn hn
    have hDsize : α * n ≤ (D n).card := by
      have hDn' : (n : ℝ) ≤ (c : ℝ) * (D n).card := by exact_mod_cast hDn
      have hbd : (n : ℝ) ≤ (D n).card * c₀ := by
        rw [mul_comm]
        exact hDn'.trans (mul_le_mul_of_nonneg_right (by dsimp [c₀]; linarith) (Nat.cast_nonneg _))
      dsimp only [α]
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ hc₀).mpr hbd
    have hPsize : ((P n).card : ℝ) ≤ K₀ * n := by
      have hPn' : ((P n).card : ℝ) ≤ (K : ℝ) * n := by exact_mod_cast hPn
      exact hPn'.trans (mul_le_mul_of_nonneg_right (by dsimp [K₀]; linarith) (Nat.cast_nonneg _))
    have hterm := grid_sample_card (Nat.succ_pos (s n)) hAn (sdiff_subset : D n ⊆ P n) he.le hγ.le
      (mul_nonneg (div_nonneg hη.le (Nat.cast_nonneg _)) (Nat.cast_nonneg n)) hTn
    have hJn : (J n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have herr : (J n : ℝ) * ((η / (J n : ℝ)) * n) = η * n := by
      field_simp [hJn]
    change ε * ((D n).card - γ * (P n).card) ≤ (E n).card + (J n : ℝ) * (η / (J n : ℝ) * n) at hterm
    rw [herr] at hterm
    have hγP := mul_le_mul_of_nonneg_left hPsize hγ.le
    rw [← mul_assoc, hγK] at hγP
    have hdiff' : α * n / 2 ≤ (D n).card - γ * (P n).card := by linarith only [hDsize, hγP]
    have hdiff'' := mul_le_mul_of_nonneg_left hdiff' he.le
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    dsimp only [η] at hterm ⊢
    linarith only [hterm, hdiff'']
  obtain ⟨R, hRL, hRE, x, hRx⟩ := hat E ((mass_pos_iff hU hbE).mp (hη.trans_le hEmass)) hEA
  have hbR := hbE.mono hRE
  let m := mass U R
  have hm : 0 < m := (mass_pos_iff hU hbR).mpr hRL
  have hnear : ∀ᶠ n in (U : Filter ℕ), m / 2 < ((R n).card : ℝ) / n :=
    (mass_tendsto hbR).eventually (Ioi_mem_nhds (show m / 2 < m by linarith))
  obtain ⟨δ, hδ, hsmall⟩ := (diffuse_iff hU hbD).mp hdiff |x| (γ * m / 8) (by positivity)
  have hw := grid_width_small hU hp hJtop (show 0 < m / 8 by positivity)
  have hfalse : ∀ᶠ n in (U : Filter ℕ), False := by
    filter_upwards [hnear, hsmall, hw, hnpos, hRE, hRx δ hδ, ha, hg]
      with n hRn hsn hwn hn hREn hRxn hAn hgn
    have hRn' := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hRn
    have hRpos : 0 < (R n).card :=
      Nat.cast_pos.mp ((mul_pos (half_pos hm) (Nat.cast_pos.mpr hn)).trans hRn')
    have hlower := grid_sample_cluster hgn.1 hgn.2 hAn (sdiff_subset : D n ⊆ P n)
      hγ.le hREn (card_pos.mp hRpos) hRxn
    have huv := hsn x le_rfl
    have hmiddle : m / 4 * n ≤ (R n).card - 2 * gridWidth (P n) (J n) := by
      linarith only [hRn', hwn]
    have hmul := mul_le_mul_of_nonneg_left hmiddle hγ.le
    have hpos := mul_pos (mul_pos hγ hm) (Nat.cast_pos.mpr hn)
    nlinarith only [hlower, huv, hmul, hpos]
  exact hfalse.exists.choose_spec

end BLBC






