import BLBC.Ranks
import BLBC.ListExists
import BLBC.Mass

noncomputable section

open Finset Filter Topology

namespace BLBC

def rankWindow (P : Cloud) (g : Point → ℝ) (i j : ℕ) : Cloud :=
  P.filter fun p => i < posRank P g p ∧ posRank P g p ≤ j

@[simp] theorem mem_rankWindow {P : Cloud} {g : Point → ℝ} {i j : ℕ} {p : Point} :
    p ∈ rankWindow P g i j ↔ p ∈ P ∧ i < posRank P g p ∧ posRank P g p ≤ j := mem_filter

theorem rankWindow_subset (P : Cloud) (g : Point → ℝ) (i j : ℕ) :
    rankWindow P g i j ⊆ P := filter_subset _ _

theorem rankWindow_mono {P : Cloud} {g : Point → ℝ} {i j i' j' : ℕ}
    (hi : i' ≤ i) (hj : j ≤ j') : rankWindow P g i j ⊆ rankWindow P g i' j' := by
  intro p hp
  obtain ⟨hpP, hlo, hhi⟩ := mem_rankWindow.mp hp
  exact mem_rankWindow.mpr ⟨hpP, hi.trans_lt hlo, hhi.trans hj⟩

theorem rankWindow_card {P : Cloud} {g : Point → ℝ}
    (hg : Set.InjOn g (P : Set Point)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.card) :
    (rankWindow P g i j).card = j - i := by
  obtain ⟨u, hu⟩ := listed_exists P g
  have himage : (rankWindow P g i j).image (posRank P g) = Ioc i (i + (j - i)) := by
    rw [Nat.add_sub_of_le hij]
    ext k
    simp only [mem_image, mem_rankWindow, mem_Ioc]
    constructor
    · rintro ⟨p, ⟨_, hi', hj'⟩, rfl⟩
      exact ⟨hi', hj'⟩
    · rintro ⟨hi', hj'⟩
      obtain ⟨⟨p, hp, hpg⟩, _, hc⟩ := hu.at_rank hg (j := (k : ℤ)) (by omega) (by omega)
      have hpk : (posRank P g p : ℤ) = (k : ℤ) := by simpa only [posRank, hpg] using hc
      have he := Int.ofNat.inj hpk
      exact ⟨p, ⟨hp, by rw [he]; exact ⟨hi', hj'⟩⟩, he⟩
  have hinj : Set.InjOn (posRank P g) (rankWindow P g i j : Set Point) :=
    (pos_inj hg).mono (rankWindow_subset P g i j)
  rw [← card_image_of_injOn hinj, himage, Nat.card_Ioc, Nat.add_sub_cancel_left]

theorem rankWindow_closed {P : Cloud} {g : Point → ℝ}
    (hg : AffCoord g) (i j : ℕ) : ClosedIn (rankWindow P g i j) P := by
  have hmono {x y : Point} (h : g x ≤ g y) : posRank P g x ≤ posRank P g y :=
    card_le_card fun _ hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans h⟩
  refine ⟨rankWindow_subset P g i j, ?_⟩
  intro x y z hx hy hz hseg
  obtain ⟨_, hxi, hxj⟩ := mem_rankWindow.mp hx
  obtain ⟨_, hyi, hyj⟩ := mem_rankWindow.mp hy
  have hbetween := coord_between hg hseg
  apply mem_rankWindow.mpr
  rcases le_total (g x) (g y) with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy] at hbetween
    exact ⟨hz, hxi.trans_le (hmono hbetween.1), (hmono hbetween.2).trans hyj⟩
  · rw [min_eq_right hyx, max_eq_left hyx] at hbetween
    exact ⟨hz, hyi.trans_le (hmono hbetween.1), (hmono hbetween.2).trans hxj⟩

theorem rankWindow_all (P : Cloud) (g : Point → ℝ) :
    rankWindow P g 0 P.card = P := by
  ext p
  simp only [mem_rankWindow]
  refine ⟨fun h => h.1, fun hp => ⟨hp, ?_, ?_⟩⟩
  · exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, le_rfl⟩⟩
  · exact card_le_card (filter_subset _ _)

private theorem inter_card_step {A D E : Cloud} (h : D ⊆ E)
    (hcard : E.card ≤ D.card + 1) : (E ∩ A).card ≤ (D ∩ A).card + 1 := by
  classical
  have hmono : D ∩ A ⊆ E ∩ A := by
    intro p hp
    obtain ⟨hD, hA⟩ := mem_inter.mp hp
    exact mem_inter.mpr ⟨h hD, hA⟩
  have hdiff : (E ∩ A) \ (D ∩ A) ⊆ E \ D := by
    intro p hp
    obtain ⟨hpEA, hpDA⟩ := mem_sdiff.mp hp
    obtain ⟨hpE, hpA⟩ := mem_inter.mp hpEA
    exact mem_sdiff.mpr ⟨hpE, fun hpD => hpDA (mem_inter.mpr ⟨hpD, hpA⟩)⟩
  have hbound := card_le_card hdiff
  rw [card_sdiff hmono, card_sdiff h] at hbound
  omega

private theorem extend_finite_window {P A : Cloud} {g : Point → ℝ}
    (hg : AffCoord g) (hinj : Set.InjOn g (P : Set Point)) (hA : A ⊆ P)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.card) {r : ℝ}
    (hstart : ((rankWindow P g i j ∩ A).card : ℝ) < r) (hend : r ≤ A.card) :
    ∃ T : Cloud, rankWindow P g i j ⊆ T ∧ ClosedIn T P ∧
      r ≤ ((T ∩ A).card : ℝ) ∧ ((T ∩ A).card : ℝ) ≤ r + 1 := by
  classical
  let W (t : ℕ) := rankWindow P g (i - t) (min (j + (t - i)) P.card)
  have hup (t : ℕ) : j ≤ min (j + (t - i)) P.card := le_min (Nat.le_add_right _ _) hj
  have hcard (t : ℕ) : (W t).card = min (j + (t - i)) P.card - (i - t) :=
    rankWindow_card hinj ((Nat.sub_le i t).trans (hij.trans (hup t))) (min_le_right _ _)
  have hmono (t : ℕ) : W t ⊆ W (t + 1) := rankWindow_mono
    (Nat.sub_le_sub_left (Nat.le_succ t) i)
    (min_le_min_right _ (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.le_succ t) i) j))
  have hstep (t : ℕ) : (W (t + 1) ∩ A).card ≤ (W t ∩ A).card + 1 := by
    apply inter_card_step (hmono t)
    rw [hcard (t + 1), hcard t]
    omega
  have hW₀ : W 0 = rankWindow P g i j := by simp [W, min_eq_left hj]
  have hW₁ : W (i + P.card) = P := by
    rw [show W (i + P.card) = rankWindow P g 0 P.card by
      dsimp only [W]
      rw [show i - (i + P.card) = 0 by omega, Nat.add_sub_cancel_left,
        min_eq_right (Nat.le_add_left _ _)], rankWindow_all]
  let test (t : ℕ) : Prop := r ≤ ((W t ∩ A).card : ℝ)
  have hex : ∃ t, test t := ⟨i + P.card, by
    dsimp only [test]
    rwa [hW₁, inter_eq_right.mpr hA]⟩
  let t := Nat.find hex
  have ht : test t := Nat.find_spec hex
  have htp : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he] at ht
    change r ≤ ((W 0 ∩ A).card : ℝ) at ht
    rw [hW₀] at ht
    exact (not_le_of_gt hstart) ht
  have hbefore : ((W (t - 1) ∩ A).card : ℝ) < r :=
    lt_of_not_ge (Nat.find_min hex (show t - 1 < t by omega))
  have hinc := hstep (t - 1)
  rw [show t - 1 + 1 = t by omega] at hinc
  have hinc' : ((W t ∩ A).card : ℝ) ≤ ((W (t - 1) ∩ A).card : ℝ) + 1 := by exact_mod_cast hinc
  exact ⟨W t, rankWindow_mono (Nat.sub_le i t) (hup t), rankWindow_closed hg _ _, ht,
    hinc'.trans (add_le_add_right hbefore.le _)⟩

/-- Expand an initially A-null rank window to capture arbitrarily small
positive limiting mass of A. The order of a finite window changes by one
rank at a time, so its first crossing has a uniformly bounded overshoot. -/
theorem extend_window {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {P A : Clouds} {g : Heights} (hp : BoundedSize U P)
    (hg : ∀ᶠ n in (U : Filter ℕ), AffCoord (g n) ∧ Set.InjOn (g n) (P n : Set Point))
    (hA : Subcloud U A P) (i j : ℕ → ℕ)
    (hij : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ (P n).card)
    (_hS : 0 < mass U (fun n => rankWindow (P n) (g n) (i n) (j n)))
    (hSA : mass U (fun n => rankWindow (P n) (g n) (i n) (j n) ∩ A n) = 0)
    (hAm : 0 < mass U A) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Clouds, Subcloud U (fun n => rankWindow (P n) (g n) (i n) (j n)) T ∧
      (∀ᶠ n in (U : Filter ℕ), ClosedIn (T n) (P n)) ∧
      0 < mass U (fun n => T n ∩ A n) ∧ mass U (fun n => T n ∩ A n) ≤ ε := by
  classical
  let S : Clouds := fun n => rankWindow (P n) (g n) (i n) (j n)
  let θ := min ε (mass U A) / 2
  have hmin := lt_min hε hAm
  have hθ : 0 < θ := half_pos hmin
  have hθε : θ < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hθA : θ < mass U A := (half_lt_self hmin).trans_le (min_le_right _ _)
  have hSsub : Subcloud U (fun n => S n ∩ A n) P := Eventually.of_forall fun n =>
    (inter_subset_left : S n ∩ A n ⊆ S n).trans (rankWindow_subset _ _ _ _)
  have hSAconv := mass_tendsto (hp.mono hSsub)
  change mass U (fun n => S n ∩ A n) = 0 at hSA
  rw [hSA] at hSAconv
  have hsmall : ∀ᶠ n in (U : Filter ℕ), (((S n ∩ A n).card : ℝ) / n) < θ :=
    hSAconv.eventually (gt_mem_nhds hθ)
  have hlarge : ∀ᶠ n in (U : Filter ℕ), θ < ((A n).card : ℝ) / n :=
    (mass_tendsto (hp.mono hA)).eventually (lt_mem_nhds hθA)
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hU
  let good (n : ℕ) (D : Cloud) : Prop := S n ⊆ D ∧ ClosedIn D (P n) ∧
    θ * n ≤ ((D ∩ A n).card : ℝ) ∧ ((D ∩ A n).card : ℝ) ≤ θ * n + 1
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ D, good n D := by
    filter_upwards [hg, hA, hij, hsmall, hlarge, hnpos] with n hgn hAn hijn hsn hln hnp
    have hnp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
    exact extend_finite_window hgn.1 hgn.2 hAn hijn.1 hijn.2
      ((div_lt_iff₀ hnp').mp hsn) ((lt_div_iff₀ hnp').mp hln).le
  let T : Clouds := fun n => Classical.epsilon (good n)
  have hgood : ∀ᶠ n in (U : Filter ℕ), good n (T n) :=
    hex.mono fun _ hn => Classical.epsilon_spec hn
  have hTsub : Subcloud U (fun n => T n ∩ A n) P := hgood.mono fun n hn =>
    (inter_subset_left : T n ∩ A n ⊆ T n).trans hn.2.1.sub
  have hlim := mass_tendsto (hp.mono hTsub)
  have hlow : θ ≤ mass U (fun n => T n ∩ A n) := by
    apply ge_of_tendsto hlim
    filter_upwards [hgood, hnpos] with n hn hnp
    exact (le_div_iff₀ (Nat.cast_pos.mpr hnp)).mpr hn.2.2.1
  have hgap := sub_pos.mpr hθε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε - θ))
  have hpad : ∀ᶠ n : ℕ in (U : Filter ℕ), 1 ≤ (ε - θ) * (n : ℝ) := by
    filter_upwards [(eventually_ge_atTop m).filter_mono hU] with n hn
    have hmle : (m : ℝ) ≤ n := by exact_mod_cast hn
    have hmul := (div_lt_iff₀ hgap).mp (hm.trans_le hmle)
    simpa only [mul_comm] using hmul.le
  have hhigh : mass U (fun n => T n ∩ A n) ≤ ε := by
    apply le_of_tendsto hlim
    filter_upwards [hgood, hnpos, hpad] with n hn hnp hpn
    apply (div_le_iff₀ (Nat.cast_pos.mpr hnp)).mpr
    exact hn.2.2.2.trans (by nlinarith only [hpn])
  exact ⟨T, hgood.mono (fun _ hn => hn.1), hgood.mono (fun _ hn => hn.2.1),
    hθ.trans_le hlow, hhigh⟩

end BLBC
