import BLBC.Sequence

noncomputable section

open Filter Finset

namespace BLBC

private theorem card_filter_cut (D : Finset ℕ) {p q : ℕ → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ i, p i → q i) :
    (D.filter p).card + (D.filter (fun i => ¬ p i ∧ q i)).card = (D.filter q).card := by
  let Q := D.filter q
  have hp : Q.filter p = D.filter p := by
    ext i
    simp only [Q, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hpq i h.2⟩, h.2⟩⟩
  have hnot : Q.filter (fun i => ¬ p i) = D.filter (fun i => ¬ p i ∧ q i) := by
    ext i
    simp only [Q, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [← hp, ← hnot]
  exact filter_card_add_filter_neg_card_eq_card (s := Q) p

private theorem right_tail_capture {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K)
    (M q : ℕ) :
    ∃ B : ℕ, ∃ R : ℝ, 1 ≤ R ∧ ∀ (D : Finset ℕ) (f : ℕ → ℝ) (u : ℤ → ℝ),
      Ranked D f u → Rank.WindowComparison u K m 1 D.card →
      m + 1 ≤ (D.filter (fun i => |f i| ≤ 1)).card →
      (D.filter (fun i => |f i| ≤ 1)).card ≤ M →
      m ≤ (D.filter (fun i => f i < -1)).card →
      B ≤ (D.filter (fun i => 1 < f i)).card →
      q ≤ (D.filter (fun i => 1 < f i ∧ f i ≤ R)).card := by
  let steps := M + q
  let B := (steps + 3) * m
  let C := ((steps : ℝ) + 1) * K ^ steps
  have hkn : 0 ≤ K := zero_le_one.trans hk
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let R := 1 + 2 * C
  have hR : 1 ≤ R := by dsimp [R]; linarith only [hC]
  refine ⟨B, R, hR, ?_⟩
  intro D f u hu hcomp hcentral hcenterCap hleft hright
  let Neg := D.filter (fun i => f i < -1)
  let Mid := D.filter (fun i => |f i| ≤ 1)
  let Through := D.filter (fun i => f i ≤ 1)
  let Pos := D.filter (fun i => 1 < f i)
  let lo : ℤ := (Neg.card : ℤ) + 1
  let h : ℤ := Through.card
  have hmidParts : Neg.card + Mid.card = Through.card := by
    simpa only [Neg, Mid, Through, not_lt, ← abs_le] using
      (card_filter_cut D (p := fun i => f i < -1) (q := fun i => f i ≤ 1)
        (fun _ hi => hi.le.trans (by norm_num)))
  have hparts : Through.card + Pos.card = D.card := by
    simpa only [Through, Pos, not_le] using
      filter_card_add_filter_neg_card_eq_card (s := D) (fun i => f i ≤ 1)
  change m + 1 ≤ Mid.card at hcentral
  change Mid.card ≤ M at hcenterCap
  change m ≤ Neg.card at hleft
  change B ≤ Pos.card at hright
  have hlo : 1 ≤ lo := by dsimp [lo]; omega
  have hbefore : 1 ≤ lo - (m : ℤ) := by dsimp [lo]; omega
  have hseed : lo + (m : ℤ) ≤ h := by dsimp [lo, h]; omega
  have hseedD : lo + (m : ℤ) ≤ (D.card : ℤ) := by dsimp [h] at hseed; omega
  have hlow : -1 ≤ u lo := by
    apply le_of_not_gt
    intro hbad
    have hcut := (hu.ltcut lo hlo (by omega) (-1)).mp hbad
    change lo ≤ (Neg.card : ℤ) at hcut
    dsimp [lo] at hcut
    omega
  have hhigh : u (lo + m) ≤ 1 := (hu.lecut _ (by omega) hseedD 1).mpr hseed
  have hstart : u lo ≤ 1 := (hu.mono (by omega)).trans hhigh
  have hseedspan : Rank.span u lo m ≤ 2 := by unfold Rank.span; linarith only [hlow, hhigh]
  have hmz : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℤ) ≤ m := hmz.trans' (by decide)
  have hfar : (steps : ℤ) * (m : ℤ) + 3 * (m : ℤ) ≤ (Pos.card : ℤ) := by
    have hc : ((steps : ℤ) + 3) * (m : ℤ) ≤ (Pos.card : ℤ) := by exact_mod_cast hright
    simpa only [add_mul] using hc
  have hmargin : lo + (steps : ℤ) * (m : ℤ) + 2 * (m : ℤ) ≤ (D.card : ℤ) := by
    dsimp [lo]
    omega
  have hgrid : ∀ j : ℕ, j < steps → Rank.ComparableAt u K (lo + (j : ℤ) * m) m := by
    intro j hj
    apply hcomp _ _ le_rfl
    · have hjm : 0 ≤ (j : ℤ) * (m : ℤ) := by positivity
      omega
    · have hjstep : (j : ℤ) + 1 ≤ (steps : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_right hjstep hm₀
      rw [add_mul, one_mul] at hmul
      omega
  have hspan : Rank.span u lo (((steps : ℤ) + 1) * m) ≤ C * 2 := calc
    _ ≤ C * Rank.span u lo m := by
      simpa only [C, mul_assoc] using (Rank.grid_upper_bounds hu.mono hk hm₀ hgrid).2
    _ ≤ _ := mul_le_mul_of_nonneg_left hseedspan hC
  have hstepReach : (steps : ℤ) ≤ ((steps : ℤ) + 1) * (m : ℤ) := calc
    _ ≤ ((steps : ℤ) + 1) * 1 := by omega
    _ ≤ _ := mul_le_mul_of_nonneg_left hmz (by positivity)
  have htarget : h + (q : ℤ) ≤ lo + (steps : ℤ) := by
    dsimp [h, lo, steps]
    omega
  have hend : u (h + (q : ℤ)) ≤ R := calc
    _ ≤ u (lo + ((steps : ℤ) + 1) * m) := hu.mono (htarget.trans (add_le_add_left hstepReach lo))
    _ = u lo + Rank.span u lo (((steps : ℤ) + 1) * m) := by unfold Rank.span; ring
    _ ≤ 1 + C * 2 := add_le_add hstart hspan
    _ = R := by dsimp [R]; ring
  have hEnough : h + (q : ℤ) ≤ (D.card : ℤ) := by
    have hq : (q : ℤ) ≤ (steps : ℤ) := by dsimp [steps]; omega
    have hsteps : (steps : ℤ) ≤ (steps : ℤ) * m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hmz (Int.natCast_nonneg steps)
    dsimp [h]
    omega
  have hcut := (hu.lecut _ (by omega) hEnough R).mp hend
  have hsplit := card_filter_cut D (p := fun i => f i ≤ 1) (q := fun i => f i ≤ R)
    (fun _ hi => hi.trans hR)
  simp only [not_le] at hsplit
  change Through.card + (D.filter (fun i => 1 < f i ∧ f i ≤ R)).card =
    (D.filter (fun i => f i ≤ R)).card at hsplit
  dsimp [h] at hcut
  omega

private theorem dot_aff (e : Point) : AffCoord (fun p => Cone.dot p e) := by
  intro p q a b _
  simp only [Cone.dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem rad_axis (d : Fin 4) (p : Point) :
    rad p = max |Cone.dot p (Cone.axis d 0)| |Cone.dot p (Cone.normal (Cone.axis d 0))| := by
  fin_cases d <;> simp [rad, Cone.axis, Cone.dot, Cone.normal, max_comm]

private theorem opposite_axis (d : Fin 4) (p : Point) :
    Cone.dot p (Cone.axis (d + 2) 0) = -Cone.dot p (Cone.axis d 0) ∧
    Cone.dot p (Cone.normal (Cone.axis (d + 2) 0)) =
      -Cone.dot p (Cone.normal (Cone.axis d 0)) := by
  fin_cases d <;> constructor <;> simp [Cone.axis, Cone.dot, Cone.normal]

/-- Every prescribed finite number of points in each strip tail is eventually
captured inside one fixed box. -/
theorem Sample.localTails {m M : ℕ} {K : ℝ} {N : ℕ → ℕ} {X : ℕ → Sites}
    (h : Sample m K M N X) (hm : 1 ≤ m) (hk : 1 ≤ K) : LocalTails N X := by
  intro d q
  obtain ⟨B, R, hR, hcapture⟩ := right_tail_capture hm hk M q
  refine ⟨R, ?_⟩
  filter_upwards [(h.tails (d + 2)).eventually (eventually_ge_atTop m),
    (h.tails d).eventually (eventually_ge_atTop B)] with n hleft hright
  let f (p : Point) := Cone.dot p (Cone.axis d 0)
  let g (p : Point) := Cone.dot p (Cone.normal (Cone.axis d 0))
  have hf : AffCoord f := dot_aff _
  have hg : AffCoord g := dot_aff _
  let W := {p | |g p| ≤ 1}
  have hW : Convex ℝ W := by
    intro p hp q hq a b ha hb hab
    change |g (a • p + b • q)| ≤ 1
    rw [hg _ _ _ _ hab]
    calc
      _ ≤ a * |g p| + b * |g q| := by
        simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * g p) (b * g q)
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
      _ = 1 := by simpa only [mul_one] using hab
  let D := (range (N n)).filter fun i => |g (X n i)| ≤ 1
  have hD (i : ℕ) : i ∈ D ↔ i < N n ∧ X n i ∈ W := by
    simp [D, W]
  obtain ⟨u, hu, hcomp⟩ := h.order n W hW D hD f hf
  have hmid : D.filter (fun i => |f (X n i)| ≤ 1) = unitIndices (N n) (X n) := by
    ext i
    simp only [D, unitIndices, mem_filter, rad_axis d (X n i), max_le_iff, f, g]
    tauto
  have hneg : D.filter (fun i => f (X n i) < -1) = tailIndices (N n) (X n) (d + 2) := by
    ext i
    simp only [D, tailIndices, mem_filter, f, g, (opposite_axis d (X n i)).1,
      (opposite_axis d (X n i)).2, abs_neg]
    constructor
    · rintro ⟨⟨hi, hv⟩, hl⟩
      exact ⟨hi, by linarith, hv⟩
    · rintro ⟨hi, hl, hv⟩
      exact ⟨⟨hi, hv⟩, by linarith⟩
  have hpos : D.filter (fun i => 1 < f (X n i)) = tailIndices (N n) (X n) d := by
    ext i
    simp only [D, tailIndices, mem_filter, f, g]
    tauto
  have hcaptured := hcapture D (fun i => f (X n i)) u hu hcomp
    (by rw [hmid]; exact (h.count n).1) (by rw [hmid]; exact (h.count n).2)
    (by rwa [hneg]) (by rwa [hpos])
  refine hcaptured.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hiD, hif, hiR⟩ := mem_filter.mp hi
  obtain ⟨hin, hig⟩ := mem_filter.mp hiD
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hin, hif, hig⟩, ?_⟩
  rw [rad_axis d (X n i), max_le_iff]
  exact ⟨by simpa only [f, abs_of_pos (zero_lt_one.trans hif)] using hiR, hig.trans hR⟩

end BLBC
