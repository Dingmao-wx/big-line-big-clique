import BLBC.Vertical

namespace BLBC
open scoped BigOperators

private theorem fan_fst_aff : AffCoord (fun p : Point => p.1) := by
  intro x y a b _
  rfl

private theorem fan_snd_aff : AffCoord (fun p : Point => p.2) := by
  intro x y a b _
  rfl

/-- A bounded fan of separated blockers has uniformly many endpoints when
the ambient cloud size is comparable to the number of endpoints. -/
theorem fan_bound {m k l D : ℕ} {K d : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) (hl : 0 < l)
    (hd : 0 < d) (hD : 1 ≤ D) (hctrl : ∀ P : Cloud, Bad P k l → Controlled m K P) :
    ∃ H : ℕ, ∀ (P Q : Cloud) (u : Form) (p : Point), Bad P k l → u.a ≠ 0 →
      Set.InjOn u.ev (P : Set Point) → Q ⊆ P → P.card ≤ D * Q.card →
      (∀ q ∈ Q, ∃ z ∈ P, z ∈ openSegment ℝ p q ∧ d ≤ u.ev z - u.ev p ∧
        d ≤ u.ev q - u.ev z ∧ u.ev q - u.ev p ≤ 1) → Q.card ≤ H := by
  classical
  obtain ⟨H, hvert⟩ := vertical_bound hm hk (1 / d) d hd (D * l) (Nat.mul_pos hD hl)
  refine ⟨l * H, ?_⟩
  intro P Q u p hbad ha hinj hQP hdens hblock
  let cut := P.filter (fun z => u.ev p + d ≤ u.ev z)
  have hclosed : ClosedIn cut P := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro a b z ha' hb' hz hseg
    have haCut := (Finset.mem_filter.mp ha').2
    have hbCut := (Finset.mem_filter.mp hb').2
    exact Finset.mem_filter.mpr ⟨hz, (le_min haCut hbCut).trans (coord_between u.aff hseg).1⟩
  have hpositive : ∀ z ∈ cut, u.ev p < u.ev z := by
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    linarith
  have hQcut : Q ⊆ cut := by
    intro q hq
    obtain ⟨z, _, _, hz, hqz, _⟩ := hblock q hq
    exact Finset.mem_filter.mpr ⟨hQP hq, by linarith⟩
  let A := cut.image (fanMap u p)
  let E := Q.image (fanMap u p)
  let S := E.image Prod.fst
  have hEA : E ⊆ A := Finset.image_subset_image hQcut
  have hAbad : Bad A k l := fan_bad hl ha hpositive (hclosed.bad hbad)
  have hinjE : Set.InjOn (fanMap u p) (Q : Set Point) := by
    intro x hx y hy hxy
    have hh := congrArg Prod.snd hxy
    change 1 / (u.ev x - u.ev p) = 1 / (u.ev y - u.ev p) at hh
    exact hinj (hQP hx) (hQP hy) (by simpa only [one_div, inv_inj, sub_left_inj] using hh)
  have hEcard : E.card = Q.card := Finset.card_image_of_injOn hinjE
  have hfiber (t : ℝ) : (E.filter (fun q => q.1 = t)).card ≤ l := by
    apply le_of_lt
    by_contra! h
    apply hAbad.1
    refine ⟨1, 0, t, E.filter (fun q => q.1 = t), Or.inl one_ne_zero,
      (Finset.filter_subset _ _).trans hEA, h, ?_⟩
    intro q hq
    simpa using (Finset.mem_filter.mp hq).2
  have hQcard : Q.card ≤ l * S.card := calc
    _ = E.card := hEcard.symm
    _ = ∑ t ∈ S, (E.filter (fun q => q.1 = t)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hq => Finset.mem_image_of_mem _ hq)
    _ ≤ ∑ _t ∈ S, l := Finset.sum_le_sum (fun t _ => hfiber t)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
  have hAcard : A.card ≤ (D * l) * S.card := calc
    _ ≤ cut.card := Finset.card_image_le
    _ ≤ P.card := Finset.card_le_card hclosed.sub
    _ ≤ D * Q.card := hdens
    _ ≤ D * (l * S.card) := Nat.mul_le_mul_left _ hQcard
    _ = _ := by rw [Nat.mul_assoc]
  have hheight (z : Point) (hz : z ∈ A) : |z.2| ≤ 1 / d := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hq' : d ≤ u.ev q - u.ev p := by
      have h := (Finset.mem_filter.mp hq).2
      linarith
    change |1 / (u.ev q - u.ev p)| ≤ 1 / d
    rw [abs_of_pos (one_div_pos.mpr (hd.trans_le hq'))]
    exact one_div_le_one_div_of_le hd hq'
  have hinjA : Set.InjOn Prod.snd (A : Set Point) :=
    fan_second_inj (fun _ hx _ hy he => hinj (hclosed.sub hx) (hclosed.sub hy) he)
  have hpairs (t : ℝ) (ht : t ∈ S) : ∃ a ∈ A, ∃ b ∈ A,
      a.1 = t ∧ b.1 = t ∧ d ≤ b.2 - a.2 := by
    obtain ⟨w, hw, hwt⟩ := Finset.mem_image.mp ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨z, hz, hseg, hzp, hqz, hqp⟩ := hblock q hq
    have hzcut : z ∈ cut := Finset.mem_filter.mpr ⟨hz, by linarith⟩
    obtain ⟨hcol, hgap⟩ := fan_pair hd hzp hqz hqp hseg
    exact ⟨fanMap u p q, Finset.mem_image_of_mem _ (hQcut hq), fanMap u p z,
      Finset.mem_image_of_mem _ hzcut, hwt, hcol.trans hwt, hgap⟩
  have hS := hvert A Prod.fst Prod.snd S (hctrl A hAbad) fan_fst_aff fan_snd_aff hinjA hheight hAcard hpairs
  exact hQcard.trans (Nat.mul_le_mul_left _ hS)

end BLBC
