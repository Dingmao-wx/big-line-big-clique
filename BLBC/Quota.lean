import BLBC.FitThree
import BLBC.Mass

namespace BLBC
open Filter Topology

def ThinTail (U : Ultrafilter ℕ) (A : Clouds) (f : Heights) (ε : ℝ) : Prop :=
  mass U (fun n => (A n).filter (fun p => 1 < |f n p|)) ≤ ε * mass U A

def CloseBand (U : Ultrafilter ℕ) (A : Clouds) (f : Heights) (ε s t : ℝ) : Prop :=
  (1 - ε) * mass U A < mass U (fun n => (A n).filter (fun p => |f n p - s * p.1 - t| < 1 / 4))

private noncomputable def quota (ε : ℝ) (P : Cloud) : ℕ := ⌈(1 - ε) * (P.card : ℝ)⌉₊

private theorem quota_bounds {U : Ultrafilter ℕ} {A : Clouds} {ε : ℝ} {l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (he : 0 < ε) (he' : ε < 1 / 2)
    (hb : BoundedSize U A) (hp : 0 < mass U A) :
    ∀ᶠ n in (U : Filter ℕ), l ≤ quota ε (A n) ∧ quota ε (A n) ≤ (A n).card := by
  obtain ⟨c, hc⟩ := (mass_pos_iff hU hb).mp hp
  have hindex : ∀ᶠ n in (U : Filter ℕ), (c + 1) * (2 * l) ≤ n :=
    (eventually_ge_atTop _).filter_mono hU
  filter_upwards [hc, hindex] with n hn hindexn
  have hcard : 2 * l ≤ (A n).card := by
    have hmul := hindexn.trans (hn.trans (Nat.mul_le_mul_right (A n).card (Nat.le_succ c)))
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos c)
  have hcard' : (2 : ℝ) * (l : ℝ) ≤ ((A n).card : ℝ) := by exact_mod_cast hcard
  have hhalf : (l : ℝ) ≤ (1 / 2 : ℝ) * ((A n).card : ℝ) := by linarith
  have hlow : (l : ℝ) ≤ (1 - ε) * ((A n).card : ℝ) := hhalf.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  refine ⟨Nat.cast_le.mp (hlow.trans (Nat.le_ceil _)), Nat.ceil_le.mpr ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (show 1 - ε ≤ 1 by linarith) (Nat.cast_nonneg ((A n).card))

private theorem thin_tail_of_quota {U : Ultrafilter ℕ} {A : Clouds} {f : Heights} {ε : ℝ}
    (hb : BoundedSize U A)
    (h : ∀ᶠ n in (U : Filter ℕ), quota ε (A n) ≤ ((A n).filter (fun p => |f n p| ≤ 1)).card) :
    ThinTail U A f ε := by
  let tail : Clouds := fun n => (A n).filter (fun p => 1 < |f n p|)
  have htail : Subcloud U tail A := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  unfold ThinTail
  apply le_of_tendsto_of_tendsto (mass_tendsto (hb.mono htail)) ((mass_tendsto hb).const_mul ε)
  filter_upwards [h] with n hn
  have hparts := Finset.filter_card_add_filter_neg_card_eq_card (s := A n) (fun p => |f n p| ≤ 1)
  simp only [not_le] at hparts
  have hparts' : (((A n).filter (fun p => |f n p| ≤ 1)).card : ℝ) + (tail n).card = (A n).card := by
    dsimp only [tail]
    exact_mod_cast hparts
  have hcore : (1 - ε) * ((A n).card : ℝ) ≤ (((A n).filter (fun p => |f n p| ≤ 1)).card : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  change ((tail n).card : ℝ) / n ≤ ε * (((A n).card : ℝ) / n)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hparts', hcore]) (Nat.cast_nonneg _)

private theorem close_band_quota {U : Ultrafilter ℕ} {A : Clouds} {f : Heights} {ε s t : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hb : BoundedSize U A) (h : CloseBand U A f ε s t) :
    ∀ᶠ n in (U : Filter ℕ), quota ε (A n) ≤
      ((A n).filter (fun p => |f n p - s * p.1 - t| < 1 / 4)).card := by
  let band : Clouds := fun n => (A n).filter (fun p => |f n p - s * p.1 - t| < 1 / 4)
  have hband : Subcloud U band A := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hlt := ((mass_tendsto hb).const_mul (1 - ε)).eventually_lt (mass_tendsto (hb.mono hband)) h
  have hpos : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := (eventually_ge_atTop 1).filter_mono hU
  filter_upwards [hlt, hpos] with n hn hnpos
  change (1 - ε) * (((A n).card : ℝ) / n) < ((band n).card : ℝ) / n at hn
  rw [← mul_div_assoc] at hn
  apply Nat.ceil_le.mpr
  exact ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hnpos)).mp hn).le

/-- A fitted affine coordinate leaves only an `ε` fraction outside the unit
strip in each cloud. No quarter-width band can cover strictly more than
the complementary fraction of all three clouds. -/
theorem fit_quota {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds} {ε : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 4 ≤ l) (he : 0 < ε) (he' : ε < 1 / 2)
    (ha : BoundedSize U A) (hb : BoundedSize U B) (hc : BoundedSize U C)
    (hpa : 0 < mass U A) (hpb : 0 < mass U B) (hpc : 0 < mass U C)
    (hline : ∀ᶠ n in (U : Filter ℕ), ¬ BigLine (A n ∪ B n ∪ C n) l) :
    ∃ f : Heights, (∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) ∧
      ThinTail U A f ε ∧ ThinTail U B f ε ∧ ThinTail U C f ε ∧
      ∀ s t : ℝ, ¬ (CloseBand U A f ε s t ∧ CloseBand U B f ε s t ∧ CloseBand U C f ε s t) := by
  classical
  let Fits (n : ℕ) (g : Point → ℝ) : Prop :=
    AffCoord g ∧ quota ε (A n) ≤ ((A n).filter (fun p => |g p| ≤ 1)).card ∧
      quota ε (B n) ≤ ((B n).filter (fun p => |g p| ≤ 1)).card ∧
      quota ε (C n) ≤ ((C n).filter (fun p => |g p| ≤ 1)).card ∧
      ∀ s t : ℝ, ((A n).filter (fun p => |g p - s * p.1 - t| < 1 / 4)).card < quota ε (A n) ∨
        ((B n).filter (fun p => |g p - s * p.1 - t| < 1 / 4)).card < quota ε (B n) ∨
        ((C n).filter (fun p => |g p - s * p.1 - t| < 1 / 4)).card < quota ε (C n)
  have hfit : ∀ᶠ n in (U : Filter ℕ), ∃ g, Fits n g := by
    filter_upwards [hline, quota_bounds (l := l) hU he he' ha hpa, quota_bounds (l := l) hU he he' hb hpb,
      quota_bounds (l := l) hU he he' hc hpc] with n hln hAn hBn hCn
    obtain ⟨s, t, d, hd, hA, hB, hC, hquarter⟩ := fit_three hln hl hAn hBn hCn
    refine ⟨residual s t d, ?_, hA, hB, hC, hquarter⟩
    intro p q a b hab
    simp only [residual, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show a = 1 - b by linarith]
    ring
  let f (n : ℕ) : Point → ℝ := if h : ∃ g, Fits n g then Classical.choose h else fun _ => 0
  have hchosen : ∀ᶠ n in (U : Filter ℕ), Fits n (f n) := hfit.mono (fun _ hn => by
    simpa only [f, dif_pos hn] using Classical.choose_spec hn)
  refine ⟨f, hchosen.mono (fun _ h => h.1),
    thin_tail_of_quota ha (hchosen.mono (fun _ h => h.2.1)),
    thin_tail_of_quota hb (hchosen.mono (fun _ h => h.2.2.1)),
    thin_tail_of_quota hc (hchosen.mono (fun _ h => h.2.2.2.1)), ?_⟩
  intro s t hclose
  obtain ⟨hA, hB, hC⟩ := hclose
  have hfalse : ∀ᶠ n : ℕ in (U : Filter ℕ), False := by
    filter_upwards [hchosen, close_band_quota hU ha hA, close_band_quota hU hb hB,
      close_band_quota hU hc hC] with n hn hAn hBn hCn
    rcases hn.2.2.2.2 s t with h | h | h
    · exact (not_lt_of_ge hAn) h
    · exact (not_lt_of_ge hBn) h
    · exact (not_lt_of_ge hCn) h
  exact hfalse.exists.choose_spec

end BLBC
