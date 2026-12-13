import BLBC.RankWindow
import BLBC.Untie
import BLBC.Mass

noncomputable section

open Filter Finset Topology

namespace BLBC

private def sliceSize (ρ : ℝ) (n : ℕ) : ℕ := ⌊ρ * (n : ℝ)⌋₊

private theorem slice_size_tendsto {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {ρ : ℝ} (hr : 0 < ρ) :
    Tendsto (fun n => (sliceSize ρ n : ℝ) / n) (U : Filter ℕ) (𝓝 ρ) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [(eventually_ge_atTop N).filter_mono hU, (eventually_gt_atTop (0 : ℕ)).filter_mono hU]
    with n hn hn₀
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hεn : 1 < ε * (n : ℝ) := by
    have h := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
    simpa only [mul_comm] using h
  have hfloor : (sliceSize ρ n : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
  have hceil : ρ * n < (sliceSize ρ n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlu : ρ - ε < (sliceSize ρ n : ℝ) / n :=
    (lt_div_iff₀ hpos).mpr (by linarith only [hceil, hεn])
  have huu : (sliceSize ρ n : ℝ) / n ≤ ρ := (div_le_iff₀ hpos).mpr hfloor
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlu], by linarith only [huu, he]⟩

/-- A lower slice of prescribed limiting mass, downward closed in the
strict order of the original affine height. -/
theorem low_slice {U : Ultrafilter ℕ} {P : Clouds} (hU : (U : Filter ℕ) ≤ atTop)
    (hp : BoundedSize U P) {f : Heights}
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) {ρ : ℝ} (hr : 0 < ρ)
    (hsmall : ρ < mass U P) :
    ∃ Q : Clouds, mass U Q = ρ ∧ ∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n) ∧
      ∀ q ∈ Q n, ∀ z ∈ P n, f n z < f n q → z ∈ Q n := by
  classical
  let Good (n : ℕ) (g : Point → ℝ) := AffCoord g ∧ Set.InjOn g (P n : Set Point) ∧
    ∀ p ∈ P n, ∀ q ∈ P n, f n p < f n q → g p < g q
  let g (n : ℕ) : Point → ℝ := Classical.epsilon (Good n)
  have hg : ∀ᶠ n in (U : Filter ℕ), Good n (g n) :=
    hf.mono (fun n hn => Classical.epsilon_spec (refine_order (P n) hn))
  let Q : Clouds := fun n => rankWindow (P n) (g n) 0 (sliceSize ρ n)
  have hnear : ∀ᶠ n in (U : Filter ℕ), ρ < ((P n).card : ℝ) / n :=
    (mass_tendsto hp).eventually (Ioi_mem_nhds hsmall)
  have hsize : ∀ᶠ n in (U : Filter ℕ), sliceSize ρ n ≤ (P n).card := by
    filter_upwards [hnear, (eventually_gt_atTop (0 : ℕ)).filter_mono hU] with n h hn
    have hfloor : (sliceSize ρ n : ℝ) ≤ ρ * n := Nat.floor_le (by positivity)
    exact_mod_cast hfloor.trans ((lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp h).le
  have hcard : ∀ᶠ n in (U : Filter ℕ), (Q n).card = sliceSize ρ n := by
    filter_upwards [hg, hsize] with n hgn hn
    simpa only [Q, Nat.sub_zero] using rankWindow_card hgn.2.1 (Nat.zero_le _) hn
  have hlim : Tendsto (fun n => ((Q n).card : ℝ) / n) (U : Filter ℕ) (𝓝 ρ) :=
    (slice_size_tendsto hU hr).congr' (hcard.mono (fun n hn => by
      change (sliceSize ρ n : ℝ) / n = ((Q n).card : ℝ) / n
      rw [hn]))
  refine ⟨Q, hlim.limUnder_eq, ?_⟩
  filter_upwards [hg] with n hgn
  refine ⟨rankWindow_closed hgn.1 _ _, ?_⟩
  intro q hq z hz hlt
  obtain ⟨hqP, _, hqr⟩ := mem_rankWindow.mp hq
  exact mem_rankWindow.mpr ⟨hz, card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, le_rfl⟩⟩,
    (pos_strict hz hqP (hgn.2.2 z hz q hqP hlt)).le.trans hqr⟩

/-- An upper slice of prescribed limiting mass, upward closed in the
strict order of the original affine height. -/
theorem high_slice {U : Ultrafilter ℕ} {P : Clouds} (hU : (U : Filter ℕ) ≤ atTop)
    (hp : BoundedSize U P) {f : Heights}
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) {ρ : ℝ} (hr : 0 < ρ)
    (hsmall : ρ < mass U P) :
    ∃ Q : Clouds, mass U Q = ρ ∧ ∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n) ∧
      ∀ q ∈ Q n, ∀ z ∈ P n, f n q < f n z → z ∈ Q n := by
  have hf' : ∀ᶠ n in (U : Filter ℕ), AffCoord (fun p => -f n p) := by
    filter_upwards [hf] with n hn
    intro p q a b hab
    simp only [hn p q a b hab]
    ring
  obtain ⟨Q, hQ, hlow⟩ := low_slice (f := fun n p => -f n p) hU hp hf' hr hsmall
  exact ⟨Q, hQ, hlow.mono (fun _ h => ⟨h.1, fun q hq z hz hlt => h.2 q hq z hz (neg_lt_neg hlt)⟩)⟩

end BLBC

