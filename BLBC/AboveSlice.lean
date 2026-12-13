import BLBC.Saturated
import BLBC.ExtremeSlice

namespace BLBC
open Filter Topology

/-- In the absence of a positive-mass zero cluster, a fixed neighborhood
of zero can be chosen with arbitrarily small mass. -/
theorem small_zero_band {U : Ultrafilter ℕ} {P : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (h : ¬ AtZero U P f)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ mass U (fun n => (P n).filter (fun p => |f n p| ≤ δ)) ≤ η := by
  by_contra! hlarge
  let radius (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let B (j : ℕ) : Clouds := fun n => (P n).filter (fun p => |f n p| ≤ radius j)
  have hBP (j : ℕ) : Subcloud U (B j) P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have htest (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), η / 2 ≤ ((B j n).card : ℝ) / n := by
    have hmass : η < mass U (B j) := hlarge (radius j) (by unfold radius; positivity)
    have hlt := (show η / 2 < η by linarith).trans hmass
    exact ((mass_tendsto (hp.mono (hBP j))).eventually (Ioi_mem_nhds hlt)).mono (fun _ hh => hh.le)
  obtain ⟨s, hs, hdiag⟩ := slow_index hU htest
  let C : Clouds := fun n => B (s n) n
  have hCP : Subcloud U C P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hbC := hp.mono hCP
  have hmass : η / 2 ≤ mass U C := ge_of_tendsto (mass_tendsto hbC) hdiag
  have hlargeC := (mass_pos_iff hU hbC).mp ((show 0 < η / 2 by positivity).trans_le hmass)
  have hrad : Tendsto (fun n => radius (s n)) (U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs
  apply h
  refine ⟨C, hlargeC, hCP, ?_⟩
  intro ε hε
  filter_upwards [hrad.eventually_lt_const hε] with n hn p hp'
  simpa only [sub_zero] using (Finset.mem_filter.mp hp').2.trans hn.le

/-- Choose a closed upper slice of positive mass with an intervening
positive-height region of arbitrarily small mass. -/
theorem above_slice {U : Ultrafilter ℕ} {P : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < mass U (fun n => (P n).filter (fun p => β ≤ f n p)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (d : ℕ → ℝ) (δ : ℝ) (Q S : Clouds),
      Tendsto d (U : Filter ℕ) (𝓝 0) ∧ (∀ n, 0 < d n) ∧ 0 < δ ∧
      (∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n) ∧ S n ⊆ P n ∧
        (∀ q ∈ Q n, δ ≤ f n q) ∧
        ∀ z ∈ P n, ∀ q ∈ Q n, d n < f n z → f n z < f n q → z ∈ S n) ∧
      0 < mass U Q ∧ mass U S ≤ ε := by
  classical
  obtain ⟨d, hd, hdpos, hout⟩ := saturated hU hp f
  let R : Clouds := fun n => (P n).filter (fun p => d n < f n p)
  have hRP : Subcloud U R P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hRabs : Subcloud U R (fun n => (P n).filter (fun p => d n < |f n p|)) := by
    apply Eventually.of_forall
    intro n p hpR
    obtain ⟨hpP, hpd⟩ := Finset.mem_filter.mp hpR
    exact Finset.mem_filter.mpr ⟨hpP, hpd.trans_le (le_abs_self _)⟩
  have hRno : ¬ AtZero U R f := by
    rintro ⟨A, haL, haR, haCl⟩
    exact hout ⟨A, haL, haR.trans hRabs, haCl⟩
  have he₂ : 0 < ε / 2 := by positivity
  obtain ⟨δ₀, hδ₀, hm₀⟩ := small_zero_band hU (hp.mono hRP) hRno he₂
  let δ := min δ₀ (β / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδβ : δ ≤ β := (min_le_right _ _).trans (by linarith)
  let L : Clouds := fun n => (P n).filter (fun p => d n < f n p ∧ f n p < δ)
  have hLP : Subcloud U L P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hLsub : Subcloud U L (fun n => (R n).filter (fun p => |f n p| ≤ δ₀)) := by
    apply Eventually.of_forall
    intro n p hpL
    obtain ⟨hpP, hpd, hpδ⟩ := Finset.mem_filter.mp hpL
    have hfpos := (hdpos n).trans hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpP, hpd⟩,
      by rw [abs_of_pos hfpos]; exact hpδ.le.trans (min_le_left _ _)⟩
  have hbRδ : BoundedSize U (fun n => (R n).filter (fun p => |f n p| ≤ δ₀)) :=
    (hp.mono hRP).mono (Eventually.of_forall (fun _ => Finset.filter_subset _ _))
  have hLmass : mass U L ≤ ε / 2 := (mass_mono hLsub hbRδ).trans hm₀
  let T : Clouds := fun n => (P n).filter (fun p => δ ≤ f n p)
  have hTP : Subcloud U T P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hTclosed : ∀ᶠ n in (U : Filter ℕ), ClosedIn (T n) (P n) := by
    filter_upwards [hf] with n hn
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro p q z hpT hqT hz hseg
    have hpδ := (Finset.mem_filter.mp hpT).2
    have hqδ := (Finset.mem_filter.mp hqT).2
    exact Finset.mem_filter.mpr ⟨hz, (le_min hpδ hqδ).trans (coord_between hn hseg).1⟩
  have hTpos : 0 < mass U T := hpos.trans_le <| mass_mono (hb := hp.mono hTP) <|
    Eventually.of_forall (fun _ _ h => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, hδβ.trans (Finset.mem_filter.mp h).2⟩)
  let ρ := min (ε / 2) (mass U T / 2)
  have hρ : 0 < ρ := lt_min he₂ (by positivity)
  have hρsmall : ρ < mass U T := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨Q, hQmass, hQ⟩ := low_slice hU (hp.mono hTP) hf hρ hρsmall
  let S : Clouds := fun n => L n ∪ Q n
  have hQsub : Subcloud U Q P := hQ.mono (fun _ hn => hn.1.sub.trans (Finset.filter_subset _ _))
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (L n) (Q n) := by
    filter_upwards [hQ] with n hn
    exact Finset.disjoint_left.mpr (fun _ hpL hpQ => (not_le_of_gt (Finset.mem_filter.mp hpL).2.2)
      (Finset.mem_filter.mp (hn.1.sub hpQ)).2)
  have hSmass : mass U S ≤ ε := by
    change mass U (fun n => L n ∪ Q n) ≤ ε
    rw [mass_add (hp.mono hLP) (hp.mono hQsub) hdis, hQmass]
    have hρbound : ρ ≤ ε / 2 := min_le_left _ _
    linarith only [hLmass, hρbound]
  refine ⟨d, δ, Q, S, hd, hdpos, hδ, ?_, hQmass ▸ hρ, hSmass⟩
  filter_upwards [hTclosed, hQ] with n hn hQn
  have hclosed : ClosedIn (Q n) (P n) := hQn.1.trans hn
  refine ⟨hclosed, Finset.union_subset (Finset.filter_subset _ _) hclosed.sub,
    fun _ hq => (Finset.mem_filter.mp (hQn.1.sub hq)).2, ?_⟩
  intro z hz q hq hdz hzq
  by_cases hzδ : f n z < δ
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hdz, hzδ⟩)
  · have hzT : z ∈ T n := Finset.mem_filter.mpr ⟨hz, le_of_not_gt hzδ⟩
    exact Finset.mem_union_right _ (hQn.2 q hq z hzT hzq)

end BLBC
