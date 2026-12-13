import BLBC.AboveSlice

namespace BLBC
open Filter Topology

private theorem abs_coord_between {X : Point → ℝ} (hX : AffCoord X)
    {p q z : Point} (hseg : z ∈ openSegment ℝ p q) {u r : ℝ}
    (hp : |X p - u| ≤ r) (hq : |X q - u| ≤ r) : |X z - u| ≤ r := by
  obtain ⟨hl, hr⟩ := coord_between hX hseg
  obtain ⟨hpL, hpR⟩ := abs_le.mp hp
  obtain ⟨hqL, hqR⟩ := abs_le.mp hq
  have hlow : u - r ≤ min (X p) (X q) := le_min (by linarith only [hpL]) (by linarith only [hqL])
  have hhigh : max (X p) (X q) ≤ u + r := max_le (by linarith only [hpR]) (by linarith only [hqR])
  exact abs_le.mpr ⟨by linarith only [hlow.trans hl], by linarith only [hr.trans hhigh]⟩

/-- A large cloud clustering in two coordinates admits a closed top slice
near that corner. Points higher than the slice in its first coordinate
are either in a small exceptional cloud or separated from the corner. -/
theorem corner {U : Ultrafilter ℕ} {P I : Clouds} {X Y : Heights} {u v : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n))
    (hi : Subcloud U I P) (hil : Large U I) (hu : Clusters U I X u) (hv : Clusters U I Y v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (Q S : Clouds) (δ : ℝ), 0 < δ ∧ 0 < mass U Q ∧ mass U S ≤ ε ∧
      Clusters U Q X u ∧ Clusters U Q Y v ∧
      ∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n) ∧ S n ⊆ P n ∧
        ∀ q ∈ Q n, ∀ z ∈ P n, X n q < X n z → z ∈ S n ∨ δ ≤ max |X n z - u| |Y n z - v| := by
  classical
  let dist (n : ℕ) (p : Point) := max |X n p - u| |Y n p - v|
  have hdist (n : ℕ) (p : Point) : |dist n p| = dist n p :=
    abs_of_nonneg ((abs_nonneg _).trans (le_max_left _ _))
  have hIcl : Clusters U I dist 0 := by
    intro r hr
    filter_upwards [hu r hr, hv r hr] with n hun hvn p hp'
    simpa only [sub_zero, hdist] using max_le (hun p hp') (hvn p hp')
  obtain ⟨d, hd, hdpos, hno⟩ := saturated hU hp dist
  let T : Clouds := fun n => (P n).filter (fun p => dist n p ≤ d n)
  let O : Clouds := fun n => (P n).filter (fun p => d n < |dist n p|)
  have hTP : Subcloud U T P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hOP : Subcloud U O P := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hbT := hp.mono hTP
  have hbO := hp.mono hOP
  have hTclosed : ∀ᶠ n in (U : Filter ℕ), ClosedIn (T n) (P n) := by
    filter_upwards [hx] with n hxn
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro p q z hpT hqT hz hseg
    obtain ⟨hpX, hpY⟩ := max_le_iff.mp (Finset.mem_filter.mp hpT).2
    obtain ⟨hqX, hqY⟩ := max_le_iff.mp (Finset.mem_filter.mp hqT).2
    exact Finset.mem_filter.mpr ⟨hz, max_le (abs_coord_between hxn.1 hseg hpX hqX)
      (abs_coord_between hxn.2 hseg hpY hqY)⟩
  let W : Clouds := fun n => I n ∩ T n
  let C : Clouds := fun n => I n \ W n
  have hWI : Subcloud U W I := Eventually.of_forall (fun _ => Finset.inter_subset_left)
  have hWT : Subcloud U W T := Eventually.of_forall (fun _ => Finset.inter_subset_right)
  have hCI : Subcloud U C I := Eventually.of_forall (fun _ => Finset.sdiff_subset)
  have hCO : Subcloud U C O := by
    filter_upwards [hi] with n hn p hp'
    obtain ⟨hpI, hpW⟩ := Finset.mem_sdiff.mp hp'
    have hnot : ¬ dist n p ≤ d n := fun h => hpW (Finset.mem_inter.mpr
      ⟨hpI, Finset.mem_filter.mpr ⟨hn hpI, h⟩⟩)
    exact Finset.mem_filter.mpr ⟨hn hpI, by simpa only [hdist] using lt_of_not_ge hnot⟩
  have hbC := hbO.mono hCO
  have hCzero : mass U C = 0 := by
    apply le_antisymm _ (mass_nonneg hbC)
    by_contra! hmass
    apply hno
    refine ⟨C, (mass_pos_iff hU hbC).mp hmass, hCO, ?_⟩
    intro r hr
    filter_upwards [hIcl r hr, hCI] with n hn hsub p hpC using hn p (hsub hpC)
  have hbI := hp.mono hi
  have hWmass : mass U W = mass U I := by
    have hdiff := mass_sdiff hbI hWI
    change mass U C = mass U I - mass U W at hdiff
    linarith only [hCzero, hdiff]
  have hTpos : 0 < mass U T := by
    have hWpos : 0 < mass U W := by rw [hWmass]; exact (mass_pos_iff hU hbI).mpr hil
    exact hWpos.trans_le (mass_mono hWT hbT)
  have he₂ : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hnear⟩ := small_zero_band hU hbO hno he₂
  let J : Clouds := fun n => (O n).filter (fun p => |dist n p| ≤ δ)
  have hJP : Subcloud U J P :=
    (show Subcloud U J O from Eventually.of_forall (fun _ => Finset.filter_subset _ _)).trans hOP
  let ρ := min (ε / 2) (mass U T / 2)
  have hρ : 0 < ρ := lt_min he₂ (by positivity)
  have hρlt : ρ < mass U T := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨Q, hQmass, hQ⟩ := high_slice hU hbT (hf := hx.mono (fun _ h => h.1)) hρ hρlt
  have hQT : Subcloud U Q T := hQ.mono (fun _ hn => hn.1.sub)
  have hQP := hQT.trans hTP
  let S : Clouds := fun n => Q n ∪ J n
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (Q n) (J n) := by
    filter_upwards [hQT] with n hn
    apply Finset.disjoint_left.mpr
    intro p hpQ hpJ
    have hpT := (Finset.mem_filter.mp (hn hpQ)).2
    have hpO := (Finset.mem_filter.mp (Finset.mem_filter.mp hpJ).1).2
    rw [hdist] at hpO
    exact (not_lt_of_ge hpT) hpO
  have hSmass : mass U S ≤ ε := by
    change mass U (fun n => Q n ∪ J n) ≤ ε
    rw [mass_add (hp.mono hQP) (hp.mono hJP) hdis, hQmass]
    have hρbound : ρ ≤ ε / 2 := min_le_left _ _
    change mass U J ≤ ε / 2 at hnear
    linarith only [hρbound, hnear]
  have hcl {g : Heights} {a : ℝ} (h : ∀ n p, |g n p - a| ≤ dist n p) : Clusters U Q g a := by
    intro r hr
    filter_upwards [hQT, hd.eventually_lt_const hr] with n hn hdn p hpQ
    exact (h n p).trans ((Finset.mem_filter.mp (hn hpQ)).2.trans hdn.le)
  refine ⟨Q, S, δ, hδ, hQmass ▸ hρ, hSmass, hcl (fun _ _ => le_max_left _ _),
    hcl (fun _ _ => le_max_right _ _), ?_⟩
  filter_upwards [hTclosed, hQ, hJP] with n hTn hQn hJn
  have hQclosed := hQn.1.trans hTn
  refine ⟨hQclosed, Finset.union_subset hQclosed.sub hJn, ?_⟩
  intro q hq z hz hlt
  by_cases hzT : dist n z ≤ d n
  · exact Or.inl (Finset.mem_union_left _ (hQn.2 q hq z (Finset.mem_filter.mpr ⟨hz, hzT⟩) hlt))
  · by_cases hzδ : δ ≤ dist n z
    · exact Or.inr hzδ
    · have hzO : z ∈ O n := Finset.mem_filter.mpr ⟨hz, by simpa only [hdist] using lt_of_not_ge hzT⟩
      have hzJ : z ∈ J n := Finset.mem_filter.mpr ⟨hzO, by rw [hdist]; exact (lt_of_not_ge hzδ).le⟩
      exact Or.inl (Finset.mem_union_right _ hzJ)

end BLBC
