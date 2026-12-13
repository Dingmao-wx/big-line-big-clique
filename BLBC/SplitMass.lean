import BLBC.Mass

namespace BLBC
open Filter Topology

theorem mass_sdiff {U : Ultrafilter ℕ} {A B : Clouds}
    (hb : BoundedSize U A) (h : Subcloud U B A) :
    mass U (fun n => A n \ B n) = mass U A - mass U B := by
  classical
  let C : Clouds := fun n => A n \ B n
  have hCA : Subcloud U C A := Eventually.of_forall (fun _ => Finset.sdiff_subset)
  have he : (fun n => C n ∪ B n) =ᶠ[(U : Filter ℕ)] A := h.mono
    (fun _ hn => Finset.sdiff_union_of_subset hn)
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (C n) (B n) :=
    Eventually.of_forall (fun _ => Finset.sdiff_disjoint)
  have hadd := mass_add (hb.mono hCA) (hb.mono h) hdis
  have heq := mass_congr hb he
  linarith only [hadd, heq]

theorem no_cluster_subcloud {U : Ultrafilter ℕ} {A B : Clouds} {f : Heights}
    (h : ¬ HasCluster U A f) (hs : Subcloud U B A) : ¬ HasCluster U B f := by
  rintro ⟨C, hCL, hCB, x, hx⟩
  exact h ⟨C, hCL, hCB.trans hs, x, hx⟩

private theorem large_union_cases {U : Ultrafilter ℕ} {A B : Clouds}
    (h : Large U (fun n => A n ∪ B n)) : Large U A ∨ Large U B := by
  classical
  obtain ⟨c, hc⟩ := h
  have hboth : ∀ᶠ n in (U : Filter ℕ), n ≤ (2 * c) * (A n).card ∨ n ≤ (2 * c) * (B n).card := by
    filter_upwards [hc] with n hn
    have htotal := hn.trans (Nat.mul_le_mul_left _ (Finset.card_union_le (A n) (B n)))
    by_cases hAB : (A n).card ≤ (B n).card
    · right
      calc
        _ ≤ c * ((A n).card + (B n).card) := htotal
        _ ≤ c * (2 * (B n).card) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    · left
      calc
        _ ≤ c * ((A n).card + (B n).card) := htotal
        _ ≤ c * (2 * (A n).card) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  exact (Ultrafilter.eventually_or.mp hboth).imp (fun hA => ⟨2 * c, hA⟩) (fun hB => ⟨2 * c, hB⟩)

theorem no_cluster_union {U : Ultrafilter ℕ} {A B : Clouds} {f : Heights}
    (hA : ¬ HasCluster U A f) (hB : ¬ HasCluster U B f) :
    ¬ HasCluster U (fun n => A n ∪ B n) f := by
  classical
  rintro ⟨C, hCL, hC, x, hx⟩
  let D : Clouds := fun n => C n ∩ A n
  let E : Clouds := fun n => C n ∩ B n
  have hsub : Subcloud U C (fun n => D n ∪ E n) := by
    filter_upwards [hC] with n hn p hp
    rcases Finset.mem_union.mp (hn hp) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, h⟩)
  have hrestrict (F : Clouds) (hFC : ∀ n, F n ⊆ C n) : Clusters U F f x :=
    fun ε hε => (hx ε hε).mono (fun n hn p hp => hn p (hFC n hp))
  rcases large_union_cases (hCL.mono hsub) with hDL | hEL
  · exact hA ⟨D, hDL, Eventually.of_forall (fun _ => Finset.inter_subset_right),
      x, hrestrict D (fun _ => Finset.inter_subset_left)⟩
  · exact hB ⟨E, hEL, Eventually.of_forall (fun _ => Finset.inter_subset_right),
      x, hrestrict E (fun _ => Finset.inter_subset_left)⟩

private theorem no_cluster_empty {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (f : Heights) :
    ¬ HasCluster U (fun _ => ∅) f := by
  rintro ⟨C, ⟨c, hc⟩, hC, _, _⟩
  have hpos : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := (eventually_ge_atTop 1).filter_mono hU
  have hfalse : ∀ᶠ n : ℕ in (U : Filter ℕ), False := by
    filter_upwards [hc, hC, hpos] with n hn hsub hnpos
    have hzero := Finset.card_le_card hsub
    simp only [Finset.card_empty, Nat.le_zero] at hzero
    rw [hzero, Nat.mul_zero] at hn
    omega
  exact hfalse.exists.choose_spec

theorem no_cluster_biUnion {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {ι : Type*} (S : Finset ι) (A : ι → Clouds) (f : Heights)
    (h : ∀ i ∈ S, ¬ HasCluster U (A i) f) :
    ¬ HasCluster U (fun n => S.biUnion (fun i => A i n)) f := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.biUnion_empty] using no_cluster_empty hU f
  | @insert i S hi ih =>
    simp only [Finset.biUnion_insert]
    exact no_cluster_union (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem small_inverse {v : ℝ} (hv : 0 < v) : ∃ j : ℕ, 1 / ((j : ℝ) + 1) < v := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / v)
  have hmul := (div_lt_iff₀ hv).mp hj
  exact ⟨j, (div_lt_iff₀ (by positivity)).mpr (by linarith only [hmul, hv])⟩

/-- Split a bounded-size cloud into a subcloud with no cluster and a
complement in which every large subcloud has a cluster. -/
theorem split_mass {U : Ultrafilter ℕ} {P : Clouds} (hU : (U : Filter ℕ) ≤ atTop)
    (hb : BoundedSize U P) (f : Heights) :
    ∃ D : Clouds, Subcloud U D P ∧ ¬ HasCluster U D f ∧
      ∀ E : Clouds, Large U E → Subcloud U E (fun n => P n \ D n) → HasCluster U E f := by
  classical
  let Good (D : Clouds) := Subcloud U D P ∧ ¬ HasCluster U D f
  let values : Set ℝ := {r | ∃ D : Clouds, Good D ∧ r = mass U D}
  have hne : values.Nonempty := ⟨mass U (fun _ => ∅), fun _ => ∅,
    ⟨Eventually.of_forall (fun _ => Finset.empty_subset _), no_cluster_empty hU f⟩, rfl⟩
  have hvbound : BddAbove values := by
    refine ⟨mass U P, ?_⟩
    rintro r ⟨D, hD, rfl⟩
    exact mass_mono hD.1 hb
  let σ := sSup values
  have hnear (j : ℕ) : ∃ D : Clouds, Good D ∧ σ - 1 / ((j : ℝ) + 1) < mass U D := by
    have hlt : σ - 1 / ((j : ℝ) + 1) < σ := sub_lt_self _ (by positivity)
    obtain ⟨r, ⟨D, hD, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨D, hD, hr⟩
  choose E hE hEnear using hnear
  let F (j : ℕ) : Clouds := fun n => (Finset.range (j + 1)).biUnion (fun i => E i n)
  have hF (j : ℕ) : Good (F j) := by
    refine ⟨?_, no_cluster_biUnion hU _ E f (fun i _ => (hE i).2)⟩
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ Finset.range (j + 1), E i n ⊆ P n :=
      (eventually_all_finset _).mpr (fun i _ => (hE i).1)
    exact hall.mono (fun _ hn => Finset.biUnion_subset.mpr hn)
  have hFE (j : ℕ) : Subcloud U (E j) (F j) := Eventually.of_forall (fun _ p hp =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self _), hp⟩)
  have hFnear (j : ℕ) : σ - 1 / ((j : ℝ) + 1) < mass U (F j) :=
    (hEnear j).trans_le (mass_mono (hFE j) (hb.mono (hF j).1))
  have htest (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), F j n ⊆ P n ∧
      ((F j n).card : ℝ) / n ≤ σ + 1 / ((j : ℝ) + 1) := by
    have hcap : mass U (F j) ≤ σ := le_csSup hvbound ⟨F j, hF j, rfl⟩
    have hlt := hcap.trans_lt (lt_add_of_pos_right σ (by positivity : 0 < 1 / ((j : ℝ) + 1)))
    have hratio := (mass_tendsto (hb.mono (hF j).1)).eventually_lt_const hlt
    filter_upwards [(hF j).1, hratio] with n hn hratio using ⟨hn, hratio.le⟩
  obtain ⟨s, hs, hdiag⟩ := slow_index hU htest
  let D : Clouds := fun n => F (s n) n
  have hDP : Subcloud U D P := hdiag.mono (fun _ hn => hn.1)
  have hbD := hb.mono hDP
  have hFD (j : ℕ) : Subcloud U (F j) D := by
    filter_upwards [tendsto_atTop.mp hs j] with n hn
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ hn))
  have hDle : mass U D ≤ σ := by
    by_contra! hlt
    obtain ⟨j, hj⟩ := small_inverse (sub_pos.mpr hlt)
    have hratio : ∀ᶠ n in (U : Filter ℕ), ((D n).card : ℝ) / n ≤ σ + 1 / ((j : ℝ) + 1) := by
      filter_upwards [hdiag, tendsto_atTop.mp hs j] with n hn hsn
      have hden : (j : ℝ) + 1 ≤ (s n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hsn
      exact hn.2.trans (add_le_add_left (one_div_le_one_div_of_le (by positivity) hden) _)
    have hbound := le_of_tendsto (mass_tendsto hbD) hratio
    linarith only [hbound, hj]
  have hDeq : mass U D = σ := by
    apply le_antisymm hDle
    by_contra! hlt
    obtain ⟨j, hj⟩ := small_inverse (sub_pos.mpr hlt)
    have hcap := mass_mono (hFD j) hbD
    linarith only [hj, hcap, hFnear j]
  have hDno : ¬ HasCluster U D f := by
    rintro ⟨Z, hZL, hZD, x, hZcl⟩
    have hbZ := hbD.mono hZD
    have hZpos := (mass_pos_iff hU hbZ).mpr hZL
    obtain ⟨j, hj⟩ := small_inverse hZpos
    let W : Clouds := fun n => Z n ∩ F j n
    have hWZ : Subcloud U W Z := Eventually.of_forall (fun _ => Finset.inter_subset_left)
    have hWF : Subcloud U W (F j) := Eventually.of_forall (fun _ => Finset.inter_subset_right)
    have hdiff : Subcloud U (fun n => Z n \ W n) (fun n => D n \ F j n) := by
      filter_upwards [hZD] with n hn p hp
      obtain ⟨hpZ, hpW⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sdiff.mpr ⟨hn hpZ, fun hpF => hpW (Finset.mem_inter.mpr ⟨hpZ, hpF⟩)⟩
    have hbDiff : BoundedSize U (fun n => D n \ F j n) := hbD.mono
      (Eventually.of_forall (fun _ => Finset.sdiff_subset))
    have hdiffMass := mass_mono hdiff hbDiff
    rw [mass_sdiff hbZ hWZ, mass_sdiff hbD (hFD j), hDeq] at hdiffMass
    have hWpos : 0 < mass U W := by linarith only [hdiffMass, hj, hFnear j]
    have hWL := (mass_pos_iff hU (hbZ.mono hWZ)).mp hWpos
    apply (hF j).2
    refine ⟨W, hWL, hWF, x, ?_⟩
    intro ε hε
    filter_upwards [hZcl ε hε, hWZ] with n hn hsub p hp using hn p (hsub hp)
  refine ⟨D, hDP, hDno, ?_⟩
  intro Z hZL hZsub
  by_contra hZno
  have hZP : Subcloud U Z P := hZsub.trans (Eventually.of_forall (fun _ => Finset.sdiff_subset))
  have hDZ : Subcloud U (fun n => D n ∪ Z n) P := by
    filter_upwards [hDP, hZP] with n hDn hZn using Finset.union_subset hDn hZn
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (D n) (Z n) := by
    filter_upwards [hZsub] with n hn
    exact Finset.disjoint_left.mpr (fun _ hp hq => (Finset.mem_sdiff.mp (hn hq)).2 hp)
  have hcap : mass U (fun n => D n ∪ Z n) ≤ σ :=
    le_csSup hvbound ⟨_, ⟨hDZ, no_cluster_union hDno hZno⟩, rfl⟩
  have hbZ := hb.mono hZP
  have hZpos := (mass_pos_iff hU hbZ).mpr hZL
  rw [mass_add hbD hbZ hdis, hDeq] at hcap
  linarith only [hcap, hZpos]

end BLBC
