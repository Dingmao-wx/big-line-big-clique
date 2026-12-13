import BLBC.Mass

namespace BLBC
open Filter Topology

private theorem complement_mass {U : Ultrafilter ℕ} {A B : Clouds}
    (ha : BoundedSize U A) (h : Subcloud U B A) :
    mass U (fun n => A n \ B n) = mass U A - mass U B := by
  classical
  let C : Clouds := fun n => A n \ B n
  have hCA : Subcloud U C A := Eventually.of_forall (fun _ => Finset.sdiff_subset)
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (C n) (B n) :=
    Eventually.of_forall (fun _ => Finset.sdiff_disjoint)
  have he : (fun n => C n ∪ B n) =ᶠ[(U : Filter ℕ)] A :=
    h.mono (fun _ hn => Finset.sdiff_union_of_subset hn)
  have hadd := mass_add (ha.mono hCA) (ha.mono h) hdis
  have heq := mass_congr ha he
  linarith only [hadd, heq]

private theorem clusters_disjoint {U : Ultrafilter ℕ} {A B : Clouds} {f : Heights}
    {x y : ℝ} (hx : Clusters U A f x) (hy : Clusters U B f y) (hne : x ≠ y) :
    ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n) := by
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have he : 0 < |x - y| / 3 := by positivity
  filter_upwards [hx _ he, hy _ he] with n hxn hyn
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have htri := abs_sub_le x (f n p) y
  rw [abs_sub_comm x (f n p)] at htri
  linarith only [htri, hxn p hp, hyn p hq, hpos]

/-- A bounded-coordinate section of an atomic cloud is covered up to
arbitrarily small mass by finitely many clusters with distinct centers. -/
theorem cover_atoms {U : Ultrafilter ℕ} {A : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hb : BoundedSize U A) (ha : AtomicOn U A)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) (M η : ℝ) (hη : 0 < η) :
    ∃ (S : Finset ℝ) (D : ℝ → Clouds),
      (∀ x ∈ S, Subcloud U (D x) A ∧ Clusters U (D x) f x) ∧
      (∀ᶠ n in (U : Filter ℕ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (D x n) (D y n)) ∧
      mass U (fun n => ((A n).filter (fun p => |f n p| ≤ M)) \ S.biUnion (fun x => D x n)) ≤ η := by
  classical
  let E : Clouds := fun n => (A n).filter (fun p => |f n p| ≤ M)
  have hEA : Subcloud U E A := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hbE := hb.mono hEA
  let Good (b : ℝ × Clouds) : Prop := Subcloud U b.2 E ∧ Clusters U b.2 f b.1
  let cover (T : Finset (ℝ × Clouds)) : Clouds := fun n => T.biUnion (fun b => b.2 n)
  have hcover (T : Finset (ℝ × Clouds)) (hT : ∀ b ∈ T, Good b) : Subcloud U (cover T) E := by
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ b ∈ T, b.2 n ⊆ E n :=
      (eventually_all_finset _).mpr (fun b hb => (hT b hb).1)
    exact hall.mono (fun _ hn => Finset.biUnion_subset.mpr hn)
  let values : Set ℝ := {r | ∃ T : Finset (ℝ × Clouds), (∀ b ∈ T, Good b) ∧ r = mass U (cover T)}
  have hvne : values.Nonempty := ⟨mass U (cover ∅), ∅, by simp, rfl⟩
  have hvle : ∀ r ∈ values, r ≤ mass U E := by
    intro r hr
    obtain ⟨T, hT, rfl⟩ := hr
    exact mass_mono (hcover T hT) hbE
  have hvbound : BddAbove values := ⟨mass U E, hvle⟩
  let σ := sSup values
  have hσle : σ ≤ mass U E := csSup_le hvne hvle
  have hσ : σ = mass U E := by
    apply le_antisymm hσle
    by_contra! hlt
    let γ := mass U E - σ
    have hγ : 0 < γ := sub_pos.mpr hlt
    have happ (j : ℕ) : ∃ T : Finset (ℝ × Clouds), (∀ b ∈ T, Good b) ∧
        σ - 1 / ((j : ℝ) + 1) < mass U (cover T) := by
      have hlt' : σ - 1 / ((j : ℝ) + 1) < σ := sub_lt_self _ (by positivity)
      obtain ⟨r, hr, hnear⟩ := exists_lt_of_lt_csSup hvne hlt'
      obtain ⟨T, hT, rfl⟩ := hr
      exact ⟨T, hT, hnear⟩
    choose T hT hTnear using happ
    let cum (j : ℕ) := (Finset.range (j + 1)).biUnion T
    have hcum (j : ℕ) : ∀ b ∈ cum j, Good b := by
      intro b hb
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hb
      exact hT k b hk
    let rem (j : ℕ) : Clouds := fun n => E n \ cover (cum j) n
    have hremSub (j : ℕ) : Subcloud U (rem j) E :=
      Eventually.of_forall (fun _ => Finset.sdiff_subset)
    have hremMass (j : ℕ) : γ ≤ mass U (rem j) := by
      have hcap : mass U (cover (cum j)) ≤ σ := le_csSup hvbound ⟨cum j, hcum j, rfl⟩
      have hcomp := complement_mass hbE (hcover (cum j) (hcum j))
      change mass U (rem j) = _ at hcomp
      unfold γ
      linarith only [hcap, hcomp]
    have htest (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), γ / 2 ≤ ((rem j n).card : ℝ) / n := by
      have hlt' : γ / 2 < mass U (rem j) := (by linarith : γ / 2 < γ).trans_le (hremMass j)
      exact ((mass_tendsto (hbE.mono (hremSub j))).eventually (Ioi_mem_nhds hlt')).mono
        (fun _ hh => hh.le)
    obtain ⟨s, hs, hdiag⟩ := slow_index hU htest
    let C : Clouds := fun n => rem (s n) n
    have hCE : Subcloud U C E := Eventually.of_forall (fun _ => Finset.sdiff_subset)
    have hbC := hbE.mono hCE
    have hCmass : γ / 2 ≤ mass U C := ge_of_tendsto (mass_tendsto hbC) hdiag
    have hCL : Large U C := (mass_pos_iff hU hbC).mp (by linarith)
    have hCbounds : ∃ B : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ C n, |f n p| ≤ B :=
      ⟨M, hCE.mono (fun _ hsub p hp => (Finset.mem_filter.mp (hsub hp)).2)⟩
    obtain ⟨Z, hZL, hZC, x, hZcl⟩ := ha C hCL (hCE.trans hEA) f hf hCbounds
    have hZE := hZC.trans hCE
    have hbZ := hbE.mono hZE
    have hZpos := (mass_pos_iff hU hbZ).mpr hZL
    have hdis (j : ℕ) : ∀ᶠ n in (U : Filter ℕ), Disjoint (Z n) (cover (T j) n) := by
      filter_upwards [hZC, tendsto_atTop.mp hs j] with n hZn hsn
      apply Finset.disjoint_left.mpr
      intro p hp hp'
      have hsub : T j ⊆ cum (s n) := fun b hb =>
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hsn), hb⟩
      have hmem : p ∈ cover (cum (s n)) n := Finset.biUnion_subset_biUnion_of_subset_left _ hsub hp'
      exact (Finset.mem_sdiff.mp (hZn hp)).2 hmem
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / mass U Z)
    have hjmul : 1 < (j : ℝ) * mass U Z := (div_lt_iff₀ hZpos).mp hj
    have hj' : 1 / ((j : ℝ) + 1) < mass U Z :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith only [hjmul, hZpos])
    have hnew : ∀ b ∈ insert (x, Z) (T j), Good b := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨hZE, hZcl⟩
      · exact hT j b hb
    have hnewcap : mass U (cover (insert (x, Z) (T j))) ≤ σ :=
      le_csSup hvbound ⟨insert (x, Z) (T j), hnew, rfl⟩
    have heq : cover (insert (x, Z) (T j)) = (fun n => Z n ∪ cover (T j) n) := by
      funext n
      exact Finset.biUnion_insert
    rw [heq, mass_add hbZ (hbE.mono (hcover (T j) (hT j))) (hdis j)] at hnewcap
    linarith only [hnewcap, hTnear j, hj']
  obtain ⟨r, hr, hnear⟩ := exists_lt_of_lt_csSup hvne (show σ - η < σ by linarith)
  obtain ⟨T, hT, rfl⟩ := hr
  let S := T.image Prod.fst
  let D (x : ℝ) (n : ℕ) := (T.filter (fun b => b.1 = x)).biUnion (fun b => b.2 n)
  have hDsub (x : ℝ) : Subcloud U (D x) A := by
    filter_upwards [hcover T hT] with n hn p hp
    have hp' : p ∈ cover T n := Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.filter_subset _ _) hp
    exact (Finset.mem_filter.mp (hn hp')).1
  have hDcl (x : ℝ) : Clusters U (D x) f x := by
    intro ε hε
    have hAll : ∀ᶠ n in (U : Filter ℕ), ∀ b ∈ T.filter (fun b => b.1 = x),
        ∀ p ∈ b.2 n, |f n p - x| ≤ ε := by
      apply (eventually_all_finset _).mpr
      intro b hb
      obtain ⟨hbT, hbx⟩ := Finset.mem_filter.mp hb
      rw [← hbx]
      exact (hT b hbT).2 ε hε
    filter_upwards [hAll] with n hn p hp
    obtain ⟨b, hb, hbp⟩ := Finset.mem_biUnion.mp hp
    exact hn b hb p hbp
  have hpairs : ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (D x n) (D y n) := by
    apply (eventually_all_finset _).mpr
    intro x _
    apply (eventually_all_finset _).mpr
    intro y _
    by_cases hxy : x = y
    · exact Eventually.of_forall (fun _ hne => (hne hxy).elim)
    · exact (clusters_disjoint (hDcl x) (hDcl y) hxy).mono (fun _ hn _ => hn)
  have heCover (n : ℕ) : S.biUnion (fun x => D x n) = cover T n := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hp
      exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _) hx
    · intro hp
      obtain ⟨b, hb, hbp⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨b.1, Finset.mem_image_of_mem _ hb,
        Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩, hbp⟩⟩
  refine ⟨S, D, fun x _ => ⟨hDsub x, hDcl x⟩, hpairs, ?_⟩
  simp only [heCover]
  have hcomp := complement_mass hbE (hcover T hT)
  change mass U (fun n => E n \ cover T n) ≤ η
  rw [hcomp, ← hσ]
  linarith

end BLBC
