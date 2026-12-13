import BLBC.EqualLevel
import BLBC.SplitMass
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section

open Finset Filter Topology

namespace BLBC

private theorem finite_cutoff {P : Cloud} {f : Point → ℝ} {m L : ℕ}
    (hm : 0 < m) (hP : m ≤ P.card)
    (hcap : ∀ x : ℝ, (P.filter (fun p => f p = x)).card ≤ L) :
    ∃ v : ℝ, m ≤ (P.filter (fun p => f p ≤ v)).card ∧
      (P.filter (fun p => f p ≤ v)).card ≤ m + L := by
  obtain ⟨u, hu⟩ := listed_exists P f
  let v := u m
  have hbelow : (P.filter (fun p => f p < v)).card < m := by
    apply lt_of_not_ge
    intro h
    exact (lt_irrefl v) ((hu.ltcut m (by omega) (by omega) v).mpr (by omega))
  have hweak : m ≤ (P.filter (fun p => f p ≤ v)).card := by
    have h := (hu.lecut m (by omega) (by omega) v).mp le_rfl
    exact_mod_cast h
  have hcover : P.filter (fun p => f p ≤ v) ⊆
      P.filter (fun p => f p < v) ∪ P.filter (fun p => f p = v) := by
    intro p hp
    obtain ⟨hpP, hpv⟩ := mem_filter.mp hp
    rcases lt_or_eq_of_le hpv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hpP, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hpP, h⟩)
  have hup := (card_le_card hcover).trans (card_union_le _ _)
  have hc := hcap v
  exact ⟨v, hweak, by omega⟩

private theorem signed_interval_closed (P : Cloud) {f : Point → ℝ} (hf : AffCoord f)
    (a b : ℝ) : ClosedIn (P.filter (fun p => a < f p ∧ f p ≤ b)) P := by
  refine ⟨filter_subset _ _, ?_⟩
  intro x y z hx hy hz hseg
  obtain ⟨_, hlx, hhx⟩ := mem_filter.mp hx
  obtain ⟨_, hly, hhy⟩ := mem_filter.mp hy
  obtain ⟨hl, hh⟩ := coord_between hf hseg
  exact mem_filter.mpr ⟨hz, (lt_min hlx hly).trans_le hl, hh.trans (max_le hhx hhy)⟩

private theorem height_side (P : Cloud) {f : Point → ℝ} (hf : AffCoord f)
    {L R : ℝ} (hL : 0 ≤ L) :
    ∃ Q : Cloud, ClosedIn Q P ∧
      Q ⊆ ((P.filter (fun p => L < |f p|)).filter (fun p => |f p| ≤ R)) ∧
      ((P.filter (fun p => L < |f p|)).filter (fun p => |f p| ≤ R)).card ≤ 2 * Q.card := by
  let S := (P.filter (fun p => L < |f p|)).filter (fun p => |f p| ≤ R)
  let A := P.filter (fun p => L < f p ∧ f p ≤ R)
  let B := P.filter (fun p => L < -(f p) ∧ -(f p) ≤ R)
  have hAS : A ⊆ S := by
    intro p hp
    obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
    have he := abs_of_pos (hL.trans_lt hlo)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpP, he.symm ▸ hlo⟩, he.symm ▸ hhi⟩
  have hBS : B ⊆ S := by
    intro p hp
    obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
    have he := abs_of_neg (neg_pos.mp (hL.trans_lt hlo))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpP, he.symm ▸ hlo⟩, he.symm ▸ hhi⟩
  have hsub : S ⊆ A ∪ B := by
    intro p hp
    obtain ⟨hp', hhi⟩ := mem_filter.mp hp
    obtain ⟨hpP, hlo⟩ := mem_filter.mp hp'
    by_cases h : 0 ≤ f p
    · rw [abs_of_nonneg h] at hlo hhi
      exact mem_union_left _ (mem_filter.mpr ⟨hpP, hlo, hhi⟩)
    · rw [abs_of_neg (lt_of_not_ge h)] at hlo hhi
      exact mem_union_right _ (mem_filter.mpr ⟨hpP, hlo, hhi⟩)
  have hcount := (card_le_card hsub).trans (card_union_le A B)
  have hneg : AffCoord (fun p => -f p) := by
    intro p q a b hab
    change -(f (a • p + b • q)) = a * -(f p) + b * -(f q)
    rw [hf _ _ _ _ hab]
    ring
  rcases le_total B.card A.card with h | h
  · exact ⟨A, signed_interval_closed P hf L R, hAS, by change S.card ≤ 2 * A.card; omega⟩
  · exact ⟨B, signed_interval_closed P hneg L R, hBS, by change S.card ≤ 2 * B.card; omega⟩

/-- A divergent height supplies a one-sided outer restriction with positive mass,
and only a small shell can block segments from the bounded inner region to it. -/
theorem height_shell {k l : ℕ} {U : Ultrafilter ℕ} {P : Clouds} {H : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (H n) ∧ ∃ p q, H n p ≠ H n q)
    {τ : ℝ} (ht : 0 < τ)
    (hfar : ∀ M : ℝ, 0 < M → ∀ᶠ n : ℕ in (U : Filter ℕ),
      8 * τ * (n : ℝ) ≤ (((P n).filter fun p => M < |H n p|).card : ℝ))
    (K : ℝ) (hk : 1 < K) :
    ∃ (d : ℝ) (Q S : Clouds), 1 ≤ d ∧
      (∀ᶠ n in (U : Filter ℕ), ClosedIn (Q n) (P n) ∧ S n ⊆ P n ∧
        (∀ q ∈ Q n, K * d < |H n q|) ∧
        ∀ p ∈ P n, |H n p| ≤ d → ∀ q ∈ Q n, ∀ z ∈ P n, z ∈ openSegment ℝ p q →
          |H n z| ≤ d ∨ z ∈ S n) ∧
      τ ≤ mass U Q ∧ mass U S ≤ 4 * τ := by
  classical
  let core (r : ℝ) : Clouds := fun n => (P n).filter (fun p => |H n p| ≤ r)
  have hcore (r : ℝ) : Subcloud U (core r) P := Eventually.of_forall fun _ => filter_subset _ _
  let masses := {v : ℝ | ∃ r : ℝ, 1 ≤ r ∧ v = mass U (core r)}
  have hne : masses.Nonempty := ⟨mass U (core 1), 1, le_rfl, rfl⟩
  have hbd : BddAbove masses := by
    refine ⟨mass U P, ?_⟩
    rintro _ ⟨r, _, rfl⟩
    exact mass_mono (hcore r) hp
  obtain ⟨v, ⟨d, hd, rfl⟩, hnear⟩ :=
    exists_lt_of_lt_csSup hne (sub_lt_self (sSup masses) ht)
  have hdp := zero_lt_one.trans_le hd
  have hKd : d ≤ K * d := le_mul_of_one_le_left hdp.le hk.le
  have hKdp : 0 < K * d := hdp.trans_le hKd
  have htop : mass U (core (K * d)) ≤ sSup masses := le_csSup hbd ⟨K * d, hd.trans hKd, rfl⟩
  have hsubcore : Subcloud U (core d) (core (K * d)) := Eventually.of_forall fun _ p hp' =>
    mem_filter.mpr ⟨(mem_filter.mp hp').1, (mem_filter.mp hp').2.trans hKd⟩
  let inner : Clouds := fun n => core (K * d) n \ core d n
  have hinner : mass U inner ≤ τ := by
    have he : mass U inner = mass U (core (K * d)) - mass U (core d) :=
      mass_sdiff (hp.mono (hcore _)) hsubcore
    linarith only [he, htop, hnear]
  let far : Clouds := fun n => (P n).filter (fun p => K * d < |H n p|)
  let tail (n : ℕ) (r : ℝ) : Cloud := (far n).filter (fun p => |H n p| ≤ r)
  let quota (n : ℕ) := ⌈2 * τ * (n : ℝ)⌉₊
  let good (n : ℕ) (choice : ℝ × Cloud) : Prop :=
    ClosedIn choice.2 (P n) ∧ choice.2 ⊆ tail n choice.1 ∧
      quota n ≤ (tail n choice.1).card ∧ (tail n choice.1).card ≤ quota n + 2 * l ∧
        (tail n choice.1).card ≤ 2 * choice.2.card
  have hnpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hU
  have hgood : ∀ᶠ n in (U : Filter ℕ), ∃ choice, good n choice := by
    filter_upwards [hb, hf, hfar (K * d) hKdp, hnpos] with n hbn hfn hfn' hn
    have hτn : 0 < τ * (n : ℝ) := mul_pos ht (Nat.cast_pos.mpr hn)
    have hq₁ : 0 < quota n := Nat.cast_pos.mp ((show 0 < 2 * τ * (n : ℝ) by
      nlinarith only [hτn]).trans_le (Nat.le_ceil _))
    have hq₂ : quota n ≤ (far n).card := Nat.ceil_le.mpr (by
      change 8 * τ * (n : ℝ) ≤ ((far n).card : ℝ) at hfn'
      nlinarith only [hfn', hτn])
    have hcap (x : ℝ) : ((far n).filter (fun p => |H n p| = x)).card ≤ 2 * l :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (abs_level_bound hbn hfn.1 hfn.2 x)
    obtain ⟨r, hr₁, hr₂⟩ := finite_cutoff hq₁ hq₂ hcap
    obtain ⟨Q, hQ, hsub, hcount⟩ := height_side (P n) hfn.1 (R := r) hKdp.le
    exact ⟨(r, Q), hQ, hsub, hr₁, hr₂, hcount⟩
  let pick (n : ℕ) : ℝ × Cloud := Classical.epsilon (good n)
  have hpick : ∀ᶠ n in (U : Filter ℕ), good n (pick n) :=
    hgood.mono fun _ hn => Classical.epsilon_spec hn
  let Q : Clouds := fun n => (pick n).2
  let R : Clouds := fun n => tail n (pick n).1
  let S : Clouds := fun n => inner n ∪ R n
  have hRsub : Subcloud U R P := Eventually.of_forall fun _ =>
    (filter_subset _ _).trans (filter_subset _ _)
  have hisub : Subcloud U inner P := Eventually.of_forall fun n =>
    (sdiff_subset : inner n ⊆ core (K * d) n).trans (filter_subset _ _)
  have hSsub (n : ℕ) : S n ⊆ P n := union_subset
    ((sdiff_subset : inner n ⊆ core (K * d) n).trans (filter_subset _ _))
    ((filter_subset _ _).trans (filter_subset _ _))
  have hQsub : Subcloud U Q P := hpick.mono fun _ hn => hn.1.sub
  have hQmass : τ ≤ mass U Q := by
    apply ge_of_tendsto (mass_tendsto (hp.mono hQsub))
    filter_upwards [hpick, hnpos] with n hn hnp
    have hlo : 2 * τ * (n : ℝ) ≤ ((R n).card : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hn.2.2.1)
    have hhi : ((R n).card : ℝ) ≤ 2 * ((Q n).card : ℝ) := by
      have hh : (R n).card ≤ 2 * (Q n).card := hn.2.2.2.2
      exact_mod_cast hh
    exact (le_div_iff₀ (Nat.cast_pos.mpr hnp)).mpr (by nlinarith only [hlo, hhi])
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (l : ℝ) + 1) / τ)
  have hpad : ∀ᶠ n : ℕ in (U : Filter ℕ), 2 * (l : ℝ) + 1 ≤ τ * (n : ℝ) := by
    filter_upwards [(eventually_ge_atTop m).filter_mono hU] with n hn
    have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
    have hh := (div_lt_iff₀ ht).mp (hm.trans_le hn')
    simpa only [mul_comm] using hh.le
  have hRmass : mass U R ≤ 3 * τ := by
    apply le_of_tendsto (mass_tendsto (hp.mono hRsub))
    filter_upwards [hpick, hpad, hnpos] with n hn hpn hnp
    have hceil : (quota n : ℝ) < 2 * τ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcnt : ((R n).card : ℝ) ≤ (quota n : ℝ) + 2 * (l : ℝ) := by
      have hh : (R n).card ≤ quota n + 2 * l := hn.2.2.2.1
      exact_mod_cast hh
    exact (div_le_iff₀ (Nat.cast_pos.mpr hnp)).mpr (by nlinarith only [hcnt, hceil, hpn])
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (inner n) (R n) := Eventually.of_forall fun n =>
    Finset.disjoint_left.mpr fun p hp' hR =>
      (not_lt_of_ge (mem_filter.mp (mem_sdiff.mp hp').1).2)
        (mem_filter.mp (mem_filter.mp hR).1).2
  have hSmass : mass U S ≤ 4 * τ := by
    change mass U (fun n => inner n ∪ R n) ≤ _
    rw [mass_add (hp.mono hisub) (hp.mono hRsub) hdis]
    linarith only [hinner, hRmass]
  refine ⟨d, Q, S, hd, ?_, hQmass, hSmass⟩
  filter_upwards [hpick, hf] with n hn hfn
  have hQfar (q : Point) (hq : q ∈ Q n) : K * d < |H n q| :=
    (mem_filter.mp (mem_filter.mp (hn.2.1 hq)).1).2
  refine ⟨hn.1, hSsub n, hQfar, ?_⟩
  intro p hp' hpd q hq z hz hseg
  have hqR : |H n q| ≤ (pick n).1 := (mem_filter.mp (hn.2.1 hq)).2
  have hpR : |H n p| ≤ (pick n).1 :=
    hpd.trans (hKd.trans ((hQfar q hq).le.trans hqR))
  have hpAbs := abs_le.mp hpR
  have hqAbs := abs_le.mp hqR
  obtain ⟨hlo, hhi⟩ := coord_between hfn.1 hseg
  have hzR : |H n z| ≤ (pick n).1 := abs_le.mpr
    ⟨(le_min hpAbs.1 hqAbs.1).trans hlo, hhi.trans (max_le hpAbs.2 hqAbs.2)⟩
  by_cases hzd : |H n z| ≤ d
  · exact Or.inl hzd
  · right
    by_cases hzK : |H n z| ≤ K * d
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hz, hzK⟩,
        fun h => hzd (mem_filter.mp h).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hz, lt_of_not_ge hzK⟩, hzR⟩)

end BLBC
