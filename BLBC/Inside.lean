import BLBC.SquashLift
import BLBC.TiltMass
import BLBC.EndSeq
import BLBC.Endpoints
import BLBC.TripleBulk

open Filter Finset
namespace BLBC

theorem atomic_failure {k l : ℕ} (hm : MixedFree k l) (he : ¬ EndBound k l) :
    ∃ (U : Ultrafilter ℕ) (S : Clouds), (U : Filter ℕ) ≤ atTop ∧
      Large U S ∧ BoundedSize U S ∧ (∀ᶠ n in (U : Filter ℕ), Bad (S n) k l) ∧
      AtomicOn U S := by
  obtain ⟨U,P,X,s,hU,hs,h⟩ := end_seq he
  let δ : ℕ → ℝ := fun n => 1 / ((s n : ℝ)+2)^2
  let S : Clouds := fun n => (P n).filter fun p => X n p ≤ δ n
  let A : Clouds := fun n => (P n).filter fun p => 1-δ n ≤ X n p
  have hSP : Subcloud U S P := Eventually.of_forall fun _ => filter_subset _ _
  have hAP : Subcloud U A P := Eventually.of_forall fun _ => filter_subset _ _
  have hp : BoundedSize U P := by
    refine ⟨1,?_⟩
    filter_upwards [h] with n hn
    rw [hn.1, one_mul]
  have hS : Large U S := by
    refine ⟨5,?_⟩
    filter_upwards [h] with n hn using hn.1.ge.trans hn.2.2.2.2.1
  have hA : Large U A := by
    refine ⟨5,?_⟩
    filter_upwards [h] with n hn using hn.1.ge.trans hn.2.2.2.2.2
  have hx := h.mono (fun _ hn => hn.2.2.1)
  have ho : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, 1/2 ≤ X n p := by
    apply Eventually.of_forall
    intro n p hpn
    have hδ : δ n ≤ 1 / 2 := by
      have hsq : (2:ℝ) ≤ ((s n : ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (s n)]
      exact one_div_le_one_div_of_le (by norm_num) hsq
    have hle : 1-δ n ≤ X n p := (mem_filter.mp hpn).2
    linarith
  refine ⟨U,S,hU,hS,hp.mono hSP,?_,?_⟩
  · filter_upwards [h] with n hn
    have hc : ClosedIn (S n) (P n) := by
      refine ⟨filter_subset _ _, ?_⟩
      intro p q z hp' hq hz hseg
      exact mem_filter.mpr ⟨hz,(coord_between hn.2.2.1 hseg).2.trans
        (max_le (mem_filter.mp hp').2 (mem_filter.mp hq).2)⟩
    exact hc.bad hn.2.1
  · intro D hd hds f hf hb
    have hi : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, 0 < X n p ∧ X n p ≤ δ n := by
      filter_upwards [h,hds] with n hn hsub
      intro p hpn
      obtain ⟨hpp,hle⟩ := mem_filter.mp (hsub hpn)
      exact ⟨(hn.2.2.2.1 p hpp).1, hle⟩
    obtain ⟨Q,B,W,hq,hw,hl,hsub,hsub',hdiv,hpos,hbd,hback⟩ :=
      tilt_mass hs hA hAP (hds.trans hSP) hx ho hi hf hb
    have hQ : BoundedSize U Q := hp.mono (hq.mono fun _ hn => hn.sub)
    have hbQ : ∀ᶠ n in (U : Filter ℕ), Bad (Q n) k l := by
      filter_upwards [h,hq] with n hn hqn using hqn.bad hn.2.1
    exact hback (mixed_squash hU hm hQ hbQ hw hl hsub hd hsub' hdiv hpos hbd)

def NoAtomic (k l : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (P A B C : Clouds) (X : Heights), (U : Filter ℕ) ≤ atTop →
    BoundedSize U P → AtomicOn U P → (∀ᶠ n in (U : Filter ℕ), Bad (P n) k l) →
    (∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (P n) ∧ ClosedIn (B n) (P n) ∧
      ClosedIn (C n) (P n) ∧ AffCoord (X n) ∧ Set.InjOn (X n) (P n : Set Point) ∧
      (∀ p ∈ A n, ∀ z ∈ B n, X n p < X n z) ∧ (∀ z ∈ B n, ∀ q ∈ C n, X n z < X n q)) →
    ¬ DenseTriples U A B C

theorem end_bound_of_atomic_exclusion {k l : ℕ} (ih : Threshold k l)
    (hm : MixedFree (k+1) l) (exc : NoAtomic (k+1) l) : EndBound (k+1) l := by
  by_contra h
  obtain ⟨U,P,hU,hl,hp,hb,hat⟩ := atomic_failure hm h
  obtain ⟨A,B,C,X,hd,ho⟩ := dense_triples hU ih hl hb
  exact exc U P A B C X hU hp hat hb ho hd

end BLBC
