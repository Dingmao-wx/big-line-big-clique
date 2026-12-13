import BLBC.ChooseGaps
import BLBC.FrameThree
import BLBC.Transfer
import BLBC.MapTriples

open Filter
namespace BLBC

def ThreeGroups (l : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (P A B C : Clouds), (U : Filter ℕ) ≤ atTop →
    BoundedSize U P → (∀ᶠ n in (U : Filter ℕ), ¬ BigLine (P n) l) →
    Subcloud U A P → Subcloud U B P → Subcloud U C P →
    AtomicOn U A → AtomicOn U B → AtomicOn U C →
    Clusters U A (fun _ p => p.1) 0 → Clusters U B (fun _ p => p.1) (1/2) →
    Clusters U C (fun _ p => p.1) 1 → ¬ DenseTriples U A B C

theorem atomic_exclusion {k l : ℕ} (hl : 0 < l) (hns : NoSpread k l)
    (hg : ThreeGroups l) : NoAtomic k l := by
  intro U P A B C X hU hp hat hb ho hd
  obtain ⟨L,M,R,a,b,c,hL,hM,hR,hd',hax,hx⟩ := choose_gaps hU hns hp hat hb ho hd
  obtain ⟨F,h₁,h₂,h₃,hinj⟩ := align_frame hax hx
  obtain ⟨hdm,Q,hq,hline,ha,hz,hc⟩ := map_triples hl hd' hp (hb.mono fun _ h => h.1)
    hL hM hR hinj h₁.1.positive h₂.1.positive h₃.1.positive
  have transfer {D : Clouds} (hs : Subcloud U D P) (hr : RegularOn U F D) :
      AtomicOn U (mapped F D) := by
    apply transfer_atomic (hat.mono hs) hr
    filter_upwards [hr.positive,hinj] with n hn hi using hi.mono fun p h => hn p h
  exact hg U Q _ _ _ hU hq hline ha hz hc (transfer hL h₁.1) (transfer hM h₂.1)
    (transfer hR h₃.1) h₁.2 h₂.2 h₃.2 hdm

theorem conjecture_of_three_lemmas
    (dispersal : ∀ k l : ℕ, 4 ≤ k → 4 ≤ l → Threshold (k-1) l → NoSpread k l)
    (mixed : ∀ k l : ℕ, 4 ≤ k → 4 ≤ l → Threshold (k-1) l → MixedFree k l)
    (three : ∀ l : ℕ, 4 ≤ l → ThreeGroups l) : Conjecture := by
  apply conjecture_of_end_bound
  intro k l hk hl ih _
  cases k with
  | zero => omega
  | succ k =>
    exact end_bound_of_atomic_exclusion ih (mixed _ _ hk hl ih)
      (atomic_exclusion (by omega) (dispersal _ _ hk hl ih) (three l hl))

end BLBC
