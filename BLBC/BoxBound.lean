import BLBC.CloudSample
import BLBC.Listed
import BLBC.BlockGap

open Filter Finset
noncomputable section
namespace BLBC

def slab (P : Cloud) (x : Point → ℝ) (a b : ℝ) :=
  P.filter fun p => a ≤ x p ∧ x p ≤ b

theorem slab_closed (P : Cloud) {x : Point → ℝ} (hx : AffCoord x) (a b : ℝ) :
    ClosedIn (slab P x a b) P := by
  refine ⟨filter_subset _ _,?_⟩
  intro p q z hp hq hz h
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hp).2
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hq).2
  obtain ⟨hl,hr⟩ := coord_between hx h
  exact mem_filter.mpr ⟨hz,(le_min h₁ h₃).trans hl,hr.trans (max_le h₂ h₄)⟩

def Crossing (P : Cloud) (x y : Point → ℝ) (c d : ℝ) (q L : ℕ) (a b : ℝ) : Prop :=
  a < b ∧ (slab P x a b).card ≤ L ∧
    q ≤ ((slab P x a b).filter fun p => y p ≤ c).card ∧
    q ≤ ((slab P x a b).filter fun p => d ≤ y p).card

def Centers (P : Cloud) (x y : Point → ℝ) (c d : ℝ) (q L : ℕ) : Cloud := by
  classical
  exact P.filter fun p => ∃ a b, Crossing P x y c d q L a b ∧ a ≤ x p ∧ x p ≤ b

theorem box_bound {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) (M : ℕ) :
    ∃ T : ℕ, ∀ P : Cloud, Controlled m K P → ∀ x y : Point → ℝ,
    AffCoord x → AffCoord y → ∀ a b c d : ℝ, ¬ RichBox m M T P x y a b c d := by
  by_contra! h
  have pick (n : ℕ) : ∃ N : ℕ, ∃ X : Sites, FiniteOrders m K N X ∧
      (∀ i j : ℕ, i ≤ j → j < N → rad (X i) ≤ rad (X j)) ∧
      m+1 ≤ (unitIndices N X).card ∧ (unitIndices N X).card ≤ M ∧
      ∀ d, n ≤ (tailIndices N X d).card := by
    obtain ⟨P,hp,x,y,hx,hy,a,b,c,d,hb⟩ := h n
    exact ⟨P.card,box_sample hp hx hy hb⟩
  choose N X ho hs hl hu ht using pick
  exact no_sample (M:=M) (N:=N) (X:=X) hm hk
    ⟨ho,hs,fun n => ⟨hl n,hu n⟩,fun d => tendsto_atTop_mono (fun n => ht n d) tendsto_id⟩

end BLBC

