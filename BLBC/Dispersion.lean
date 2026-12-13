import BLBC.Mass
import BLBC.BandExtract

open Filter
namespace BLBC

def Dispersed (U : Ultrafilter ℕ) (P : Clouds) (X : Heights) : Prop :=
  ∀ K ε : ℝ, 0 < K → 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ d : ℝ, 0 < d →
    (((P n).filter fun p => d ≤ X n p ∧ X n p ≤ K*d).card : ℝ) ≤ ε*n

structure SpreadCloud (U : Ultrafilter ℕ) (k l : ℕ) (P : Clouds) (X : Heights) : Prop where
  large : Large U P
  bound : BoundedSize U P
  bad : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l
  aff : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n)
  inj : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (X n) (P n : Set Point)
  pos : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, 0 < X n p
  spread : Dispersed U P X

def Flat (k l : ℕ) : Prop := ∀ (U : Ultrafilter ℕ) (P : Clouds) (X Y : Heights),
  (U : Filter ℕ) ≤ atTop → SpreadCloud U k l P X →
  (∀ᶠ n in (U : Filter ℕ), AffCoord (Y n)) →
  (∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, |Y n p| ≤ M) →
  ∀ a b : ℝ, a < b →
    Large U (fun n => (P n).filter fun p => Y n p ≤ a) →
    Large U (fun n => (P n).filter fun p => b ≤ Y n p) → False

theorem SpreadCloud.restrict {U : Ultrafilter ℕ} {k l : ℕ} {P D : Clouds} {X : Heights}
    (h : SpreadCloud U k l P X) (hd : Large U D)
    (hc : ∀ᶠ n in (U : Filter ℕ), ClosedIn (D n) (P n)) : SpreadCloud U k l D X := by
  refine ⟨hd,h.bound.mono (hc.mono fun _ hn => hn.sub),(h.bad.and hc).mono
    (fun _ hn => hn.2.bad hn.1),h.aff,?_,?_,?_⟩
  · filter_upwards [h.inj,hc] with n a b using a.mono (fun _ hp => b.sub hp)
  · filter_upwards [h.pos,hc] with n a b using fun p hp => a p (b.sub hp)
  · intro K ε hk he
    filter_upwards [h.spread K ε hk he,hc] with n a b d hd'
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ b.sub)))
      (a d hd')

end BLBC
