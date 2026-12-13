import BLBC.Geometry
import Mathlib.Order.Filter.Ultrafilter.Basic

open Filter
namespace BLBC

abbrev Clouds := ℕ → Cloud
abbrev Heights := ℕ → Point → ℝ

def Large (U : Ultrafilter ℕ) (A : Clouds) : Prop :=
  ∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ), n ≤ c * (A n).card

def BoundedSize (U : Ultrafilter ℕ) (A : Clouds) : Prop :=
  ∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ), (A n).card ≤ c * n

def Subcloud (U : Ultrafilter ℕ) (A B : Clouds) : Prop :=
  ∀ᶠ n in (U : Filter ℕ), A n ⊆ B n

def Clusters (U : Ultrafilter ℕ) (A : Clouds) (f : Heights) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, |f n p - x| ≤ ε

def HasCluster (U : Ultrafilter ℕ) (A : Clouds) (f : Heights) : Prop :=
  ∃ B : Clouds, Large U B ∧ Subcloud U B A ∧ ∃ x : ℝ, Clusters U B f x

def AtomicOn (U : Ultrafilter ℕ) (A : Clouds) : Prop :=
  ∀ D : Clouds, Large U D → Subcloud U D A → ∀ f : Heights,
    (∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) →
    (∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, |f n p| ≤ M) →
      HasCluster U D f

def MixedFree (k l : ℕ) : Prop :=
  ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ P : Clouds, BoundedSize U P →
    (∀ᶠ n in (U : Filter ℕ), Bad (P n) k l) → ∀ f : Heights,
    (∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) →
    (∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, 0 < f n p ∧ f n p < 1) →
    HasCluster U P f → ∀ D : Clouds, Large U D → Subcloud U D P → HasCluster U D f

theorem Subcloud.trans {U : Ultrafilter ℕ} {A B C : Clouds}
    (h : Subcloud U A B) (g : Subcloud U B C) : Subcloud U A C := by
  filter_upwards [h,g] with n a b using fun _ hp => b (a hp)

theorem Large.mono {U : Ultrafilter ℕ} {A B : Clouds}
    (h : Large U A) (g : Subcloud U A B) : Large U B := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc,g] with n a b using a.trans (Nat.mul_le_mul_left _ (Finset.card_le_card b))

theorem BoundedSize.mono {U : Ultrafilter ℕ} {A B : Clouds}
    (h : BoundedSize U B) (g : Subcloud U A B) : BoundedSize U A := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc,g] with n a b using (Finset.card_le_card b).trans a

theorem AtomicOn.mono {U : Ultrafilter ℕ} {A B : Clouds}
    (h : AtomicOn U B) (g : Subcloud U A B) : AtomicOn U A :=
  fun D hd hs => h D hd (hs.trans g)

end BLBC
