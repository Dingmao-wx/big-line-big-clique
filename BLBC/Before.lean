import BLBC.Dispersion

open Filter
namespace BLBC

def Earlier (U : Ultrafilter ℕ) (A B : Clouds) (X : Heights) : Prop :=
  ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ q ∈ B n, X n p < X n q

def SmallBefore (U : Ultrafilter ℕ) (A B : Clouds) (Y : Heights) : Prop :=
  ∀ d : ℕ → ℝ, (∀ᶠ n in (U : Filter ℕ), 0 < d n) →
    Large U (fun n => (A n).filter fun p => d n ≤ |Y n p|) →
    ¬ Large U (fun n => (B n).filter fun q => |Y n q| ≤ 3*d n)

def BalancedOn (U : Ultrafilter ℕ) (A : Clouds) (Y : Heights) : Prop :=
  Large U (fun n => (A n).filter fun p => Y n p < 0) ∧
  Large U (fun n => (A n).filter fun p => 0 < Y n p)

theorem Earlier.sub {U : Ultrafilter ℕ} {A B C D : Clouds} {X : Heights}
    (h : Earlier U A B X) (hc : Subcloud U C A) (hd : Subcloud U D B) :
    Earlier U C D X := by
  filter_upwards [h,hc,hd] with n h₁ h₂ h₃ using fun p hp q hq => h₁ p (h₂ hp) q (h₃ hq)

end BLBC
