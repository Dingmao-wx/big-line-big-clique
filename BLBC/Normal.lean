import BLBC.Directions
import BLBC.Crop
import BLBC.SpanCap
import BLBC.SpanFloor

namespace BLBC

def Normal (m : ℕ) (K : ℝ) (X : Sites) : Prop :=
  X ∈ FrameClass m K ∧ ∃ A : Finset ℕ,
  (∀ i, i ∈ A ↔ |(X i).1| ≤ 1 ∧ |(X i).2| ≤ 1) ∧ m+1 ≤ A.card ∧ A.card ≤ 3*m

theorem Box.normal {m : ℕ} {K : ℝ} {X : Sites} (b : Box m X)
    (hx : X ∈ FrameClass m K) : Normal m K (fun i => b.scale (X i)) :=
  ⟨b.rebox hx,b.unit_count⟩

end BLBC

