import BLBC.Bulk
import BLBC.TripleBlock

noncomputable section

open Filter Finset Classical

namespace BLBC

/-- The number of ordered point triples with a blocker in the middle role. -/
def blockerTripleCount (A B C : Cloud) : ℕ :=
  ((A ×ˢ B ×ˢ C).filter (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)).card

/-- The three sequences carry at least a fixed positive multiple of n^2
blocker triples along the ultrafilter. -/
def DenseTriples (U : Ultrafilter ℕ) (A B C : Clouds) : Prop :=
  ∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ), n ^ 2 ≤ c * blockerTripleCount (A n) (B n) (C n)

/-- Large bad clouds admit three ordered closed subclouds with quadratically
many blocker triples along the ultrafilter. -/
theorem dense_triples {k l : ℕ} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (ih : Threshold k l) {P : Clouds} (hp : Large U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k + 1) l) :
    ∃ (A B C : Clouds) (X : Heights), DenseTriples U A B C ∧
      (∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (P n) ∧ ClosedIn (B n) (P n) ∧
        ClosedIn (C n) (P n) ∧ AffCoord (X n) ∧ Set.InjOn (X n) (P n : Set Point) ∧
        (∀ p ∈ A n, ∀ z ∈ B n, X n p < X n z) ∧ (∀ z ∈ B n, ∀ q ∈ C n, X n z < X n q)) := by
  obtain ⟨N, hN⟩ := ih
  have hNp (D : Cloud) (hD : N + 1 ≤ D.card) : BigLine D l ∨ BigClique D k :=
    hN D (by omega)
  obtain ⟨M, hM, hBlock⟩ := triple_block hNp (by omega)
  have hMpos : 0 < M := hM
  obtain ⟨c, hc⟩ := hp
  let d := c + 1
  let factor := 2 * d * M
  have hd : 0 < d := Nat.succ_pos c
  have hlarge : ∀ᶠ n in (U : Filter ℕ), d * M ≤ n :=
    hU (eventually_ge_atTop (d * M))
  choose X hXaff hXinj using (fun n : ℕ => generic (P n))
  let good (n : ℕ) (A B C : Cloud) : Prop :=
    n ^ 2 ≤ factor ^ 2 * blockerTripleCount A B C ∧
      ClosedIn A (P n) ∧ ClosedIn B (P n) ∧ ClosedIn C (P n) ∧
      (∀ p ∈ A, ∀ z ∈ B, X n p < X n z) ∧ (∀ z ∈ B, ∀ q ∈ C, X n z < X n q)
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ A B C : Cloud, good n A B C := by
    filter_upwards [hc, hb, hlarge] with n hnc hbad hnlarge
    let q := (P n).card / M
    have hnc' : n ≤ d * (P n).card := hnc.trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have hMP : M ≤ (P n).card :=
      Nat.le_of_mul_le_mul_left (hnlarge.trans hnc') hd
    have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hMpos).mpr (by simpa only [one_mul] using hMP)
    have hqP : M * q ≤ (P n).card := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self (P n).card M
    have hlinear : n ≤ factor * q := calc
      _ ≤ d * (P n).card := hnc'
      _ ≤ d * (M * (q + 1)) :=
        Nat.mul_le_mul_left d (Nat.lt_mul_div_succ (P n).card hMpos).le
      _ ≤ d * (M * (2 * q)) := Nat.mul_le_mul_left d (Nat.mul_le_mul_left M (by omega))
      _ = _ := by dsimp only [factor]; ring
    obtain ⟨D, _, hD, _, hDcard, _, _⟩ := generic_cut (P n) (M * q) hqP
    obtain ⟨A, B, C, hA, hB, hC, hAB, hBC, hcount⟩ :=
      hBlock hq (hD.bad hbad) (hXaff n) ((hXinj n).mono hD.sub) hDcard
    have hcount' : q ^ 2 ≤ blockerTripleCount A B C := hcount
    refine ⟨A, B, C, ?_, hA.trans hD, hB.trans hD, hC.trans hD, hAB, hBC⟩
    calc
      n ^ 2 = n * n := pow_two _
      _ ≤ (factor * q) * (factor * q) := Nat.mul_le_mul hlinear hlinear
      _ = factor ^ 2 * q ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcount'
  have hpick (n : ℕ) : ∃ A B C : Cloud, (∃ A B C : Cloud, good n A B C) → good n A B C := by
    by_cases he : ∃ A B C : Cloud, good n A B C
    · obtain ⟨A, B, C, h⟩ := he
      exact ⟨A, B, C, fun _ => h⟩
    · exact ⟨∅, ∅, ∅, fun h => (he h).elim⟩
  choose A B C hABC using hpick
  have hgood := hex.mono hABC
  refine ⟨A, B, C, X, ⟨factor ^ 2, hgood.mono (fun _ h => h.1)⟩, ?_⟩
  exact hgood.mono (fun n h =>
    ⟨h.2.1, h.2.2.1, h.2.2.2.1, hXaff n, hXinj n, h.2.2.2.2⟩)

end BLBC

