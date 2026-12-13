import BLBC.Saturated

namespace BLBC
open Filter

/-- A large diffuse cloud has a large subcloud separated from a specified
coordinate level on one side. The second alternative is written in the
reflected coordinate. -/
theorem positive_side {U : Ultrafilter ℕ} {P D : Clouds} {X : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (hD : Subcloud U D P)
    (hlg : Large U D) (hd : ¬ HasCluster U D X) (u : ℝ) :
    ∃ (E : Clouds) (β : ℝ), Large U E ∧ Subcloud U E D ∧ 0 < β ∧
      ((∀ᶠ n in (U : Filter ℕ), ∀ p ∈ E n, u + β ≤ X n p) ∨
        (∀ᶠ n in (U : Filter ℕ), ∀ p ∈ E n, (1 - u) + β ≤ 1 - X n p)) := by
  classical
  let f (n : ℕ) (p : Point) := X n p - u
  have hno : ¬ AtZero U D f := by
    rintro ⟨A, hAL, hAD, hcl⟩
    apply hd
    refine ⟨A, hAL, hAD, u, ?_⟩
    intro ε hε
    filter_upwards [hcl ε hε] with n hn p hp'
    simpa only [f, sub_zero] using hn p hp'
  have hbD := hp.mono hD
  have hDpos := (mass_pos_iff hU hbD).mpr hlg
  obtain ⟨β, hβ, hsep⟩ := separated_piece hU hbD hno hDpos
  let A : Clouds := fun n => (D n).filter (fun p => u + β ≤ X n p)
  let B : Clouds := fun n => (D n).filter (fun p => (1 - u) + β ≤ 1 - X n p)
  let W : Clouds := fun n => (D n).filter (fun p => β ≤ |f n p|)
  have hAD : Subcloud U A D := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hBD : Subcloud U B D := Eventually.of_forall (fun _ => Finset.filter_subset _ _)
  have hWpos : 0 < mass U W := (show 0 < mass U D / 2 by positivity).trans_le hsep
  have heq : (fun n => A n ∪ B n) = W := by
    funext n
    ext p
    simp only [A, B, W, Finset.mem_union, Finset.mem_filter, f, le_abs]
    constructor
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
      · exact ⟨hp, Or.inl (by linarith only [h])⟩
      · exact ⟨hp, Or.inr (by linarith only [h])⟩
    · rintro ⟨hp, h | h⟩
      · exact Or.inl ⟨hp, by linarith only [h]⟩
      · exact Or.inr ⟨hp, by linarith only [h]⟩
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n) := by
    apply Eventually.of_forall
    intro n
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    have ha := (Finset.mem_filter.mp hpA).2
    have hb := (Finset.mem_filter.mp hpB).2
    linarith only [ha, hb, hβ]
  have hsum := mass_add (hbD.mono hAD) (hbD.mono hBD) hdis
  rw [heq] at hsum
  by_cases hApos : 0 < mass U A
  · exact ⟨A, β, (mass_pos_iff hU (hbD.mono hAD)).mp hApos, hAD, hβ,
      Or.inl (Eventually.of_forall (fun _ _ hp' => (Finset.mem_filter.mp hp').2))⟩
  · have hBpos : 0 < mass U B := by linarith only [hsum, hWpos, le_of_not_gt hApos]
    exact ⟨B, β, (mass_pos_iff hU (hbD.mono hBD)).mp hBpos, hBD, hβ,
      Or.inr (Eventually.of_forall (fun _ _ hp' => (Finset.mem_filter.mp hp').2))⟩

/-- Removing the constant term from a reflected affine combination
preserves the existence of a large cluster. -/
theorem reflect_cluster {U : Ultrafilter ℕ} {D : Clouds} {X Y : Heights} {a b : ℝ}
    (h : HasCluster U D (fun n p => a * (1 - X n p) + b * Y n p)) :
    HasCluster U D (fun n p => (-a) * X n p + b * Y n p) := by
  obtain ⟨A, hAL, hAD, x, hx⟩ := h
  refine ⟨A, hAL, hAD, x - a, ?_⟩
  intro ε hε
  filter_upwards [hx ε hε] with n hn p hp'
  rw [show (-a) * X n p + b * Y n p - (x - a) = a * (1 - X n p) + b * Y n p - x by ring]
  exact hn p hp'

/-- Reflecting a coordinate sends its cluster center from `u` to `1-u`. -/
theorem reflect_coord {U : Ultrafilter ℕ} {I : Clouds} {X : Heights} {u : ℝ}
    (h : Clusters U I X u) : Clusters U I (fun n p => 1 - X n p) (1 - u) := by
  intro ε hε
  filter_upwards [h ε hε] with n hn p hp'
  rw [show 1 - X n p - (1 - u) = -(X n p - u) by ring, abs_neg]
  exact hn p hp'

end BLBC
