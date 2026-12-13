import BLBC.Forest
import BLBC.Geometry

noncomputable section

open Finset SimpleGraph

namespace BLBC

/-- A sample can meet at most as many separated edge classes as it has labels. -/
theorem forest_sample {s : ℕ} (x : Bool × Fin s → Point) (J : Finset ℕ)
    (E : ℕ → Finset (Point × Point)) (Y : Point → ℝ)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ a b c d : Fin s,
      (x (false, a), x (true, b)) ∈ E i → (x (false, c), x (true, d)) ∈ E j →
      Forest.Separated (Y (x (false, a)) - Y (x (true, b)))
        (Y (x (false, c)) - Y (x (true, d)))) :
    (J.filter fun i => ∃ a b : Fin s, (x (false, a), x (true, b)) ∈ E i).card ≤ 2 * s := by
  classical
  let K := J.filter fun i => ∃ a b : Fin s, (x (false, a), x (true, b)) ∈ E i
  let V := Bool × Fin s
  have hex (i : K) : ∃ a b : Fin s, (x (false, a), x (true, b)) ∈ E i :=
    (mem_filter.mp i.2).2
  choose a b hab using hex
  let L (i : K) : V := (false, a i)
  let R (i : K) : V := (true, b i)
  let h (v : V) : ℝ := Y (x v)
  have hLR (i j : K) : L i ≠ R j := by
    intro he
    exact Bool.noConfusion (congrArg Prod.fst he)
  have hsep' (i j : K) (hij : i ≠ j) :
      Forest.Separated (h (L i) - h (R i)) (h (L j) - h (R j)) := by
    exact hsep i (mem_filter.mp i.2).1 j (mem_filter.mp j.2).1
      (fun he => hij (Subtype.ext he)) (a i) (b i) (a j) (b j) (hab i) (hab j)
  let edge (i : K) : Sym2 V := s(L i, R i)
  have hedge : Function.Injective edge := by
    intro i j he
    by_contra! hij
    have hsep₀ := hsep' i j hij
    rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, _⟩
    · rw [hl, hr] at hsep₀
      unfold Forest.Separated at hsep₀
      rcases hsep₀ with hh | hh <;> linarith only [hh, abs_nonneg (h (L j) - h (R j))]
    · exact hLR i j hl
  let G : SimpleGraph V := {
    Adj u v := ∃ i : K, s(u, v) = edge i
    symm := by
      rintro u v ⟨i, hi⟩
      exact ⟨i, (Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)).trans hi⟩
    loopless := by
      rintro u ⟨i, hi⟩
      rcases Sym2.eq_iff.mp hi with ⟨hl, hr⟩ | ⟨hr, hl⟩
      all_goals exact hLR i i (hl.symm.trans hr)
  }
  have habs {u v : V} {i : K} (hi : s(u, v) = edge i) :
      |h u - h v| = |h (L i) - h (R i)| := by
    rcases Sym2.eq_iff.mp hi with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · rw [hl, hr]
    · rw [hl, hr, abs_sub_comm]
  have hgraph : G.edgeFinset.card ≤ Fintype.card V := by
    apply Forest.card_edgeFinset_le_of_separated G h
    rintro u v w z ⟨i, hi⟩ ⟨j, hj⟩ _ hne
    have hij : i ≠ j := fun he => hne (hi.trans ((congrArg edge he).trans hj.symm))
    unfold Forest.Separated
    rw [habs hi, habs hj]
    exact hsep' i j hij
  let insertEdge (i : K) : G.edgeSet := ⟨edge i, (G.mem_edgeSet).mpr ⟨i, rfl⟩⟩
  have hinsert : Function.Injective insertEdge := fun _ _ he => hedge (congrArg Subtype.val he)
  have hK := Fintype.card_le_of_injective insertEdge hinsert
  rw [Fintype.card_coe, ← SimpleGraph.edgeFinset_card] at hK
  exact hK.trans (by simpa only [V, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using hgraph)

end BLBC
