import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

namespace BLBC.Forest

open SimpleGraph

/-- Distinct signed terms have absolute values separated by a factor greater than four. -/
def Separated (a b : ℝ) : Prop := 4 * |a| < |b| ∨ 4 * |b| < |a|

private theorem sum_abs_le_twice_head {a : ℝ} {l : List ℝ}
    (h : (a :: l).Pairwise (fun x y => 4 * |y| < |x|)) :
    ((a :: l).map abs).sum ≤ 2 * |a| := by
  induction l generalizing a with
  | nil => simpa using (show |a| ≤ 2 * |a| by linarith [abs_nonneg a])
  | cons b l ih =>
    have hab := (List.pairwise_cons.mp h).1 b (by simp)
    have htail := ih (List.pairwise_cons.mp h).2
    simp only [List.map_cons, List.sum_cons] at htail ⊢
    linarith [abs_nonneg a]

private theorem abs_list_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.sum_cons, List.map_cons] using
      (abs_add_le a l.sum).trans (add_le_add_left ih |a|)

/-- Two or more pairwise separated signed terms cannot sum to zero. -/
theorem sum_ne_zero_of_pairwise_separated {l : List ℝ} (hlen : 2 ≤ l.length)
    (hsep : l.Pairwise Separated) : l.sum ≠ 0 := by
  let le := fun x y : ℝ => decide (|y| ≤ |x|)
  have hp := List.mergeSort_perm l le
  have hs := List.sorted_mergeSort (le := le)
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
    (fun a b => by
      apply Bool.or_eq_true_iff.mpr
      rcases le_total |b| |a| with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h)) l
  have hsep' : (l.mergeSort le).Pairwise Separated :=
    (hp.pairwise_iff (fun h => h.symm)).2 hsep
  have hstrict : (l.mergeSort le).Pairwise (fun x y => 4 * |y| < |x|) :=
    (hsep'.and hs).imp fun {x y} ⟨h, hle⟩ => by
      have hle' : |y| ≤ |x| := of_decide_eq_true hle
      rcases h with h | h
      · linarith [abs_nonneg x]
      · exact h
  have hlen' := hp.length_eq
  intro hzero
  have hsum : (l.mergeSort le).sum = 0 := hp.sum_eq.trans hzero
  cases hm : l.mergeSort le with
  | nil => simp_all
  | cons a tail =>
    cases tail with
    | nil =>
      rw [hm] at hlen'
      simp only [List.length_cons, List.length_nil] at hlen'
      omega
    | cons b rest =>
      rw [hm] at hstrict hsum
      have hab := (List.pairwise_cons.mp hstrict).1 b (by simp)
      have htail := sum_abs_le_twice_head (List.pairwise_cons.mp hstrict).2
      have htri := abs_list_sum_le (b :: rest)
      have hae : a = -(b :: rest).sum := by
        rw [List.sum_cons] at hsum
        linarith
      rw [hae, abs_neg] at hab
      linarith [abs_nonneg b]

private def dartDiff {V : Type*} {G : SimpleGraph V} (h : V → ℝ) (d : G.Dart) : ℝ :=
  h d.fst - h d.snd

private theorem sum_dartDiff {V : Type*} {G : SimpleGraph V} (h : V → ℝ)
    {u v : V} (p : G.Walk u v) : (p.darts.map (dartDiff h)).sum = h u - h v := by
  induction p with
  | nil => simp
  | cons _ _ ih =>
    simp only [Walk.darts_cons, List.map_cons, List.sum_cons, ih, dartDiff]
    linarith

/-- Edges in the same connected component with fourfold-separated absolute
height differences cannot form a cycle. -/
theorem isAcyclic_of_separated {V : Type*} (G : SimpleGraph V) (h : V → ℝ)
    (hsep : ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → G.Reachable a c →
      s(a, b) ≠ s(c, d) → Separated (h a - h b) (h c - h d)) :
    G.IsAcyclic := by
  classical
  intro v p hp
  have hlen : 2 ≤ (p.darts.map (dartDiff h)).length := by
    rw [List.length_map, Walk.length_darts]
    exact (by decide : 2 ≤ 3).trans hp.three_le_length
  have hs : p.darts.Pairwise (fun a b => a.edge ≠ b.edge) :=
    List.pairwise_map.mp hp.edges_nodup
  have hreach (a : G.Dart) (ha : a ∈ p.darts) : G.Reachable v a.fst := by
    have he : a.edge ∈ p.edges := List.mem_map_of_mem ha
    have hf := p.fst_mem_support_of_mem_edges he
    exact (p.takeUntil a.fst hf).reachable
  have hdiff : (p.darts.map (dartDiff h)).Pairwise Separated :=
    List.pairwise_map.mpr (hs.imp_of_mem fun {a b} ha hb hab =>
      hsep a.adj b.adj ((hreach a ha).symm.trans (hreach b hb)) hab)
  exact sum_ne_zero_of_pairwise_separated hlen hdiff ((sum_dartDiff h p).trans (sub_self _))


open scoped BigOperators in
/-- A finite nonempty forest has strictly fewer edges than vertices. -/
theorem card_edgeFinset_lt_of_isAcyclic {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsAcyclic) :
    G.edgeFinset.card < Fintype.card V := by
  classical
  letI : Fintype G.ConnectedComponent :=
    Fintype.ofSurjective G.connectedComponentMk fun c => c.exists_rep
  letI (c : G.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype (G.induce c.supp).edgeSet :=
    Fintype.ofFinite _
  let f : (Σ c : G.ConnectedComponent, (G.induce c.supp).edgeSet) → G.edgeSet :=
    fun ⟨c, e⟩ => (SimpleGraph.Embedding.induce c.supp).mapEdgeSet e
  have hf : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind
    rename_i a b
    let c := G.connectedComponentMk a
    have ha : a ∈ c.supp := rfl
    have hb : b ∈ c.supp := (c.mem_supp_congr_adj he).mp ha
    have hab : (G.induce c.supp).Adj ⟨a, ha⟩ ⟨b, hb⟩ := he
    exact ⟨⟨c, ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩⟩, rfl⟩
  have hcount (c : G.ConnectedComponent) :
      Fintype.card (G.induce c.supp).edgeSet + 1 = Fintype.card c.supp := by
    have htree : (G.induce c.supp).IsTree := ⟨c.connected_induce_supp, by
      intro v p hp
      let E : G.induce c.supp ↪g G := SimpleGraph.Embedding.induce c.supp
      exact hG (p.map E.toHom) (hp.map E.injective)⟩
    simpa only [edgeFinset_card] using htree.card_edgeFinset
  have hverts : (∑ c : G.ConnectedComponent, Fintype.card c.supp) = Fintype.card V := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have hedges : Fintype.card G.edgeSet ≤
      ∑ c : G.ConnectedComponent, Fintype.card (G.induce c.supp).edgeSet := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_le_of_surjective f hf
  letI : Nonempty G.ConnectedComponent :=
    ⟨G.connectedComponentMk (Classical.choice ‹Nonempty V›)⟩
  have hsum : (∑ c : G.ConnectedComponent, Fintype.card (G.induce c.supp).edgeSet) +
      Fintype.card G.ConnectedComponent = Fintype.card V := by
    have hone : (∑ _ : G.ConnectedComponent, (1 : ℕ)) = Fintype.card G.ConnectedComponent := by
      simp
    rw [← hverts, ← hone, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => hcount c
  rw [edgeFinset_card]
  have hpos : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos
  omega

/-- Finite nonempty graphs with fourfold-separated height differences within
each component have fewer edges than vertices. -/
theorem card_edgeFinset_lt_of_separated {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (h : V → ℝ)
    (hsep : ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → G.Reachable a c →
      s(a, b) ≠ s(c, d) → Separated (h a - h b) (h c - h d)) :
    G.edgeFinset.card < Fintype.card V :=
  card_edgeFinset_lt_of_isAcyclic G (isAcyclic_of_separated G h hsep)

/-- The weak edge bound also allows an empty vertex type. -/
theorem card_edgeFinset_le_of_separated {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (h : V → ℝ)
    (hsep : ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → G.Reachable a c →
      s(a, b) ≠ s(c, d) → Separated (h a - h b) (h c - h d)) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hv =>
    haveI : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ => by
      induction e using Sym2.ind
      rename_i a b
      exact hv.false a⟩
    rw [edgeFinset_card, Fintype.card_of_isEmpty]
    exact Nat.zero_le _
  | inr hv => exact (card_edgeFinset_lt_of_separated G h hsep).le
end BLBC.Forest


