import BLBC.Sampling
import BLBC.Geometry

namespace BLBC.Sampling
open scoped Classical

private theorem prob_equiv {Ω : Type*} (S : Finset Ω) {p q : Ω → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x ↔ q x) : prob S p = prob S q := by
  have heq : S.filter p = S.filter q := by
    ext x
    simp only [Finset.mem_filter, h x]
  rw [prob_eq_card, prob_eq_card, heq]

/-- The chance of missing an edge when independently drawing `s` vertices
on each side, uniformly with replacement. -/
theorem pair_miss {s : ℕ} (hs : 1 ≤ s) {P : Cloud} (hp : P.Nonempty)
    (E : Finset (Point × Point)) (hE : E ⊆ P ×ˢ P) (hn : E.Nonempty) (D : ℕ)
    (hl : ∀ p : Point, (E.filter (fun e => e.1 = p)).card ≤ D)
    (hr : ∀ z : Point, (E.filter (fun e => e.2 = z)).card ≤ D) :
    prob (Fintype.piFinset (fun _ : Bool × Fin s => P))
        (fun x => ¬ ∃ i j : Fin s, (x (false, i), x (true, j)) ∈ E) ≤
      (1 + 2 * (s : ℝ) * D / P.card) / ((s : ℝ)^2 * E.card / (P.card : ℝ)^2) := by
  classical
  let pool (_ : Bool × Fin s) := P
  let S := Fintype.piFinset pool
  let all := (Finset.univ : Finset (Fin s))
  let I : Finset (Fin s × Fin s × (Point × Point)) := all ×ˢ all ×ˢ E
  let groups (t : Fin s × Fin s × (Point × Point)) : Finset (Bool × Fin s) :=
    {(false, t.1), (true, t.2.1)}
  let point (t : Fin s × Fin s × (Point × Point)) (g : Bool × Fin s) : Point :=
    if g.1 then t.2.2.2 else t.2.2.1
  let hit (t : Fin s × Fin s × (Point × Point)) := observes (groups t) (point t)
  have htwo (t : Fin s × Fin s × (Point × Point)) (_ : t ∈ I) : (groups t).card = 2 :=
    Finset.card_eq_two.mpr ⟨_, _, by simp, rfl⟩
  have hpoint (t : Fin s × Fin s × (Point × Point)) (ht : t ∈ I)
      (g : Bool × Fin s) (_ : g ∈ groups t) : point t g ∈ pool g := by
    have htE := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    obtain ⟨hleft, hright⟩ := Finset.mem_product.mp (hE htE)
    cases hb : g.1
    · simpa only [point, hb, Bool.false_eq_true, if_false, pool] using hleft
    · simpa only [point, hb, if_true, pool] using hright
  have hsimple (t : Fin s × Fin s × (Point × Point)) (_ : t ∈ I)
      (u : Fin s × Fin s × (Point × Point)) (_ : u ∈ I) (hG : groups t = groups u)
      (hmatch : ∀ g ∈ groups t, point t g = point u g) : t = u := by
    have hleft : (false, t.1) ∈ groups t := by simp [groups]
    have hright : (true, t.2.1) ∈ groups t := by simp [groups]
    have hi : t.1 = u.1 := by rw [hG] at hleft; simpa [groups] using hleft
    have hj : t.2.1 = u.2.1 := by rw [hG] at hright; simpa [groups] using hright
    have he₁ := hmatch (false, t.1) (by simp [groups])
    have he₂ := hmatch (true, t.2.1) (by simp [groups])
    exact Prod.ext hi (Prod.ext hj (Prod.ext (by simpa [point] using he₁) (by simpa [point] using he₂)))
  have hdegree (g : Bool × Fin s) (a : Point)
      (decides : DecidablePred (fun t => g ∈ groups t ∧ point t g = a)) :
      (@Finset.filter _ (fun t => g ∈ groups t ∧ point t g = a) decides I).card ≤ s * D := by
    obtain ⟨side, k⟩ := g
    cases side
    · have heq : @Finset.filter _ (fun t => (false, k) ∈ groups t ∧ point t (false, k) = a) decides I =
          ({k} : Finset (Fin s)) ×ˢ all ×ˢ E.filter (fun e => e.1 = a) := by
        ext t
        obtain ⟨i, j, e⟩ := t
        simp only [I, all, groups, point, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Bool.false_eq_true,
          true_and, false_and, or_false, if_false]
        exact ⟨fun ⟨he, hki, hea⟩ => ⟨hki.symm, he, hea⟩,
          fun ⟨hik, he, hea⟩ => ⟨he, hik.symm, hea⟩⟩
      rw [heq]
      simpa [all, Finset.card_product] using Nat.mul_le_mul_left s (hl a)
    · have heq : @Finset.filter _ (fun t => (true, k) ∈ groups t ∧ point t (true, k) = a) decides I =
          all ×ˢ ({k} : Finset (Fin s)) ×ˢ E.filter (fun e => e.2 = a) := by
        ext t
        obtain ⟨i, j, e⟩ := t
        simp only [I, all, groups, point, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false,
          true_and, false_and, false_or, if_true]
        exact ⟨fun ⟨he, hkj, hea⟩ => ⟨hkj.symm, he, hea⟩,
          fun ⟨hjk, he, hea⟩ => ⟨he, hjk.symm, hea⟩⟩
      rw [heq]
      simpa [all, Finset.card_product] using Nat.mul_le_mul_left s (hr a)
  have hHit (x : Bool × Fin s → Point) : (∃ t ∈ I, hit t x) ↔
      ∃ i j : Fin s, (x (false, i), x (true, j)) ∈ E := by
    constructor
    · rintro ⟨t, ht, hx⟩
      have hleft := hx (false, t.1) (by simp [groups])
      have hright := hx (true, t.2.1) (by simp [groups])
      have hed : (x (false, t.1), x (true, t.2.1)) = t.2.2 :=
        Prod.ext (by simpa [point] using hleft) (by simpa [point] using hright)
      exact ⟨t.1, t.2.1, hed ▸ (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2⟩
    · rintro ⟨i, j, hij⟩
      refine ⟨(i, j, x (false, i), x (true, j)), by simp [I, all, hij], ?_⟩
      intro g hg
      have hmem := Finset.mem_insert.mp hg
      rcases hmem with rfl | hg'
      · simp [point]
      · obtain rfl := Finset.mem_singleton.mp hg'
        simp [point]
  have hzero (x : Bool × Fin s → Point) :
      (¬ ∃ i j : Fin s, (x (false, i), x (true, j)) ∈ E) ↔ hits I hit x = 0 := by
    rw [hits_eq_card, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ⟨fun h t ht hmatch => h ((hHit x).mp ⟨t, ht, hmatch⟩),
      fun h hx => by obtain ⟨t, ht, hmatch⟩ := (hHit x).mpr hx; exact h ht hmatch⟩
  have hcard : (I.card : ℝ) = (s : ℝ)^2 * E.card := by
    simp only [I, all, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
    ring
  have hp' : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hp.card_pos
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hn' : 0 < (E.card : ℝ) := Nat.cast_pos.mpr hn.card_pos
  have hmean := avg_group_hits_ge pool (fun _ => hp) I groups point (U := (P.card : ℝ))
    (fun _ => le_rfl) htwo hpoint
  rw [hcard] at hmean
  have hvar := variance_group_hits_le pool I groups point (s * D) hp'
    (fun _ => le_rfl) htwo hpoint hsimple (fun g a => hdegree g a _)
  calc
    _ = prob S (fun x => hits I hit x = 0) := prob_equiv S hzero
    _ ≤ (1 + 2 * (s : ℝ) * D / P.card) / ((s : ℝ)^2 * E.card / (P.card : ℝ)^2) := by
      apply prob_no_hits_le S I hit (by positivity) (by positivity) hmean
      simpa only [Nat.cast_mul, mul_assoc, S, hit] using hvar

end BLBC.Sampling
