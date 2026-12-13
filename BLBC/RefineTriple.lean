import BLBC.Degrees

open Filter

namespace BLBC

/-- Every large subcloud can be refined to a large subcloud satisfying R. -/
def Refines (U : Ultrafilter ℕ) (A : Clouds) (R : Clouds → Prop) : Prop :=
  ∀ D : Clouds, Large U D → Subcloud U D A →
    ∃ E : Clouds, Large U E ∧ Subcloud U E D ∧ R E

private def roleCloud (A B C : Clouds) (i : Fin 3) : Clouds :=
  match i.val with
  | 0 => A
  | 1 => B
  | _ => C

private theorem role_degrees {U : Ultrafilter ℕ} {P A B C : Clouds} {k l : ℕ}
    (hd : DenseTriples U A B C) (hp : BoundedSize U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (ha : Subcloud U A P) (hz : Subcloud U B P) (hc : Subcloud U C P)
    (hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (C n)) (i : Fin 3) :
    ∃ D, Large U D ∧ Subcloud U D (roleCloud A B C i) ∧ ∀ E : Clouds,
      Large U E → Subcloud U E D →
      DenseTriples U (if 0 = i then E else A) (if 1 = i then E else B) (if 2 = i then E else C) := by
  have hsub (j : Fin 3) : Subcloud U (roleCloud A B C j) P := by
    fin_cases j
    · exact ha
    · exact hz
    · exact hc
  obtain ⟨D, hD, hDA, hkeep⟩ :=
    dense_triples_degrees (S := roleCloud A B C) hd hp hb hsub hdis i
  refine ⟨D, hD, hDA, fun E hE hED => ?_⟩
  simpa only [Function.update_apply, roleCloud] using hkeep E hE hED

private theorem refine_role {U : Ultrafilter ℕ} {P A B C : Clouds} {k l : ℕ}
    (hd : DenseTriples U A B C) (hp : BoundedSize U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (ha : Subcloud U A P) (hz : Subcloud U B P) (hc : Subcloud U C P)
    (hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (C n)) (i : Fin 3)
    {R : Clouds → Prop} (hr : Refines U (roleCloud A B C i) R) :
    ∃ E, Subcloud U E (roleCloud A B C i) ∧ Large U E ∧ R E ∧
      DenseTriples U (if 0 = i then E else A) (if 1 = i then E else B) (if 2 = i then E else C) := by
  obtain ⟨D, hD, hDA, hdense⟩ := role_degrees hd hp hb ha hz hc hdis i
  obtain ⟨E, hE, hED, hR⟩ := hr D hD hDA
  exact ⟨E, hED.trans hDA, hE, hR, hdense E hE hED⟩

/-- A dense triple system has a large middle cloud. -/
theorem DenseTriples.large_middle {U : Ultrafilter ℕ} {P A B C : Clouds} {k l : ℕ}
    (hd : DenseTriples U A B C) (hp : BoundedSize U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (ha : Subcloud U A P) (hz : Subcloud U B P) (hc : Subcloud U C P)
    (hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (C n)) : Large U B := by
  obtain ⟨D, hD, hDB, _⟩ := role_degrees hd hp hb ha hz hc hdis 1
  exact hD.mono hDB

/-- Refine the three roles in succession, preserving the density after each step. -/
theorem refine_three {U : Ultrafilter ℕ} {P A B C : Clouds} {k l : ℕ}
    (hd : DenseTriples U A B C) (hp : BoundedSize U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (ha : Subcloud U A P) (hz : Subcloud U B P) (hc : Subcloud U C P)
    (hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (C n))
    {R S T : Clouds → Prop} (hra : Refines U A R) (hrb : Refines U B S)
    (hrc : Refines U C T) :
    ∃ A' B' C' : Clouds, Subcloud U A' A ∧ Subcloud U B' B ∧ Subcloud U C' C ∧
      Large U A' ∧ Large U B' ∧ Large U C' ∧ R A' ∧ S B' ∧ T C' ∧ DenseTriples U A' B' C' := by
  obtain ⟨A', hA', hlA', hRA', hdA'⟩ := refine_role hd hp hb ha hz hc hdis 0 hra
  have hdA : DenseTriples U A' B C := by simpa using hdA'
  have hdis' : ∀ᶠ n in (U : Filter ℕ), Disjoint (A' n) (C n) := by
    filter_upwards [hdis, hA'] with n hd hn
    exact hd.mono_left hn
  have ha' := hA'.trans ha
  obtain ⟨B', hB', hlB', hSB', hdB'⟩ := refine_role hdA hp hb ha' hz hc hdis' 1 hrb
  have hdB : DenseTriples U A' B' C := by simpa using hdB'
  have hz' := hB'.trans hz
  obtain ⟨C', hC', hlC', hTC', hdC'⟩ := refine_role hdB hp hb ha' hz' hc hdis' 2 hrc
  exact ⟨A', B', C', hA', hB', hC', hlA', hlB', hlC', hRA', hSB', hTC', by simpa using hdC'⟩

end BLBC
