import BLBC.Extremum
import BLBC.CoverAtoms
import BLBC.Quota
import BLBC.BoxUnion

noncomputable section
namespace BLBC
open Filter Finset Topology

theorem Clusters.mono {U : Ultrafilter ℕ} {A B : Clouds} {f : Heights} {x : ℝ}
    (h : Clusters U A f x) (hs : Subcloud U B A) : Clusters U B f x := by
  intro ε hε
  filter_upwards [h ε hε,hs] with n a b using fun p hp => a p (b hp)

def tailCloud (A : Clouds) (f : Heights) : Clouds :=
  fun n => (A n).filter fun p => 1 < |f n p|

theorem tail_sub (U : Ultrafilter ℕ) (A : Clouds) (f : Heights) :
    Subcloud U (tailCloud A f) A := Eventually.of_forall fun _ => filter_subset _ _

theorem tail_frac {U : Ultrafilter ℕ} {A : Clouds} {f : Heights} {ε : ℝ}
    (ha : 0 < mass U A) (h : ThinTail U A f ε) : fracMass U (tailCloud A f) A ≤ ε :=
  (div_le_iff₀ ha).mpr h

structure Pack (U : Ultrafilter ℕ) (A : Clouds) (f : Heights) (ε : ℝ) where
  S : Finset ℝ
  D : ℝ → Clouds
  rest : Clouds
  sub : ∀ x, Subcloud U (D x) A
  subRest : Subcloud U rest A
  small : fracMass U rest A ≤ ε^2
  covered : ∀ n, ∀ p ∈ A n, |f n p| ≤ 20 → (∃ x ∈ S, p ∈ D x n) ∨ p ∈ rest n
  atom : ∀ x ∈ S, Clusters U (D x) f x
  total : (∑ x ∈ S, fracMass U (D x) A) ≤ 1

theorem pack_exists {U : Ultrafilter ℕ} {A : Clouds} {f : Heights} {ε : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hb : BoundedSize U A) (hpos : 0 < mass U A)
    (ha : AtomicOn U A) (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) (he : 0 < ε) :
    Nonempty (Pack U A f ε) := by
  classical
  obtain ⟨S,D,hs,hdis,hrest⟩ := cover_atoms hU hb ha hf 20 (ε^2 * mass U A) (by positivity)
  let E : ℝ → Clouds := fun x => if x ∈ S then D x else fun _ => ∅
  let R : Clouds := fun n => ((A n).filter fun p => |f n p| ≤ 20) \ S.biUnion (fun x => D x n)
  have hsub (x : ℝ) : Subcloud U (E x) A := by
    by_cases hx : x ∈ S
    · simpa only [E,if_pos hx] using (hs x hx).1
    · simp only [E,if_neg hx]
      exact Eventually.of_forall fun n => empty_subset _
  refine ⟨⟨S,E,R,hsub,Eventually.of_forall (fun _ _ hp => (mem_filter.mp
    (mem_sdiff.mp hp).1).1),(div_le_iff₀ hpos).mpr hrest,?_,?_,?_⟩⟩
  · intro n p hp hfp
    by_cases h : p ∈ S.biUnion (fun x => D x n)
    · obtain ⟨x,hx,hp'⟩ := mem_biUnion.mp h
      exact Or.inl ⟨x,hx,by simpa only [E,if_pos hx] using hp'⟩
    · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,hfp⟩,h⟩)
  · intro x hx
    simpa only [E,if_pos hx] using (hs x hx).2
  · unfold fracMass
    rw [← Finset.sum_div]
    apply (div_le_iff₀ hpos).mpr
    rw [one_mul]
    have hlim : Tendsto (fun n => ∑ x ∈ S, ((E x n).card : ℝ) / n)
        (U : Filter ℕ) (𝓝 (∑ x ∈ S, mass U (E x))) :=
      tendsto_finset_sum S (fun x _ => mass_tendsto (hb.mono (hsub x)))
    apply le_of_tendsto_of_tendsto hlim (mass_tendsto hb)
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ S, E x n ⊆ A n :=
      (eventually_all_finset S).mpr fun x _ => hsub x
    filter_upwards [hall,hdis] with n hsn hn
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have heq : (S.biUnion fun x => E x n).card = ∑ x ∈ S, (E x n).card := by
      apply card_biUnion
      intro x hx y hy hne
      have hx' : x ∈ S := hx
      have hy' : y ∈ S := hy
      change Disjoint (E x n) (E y n)
      simpa only [E,if_pos hx',if_pos hy'] using hn x hx' y hy' hne
    have hle := card_le_card (show (S.biUnion fun x => E x n) ⊆ A n from
      fun p hp => by obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp; exact hsn x hx hp)
    rw [heq] at hle
    exact_mod_cast hle

theorem twice_aff {f : Point → ℝ} (hf : AffCoord f) : AffCoord (fun p => 2*f p) := by
  intro p q a b hab
  dsimp only
  rw [hf p q a b hab]
  ring

theorem Pack.nonneg {U : Ultrafilter ℕ} {A : Clouds} {f : Heights} {ε : ℝ}
    (p : Pack U A f ε) (hb : BoundedSize U A) (x : ℝ) :
    0 ≤ fracMass U (p.D x) A :=
  div_nonneg (mass_nonneg (hb.mono (p.sub x))) (mass_nonneg hb)

end BLBC
