import BLBC.Packs
import BLBC.MiddleLaw
import BLBC.BoxRemainder
import BLBC.FiniteOverlap

open Filter Finset
namespace BLBC

noncomputable def Pack.weight {U : Ultrafilter ℕ} {A : Clouds} {f : Heights} {ε : ℝ}
    (P : Pack U A f ε) (x : ℝ) : ℝ := fracMass U (P.D x) A

theorem pack_overlap {U : Ultrafilter ℕ} {A B C : Clouds} {f : Heights}
    {l : ℕ} {M η ε : ℝ} (ht : ExtremalBox U l A B C M η) (he : 0 < ε)
    (xa : Clusters U A (fun _ p => p.1) 0) (xb : Clusters U B (fun _ p => p.1) (1/2))
    (xc : Clusters U C (fun _ p => p.1) 1) (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n))
    (ta : ThinTail U A f ε) (tb : ThinTail U B f ε) (tc : ThinTail U C f ε)
    (P : Pack U A f ε) (Q : Pack U B (fun n p => 2*f n p) ε) (R : Pack U C f ε) :
    1 - (η + 6*ε^(4/3:ℝ)) ≤
      Incidence.partialOverlap P.S R.S Q.S P.weight R.weight Q.weight := by
  classical
  let V := P.S ×ˢ R.S ×ˢ Q.S
  let S := V.filter fun v => v.1 + v.2.1 = v.2.2
  let L := fun v : ℝ × ℝ × ℝ => P.D v.1
  let N := fun v : ℝ × ℝ × ℝ => Q.D v.2.2
  let W := fun v : ℝ × ℝ × ℝ => R.D v.2.1
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ v ∈ V, ∀ p ∈ L v n, ∀ z ∈ N v n, ∀ q ∈ W v n,
      z ∈ openSegment ℝ p q → v.1 + v.2.1 = v.2.2 := by
    apply (eventually_all_finset V).mpr
    rintro ⟨i,j,k⟩ h
    obtain ⟨hi,hjk⟩ := mem_product.mp h
    obtain ⟨hj,hk⟩ := mem_product.mp hjk
    by_cases hijk : i+j=k
    · exact Eventually.of_forall fun _ _ _ _ _ _ _ _ => hijk
    have hn := middle_law (xa.mono (P.sub i)) (xb.mono (Q.sub k)) (xc.mono (R.sub j))
      hf (P.atom i hi) (R.atom j hj) (Q.atom k hk) hijk
    filter_upwards [hn] with n h' using fun p hp z hz q hq hs => (h' p hp z hz q hq hs).elim
  have hsum : triMass U A B C ≤ (∑ v ∈ S, triMass U (L v) (N v) (W v)) +
      M * (3 * ε^(4/3:ℝ) + 3 * ε^(4/3:ℝ)) := by
    apply box_remainder ht he.le he.le P.rest Q.rest R.rest (tailCloud A f)
      (tailCloud B f) (tailCloud C f) P.subRest Q.subRest R.subRest
      (tail_sub _ _ _) (tail_sub _ _ _) (tail_sub _ _ _) P.small Q.small R.small
      (tail_frac ht.pa ta) (tail_frac ht.pb tb) (tail_frac ht.pc tc) S L N W
      (fun v _ => ⟨P.sub _,Q.sub _,R.sub _⟩)
    filter_upwards [tail_pair xa xb xc hf,hall] with n hn h
    intro p hp z hz q hq hs
    rcases hn p hp z hz q hq hs with ⟨ha,hb,hc⟩|h₁|h₂|h₃
    · rcases P.covered n p hp (by linarith) with ⟨i,hi,hpi⟩|hd
      · rcases Q.covered n z hz (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
          with ⟨k,hk,hzk⟩|hd
        · rcases R.covered n q hq (by linarith) with ⟨j,hj,hqj⟩|hd
          · have hv : (i,j,k) ∈ V := mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩
            exact Or.inl ⟨(i,j,k),mem_filter.mpr ⟨hv,h _ hv p hpi z hzk q hqj hs⟩,hpi,hzk,hqj⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
        · exact Or.inr (Or.inr (Or.inl hd))
      · exact Or.inr (Or.inl hd)
    · exact .inr (.inr (.inr (.inr (.inl ⟨mem_filter.mpr ⟨hp,h₁.1⟩,mem_filter.mpr ⟨hz,h₁.2⟩⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨mem_filter.mpr ⟨hp,h₂.1⟩,mem_filter.mpr ⟨hq,h₂.2⟩⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨mem_filter.mpr ⟨hz,h₃.1⟩,mem_filter.mpr ⟨hq,h₃.2⟩⟩)))))
  have hbound : (∑ v ∈ S, triMass U (L v) (N v) (W v)) ≤
      M * Incidence.partialOverlap P.S R.S Q.S P.weight R.weight Q.weight := by
    let g := fun v : ℝ × ℝ × ℝ =>
      (P.weight v.1 * R.weight v.2.1 * Q.weight v.2.2) ^ (2/3:ℝ)
    have heq : Incidence.partialOverlap P.S R.S Q.S P.weight R.weight Q.weight =
        ∑ v ∈ S, g v := by
      unfold S V
      rw [Finset.sum_filter,Finset.sum_product]
      simp only [Finset.sum_product, g, Incidence.partialOverlap]
    rw [heq,mul_sum]
    apply sum_le_sum
    intro v _
    have h := ht.box (L v) (N v) (W v) (P.sub _) (Q.sub _) (R.sub _)
    rw [mul_right_comm (fracMass U (L v) A) (fracMass U (N v) B)] at h
    exact h
  apply le_of_mul_le_mul_left _ ht.pos
  linarith only [ht.near,hsum,hbound]

end BLBC
