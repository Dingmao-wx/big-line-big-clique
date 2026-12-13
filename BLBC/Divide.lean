import BLBC.BoxUnion
import BLBC.CrossMass
import BLBC.Peak

open Filter Finset
namespace BLBC

theorem sub_inter_left (U : Ultrafilter ℕ) (A B : Clouds) :
    Subcloud U (fun n => A n ∩ B n) A := Eventually.of_forall fun _ => inter_subset_left

theorem sub_inter_right (U : Ultrafilter ℕ) (A B : Clouds) :
    Subcloud U (fun n => A n ∩ B n) B := Eventually.of_forall fun _ => inter_subset_right

theorem ambient_triad {U : Ultrafilter ℕ} {P A Z B : Clouds} {l : ℕ} (hp : BoundedSize U P)
    (hl : ∀ᶠ n in (U : Filter ℕ), ¬ BigLine (P n) l)
    (ha : Subcloud U A P) (hz : Subcloud U Z P) (hb : Subcloud U B P)
    (hd : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n)) : Triad U l A Z B := by
  refine ⟨hp.mono ha,hp.mono hz,hp.mono hb,hd,?_⟩
  filter_upwards [hl,ha,hz,hb] with n hn a z b
  rintro ⟨u,v,w,S,hne,hsub,hcard,hfit⟩
  exact hn ⟨u,v,w,S,hne,hsub.trans (union_subset (union_subset a z) b),hcard,hfit⟩

theorem divide_triMass {U : Ultrafilter ℕ} {l : ℕ} {A Z B D E F G H I : Clouds}
    (ht : Triad U l A Z B) (hd : Subcloud U D A) (he : Subcloud U E Z) (hf : Subcloud U F B)
    (hg : Subcloud U G A) (hh : Subcloud U H Z) (hi : Subcloud U I B)
    (hcover : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ Z n, ∀ q ∈ B n,
      z ∈ openSegment ℝ p q →
        (p ∈ D n ∧ z ∈ E n ∧ q ∈ F n) ∨ (p ∈ G n ∧ z ∈ H n ∧ q ∈ I n)) :
    triMass U A Z B ≤ triMass U D E F + triMass U G H I := by
  let L : Bool → Clouds := fun b => if b then D else G
  let M : Bool → Clouds := fun b => if b then E else H
  let R : Bool → Clouds := fun b => if b then F else I
  have hsub : ∀ i ∈ (univ : Finset Bool), Subcloud U (L i) A ∧ Subcloud U (M i) Z ∧
      Subcloud U (R i) B := by
    intro i _
    cases i
    · exact ⟨hg,hh,hi⟩
    · exact ⟨hd,he,hf⟩
  have hcov : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ z ∈ Z n, ∀ q ∈ B n,
      z ∈ openSegment ℝ p q → ∃ i ∈ (univ : Finset Bool), p ∈ L i n ∧ z ∈ M i n ∧ q ∈ R i n := by
    filter_upwards [hcover] with n hn p hp z hz q hq hs
    rcases hn p hp z hz q hq hs with h|h
    · exact ⟨true,mem_univ _,h⟩
    · exact ⟨false,mem_univ _,h⟩
  simpa [L,M,R,Fintype.sum_bool,add_comm] using triMass_cover ht univ L M R hsub hcov

theorem height_shift {x h : Point → ℝ} (hx : AffCoord x) (hh : AffCoord h)
    {p z q : Point} (hseg : z ∈ openSegment ℝ p q) {d K ε : ℝ}
    (hd : 0 < d) (he : 0 < ε) (hk : 4 ≤ K * ε) (hK : 2 ≤ K)
    (hp : |h p| ≤ d) (hz : |h z| ≤ d) (hq : K * d < |h q|)
    (hxp : 0 ≤ x p ∧ x p ≤ 1) (hxq : 0 ≤ x q ∧ x q ≤ 1) :
    |x z - x p| ≤ ε := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hseg
  have heq : h (a • p + b • q) - h p = b * (h q - h p) := by
    rw [hh p q a b hab]
    linarith [congrArg (fun r => r*h p) hab]
  have hupper : b * |h q - h p| ≤ 2*d := by
    rw [← abs_of_pos hb,← abs_mul,← heq]
    exact (abs_sub _ _).trans (by linarith)
  have hlower : (K-1)*d ≤ |h q - h p| := by
    have ht := abs_sub_le (h q) (h p) 0
    rw [sub_zero,sub_zero] at ht
    linarith
  have hbε : b ≤ ε := by
    have hmul := (mul_le_mul_of_nonneg_left hlower hb.le).trans hupper
    have h' : b * (K-1) ≤ 2 := le_of_mul_le_mul_right (by linarith) hd
    by_contra! h
    have hh' : 2 ≤ ε * (K-1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) he.le]
    exact (not_lt_of_ge (h'.trans hh')) (mul_lt_mul_of_pos_right h (by linarith))
  rw [hx p q a b hab,show a*x p + b*x q - x p = b*(x q-x p) by
    linarith [congrArg (fun r => r*x p) hab],abs_mul,abs_of_pos hb]
  have hdiff : |x q-x p| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (mul_le_of_le_one_right hb.le hdiff).trans hbε

end BLBC
