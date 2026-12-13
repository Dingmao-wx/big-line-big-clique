import BLBC.RelativeFlat
import BLBC.Inside

open Filter Finset
namespace BLBC

theorem DenseTriples.nonempty {U : Ultrafilter ℕ} {A B C : Clouds}
    (hd : DenseTriples U A B C) (hU : (U : Filter ℕ) ≤ atTop) :
    ∀ᶠ n in (U : Filter ℕ), (A n).Nonempty ∧ (B n).Nonempty ∧ (C n).Nonempty := by
  classical
  obtain ⟨c,hc⟩ := hd
  filter_upwards [hc,hU (eventually_ge_atTop 1)] with n hn hpos
  have h : 0 < blockerTripleCount (A n) (B n) (C n) := Nat.pos_of_mul_pos_left
    ((Nat.pow_pos (show 0 < n by omega) (n := 2)).trans_le hn)
  unfold blockerTripleCount at h
  obtain ⟨⟨p,z,q⟩, ht⟩ := card_pos.mp h
  obtain ⟨hp,hzq⟩ := mem_product.mp (mem_filter.mp ht).1
  obtain ⟨hz,hq⟩ := mem_product.mp hzq
  exact ⟨⟨p,hp⟩,⟨z,hz⟩,⟨q,hq⟩⟩

private theorem choose_cut {U : Ultrafilter ℕ} {A B : Clouds} {X : Heights}
    (hne : ∀ᶠ n in (U : Filter ℕ), (A n).Nonempty ∧ (B n).Nonempty)
    (ho : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ q ∈ B n, X n p < X n q) :
    ∃ s : ℕ → ℝ, ∀ᶠ n in (U : Filter ℕ), (∀ p ∈ A n, X n p < s n) ∧
      (∀ q ∈ B n, s n < X n q) := by
  classical
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ t : ℝ, (∀ p ∈ A n, X n p < t) ∧
      (∀ q ∈ B n, t < X n q) := by
    filter_upwards [hne,ho] with n h hlt
    obtain ⟨p,hp,hmax⟩ := exists_max_image (A n) (X n) h.1
    obtain ⟨q,hq,hmin⟩ := exists_min_image (B n) (X n) h.2
    obtain ⟨t,ht,ht'⟩ := exists_between (hlt p hp q hq)
    exact ⟨t,fun x hx => (hmax x hx).trans_lt ht,fun x hx => ht'.trans_le (hmin x hx)⟩
  choose! s hs using fun n (h : ∃ t : ℝ, (∀ p ∈ A n, X n p < t) ∧
      (∀ q ∈ B n, t < X n q)) => h
  exact ⟨s,hex.mono hs⟩

theorem choose_representative {U : Ultrafilter ℕ} {A : Clouds}
    (h : ∀ᶠ n in (U : Filter ℕ), (A n).Nonempty) :
    ∃ p : ℕ → Point, ∀ᶠ n in (U : Filter ℕ), p n ∈ A n := by
  classical
  choose! p hp using fun n (hn : (A n).Nonempty) => hn
  exact ⟨p,h.mono hp⟩

theorem align_pair {U : Ultrafilter ℕ} {A B : Clouds} {X : Heights} {s : ℕ → ℝ}
    {p q : ℕ → Point}
    (hp : ∀ᶠ n in (U : Filter ℕ), p n ∈ A n)
    (hq : ∀ᶠ n in (U : Filter ℕ), q n ∈ B n)
    (hcut : ∀ᶠ n in (U : Filter ℕ), X n (p n) < s n ∧ s n < X n (q n))
    (hl : RelativeFlat U A (fun n z => s n-X n z))
    (hr : RelativeFlat U B (fun n z => X n z-s n)) :
    Narrow U A X (fun n => X n (p n)) (fun n => X n (q n)-X n (p n)) ∧
    Narrow U B X (fun n => X n (q n)) (fun n => X n (q n)-X n (p n)) := by
  constructor
  · intro ε he
    filter_upwards [hcut,hp,hl ε he] with n ht hpn hn
    intro z hz
    have h := hn z hz (p n) hpn
    rw [show s n-X n z-(s n-X n (p n)) = -(X n z-X n (p n)) by ring,abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) he.le)
  · intro ε he
    filter_upwards [hcut,hq,hr ε he] with n ht hqn hn
    intro z hz
    have h := hn z hz (q n) hqn
    rw [show X n z-s n-(X n (q n)-s n) = X n z-X n (q n) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) he.le)

theorem choose_gaps {U : Ultrafilter ℕ} {P A B C : Clouds} {k l : ℕ} {X : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hns : NoSpread k l) (hp : BoundedSize U P)
    (hat : AtomicOn U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (ho : ∀ᶠ n in (U : Filter ℕ), ClosedIn (A n) (P n) ∧ ClosedIn (B n) (P n) ∧
      ClosedIn (C n) (P n) ∧ AffCoord (X n) ∧ Set.InjOn (X n) (P n : Set Point) ∧
      (∀ p ∈ A n, ∀ z ∈ B n, X n p < X n z) ∧ (∀ z ∈ B n, ∀ q ∈ C n, X n z < X n q))
    (hd : DenseTriples U A B C) :
    ∃ (L M R : Clouds) (a b c : ℕ → ℝ), Subcloud U L P ∧ Subcloud U M P ∧
      Subcloud U R P ∧ DenseTriples U L M R ∧ Aligned U L M R X a b c ∧
      (∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ ∃ p q : Point, X n p ≠ X n q) := by
  have hne := hd.nonempty hU
  obtain ⟨s,hs⟩ := choose_cut (X := X) (A := A) (B := B)
    (hne.mono fun _ h => ⟨h.1,h.2.1⟩) (ho.mono fun _ h => h.2.2.2.2.2.1)
  obtain ⟨t,ht⟩ := choose_cut (X := X) (A := B) (B := C)
    (hne.mono fun _ h => h.2) (ho.mono fun _ h => h.2.2.2.2.2.2)
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (C n) := by
    filter_upwards [hne,hs,ht] with n h h₁ h₂
    obtain ⟨z,hz⟩ := h.2.1
    exact disjoint_left.mpr fun p hp' hq => by
      linarith [h₁.1 p hp',h₁.2 z hz,h₂.1 z hz,h₂.2 p hq]
  have ha : Subcloud U A P := ho.mono fun _ h => h.1.sub
  have hz : Subcloud U B P := ho.mono fun _ h => h.2.1.sub
  have hc : Subcloud U C P := ho.mono fun _ h => h.2.2.1.sub
  have aff (u : ℕ → ℝ) : ∀ᶠ n in (U : Filter ℕ),
      AffCoord (fun p => u n - X n p) ∧ AffCoord (fun p => X n p - u n) := by
    filter_upwards [ho] with n h
    constructor <;> intro p q a b hab <;> dsimp only <;> rw [h.2.2.2.1 p q a b hab] <;>
      linarith [congrArg (fun x => x*u n) hab]
  have ra := relative_flat_refines (A := A) (f := fun n p => s n-X n p) hU hns
    ((ho.and hb).mono fun _ h => h.1.1.bad h.2) (hp.mono ha) (hat.mono ha)
    ((aff s).mono fun _ h => h.1) (hs.mono fun _ h p h' => sub_pos.mpr (h.1 p h'))
  have rb := relative_flat_refines (A := B) (f := fun n p => X n p-s n) hU hns
    ((ho.and hb).mono fun _ h => h.1.2.1.bad h.2) (hp.mono hz) (hat.mono hz)
    ((aff s).mono fun _ h => h.2) (hs.mono fun _ h p h' => sub_pos.mpr (h.2 p h'))
  have rb' := relative_flat_refines (A := B) (f := fun n p => t n-X n p) hU hns
    ((ho.and hb).mono fun _ h => h.1.2.1.bad h.2) (hp.mono hz) (hat.mono hz)
    ((aff t).mono fun _ h => h.1) (ht.mono fun _ h p h' => sub_pos.mpr (h.1 p h'))
  have rc := relative_flat_refines (A := C) (f := fun n p => X n p-t n) hU hns
    ((ho.and hb).mono fun _ h => h.1.2.2.1.bad h.2) (hp.mono hc) (hat.mono hc)
    ((aff t).mono fun _ h => h.2) (ht.mono fun _ h p h' => sub_pos.mpr (h.2 p h'))
  have rbb : Refines U B (fun E => RelativeFlat U E (fun n p => X n p-s n) ∧
      RelativeFlat U E (fun n p => t n-X n p)) := by
    intro D hl hsub
    obtain ⟨E,he,hed,hh⟩ := rb D hl hsub
    obtain ⟨F,hf,hfe,hh'⟩ := rb' E he (hed.trans hsub)
    exact ⟨F,hf,hfe.trans hed,hh.mono hfe,hh'⟩
  obtain ⟨L,M,R,hL,hM,hR,_,_,_,l₁,⟨m₁,m₂⟩,r₁,hd'⟩ :=
    refine_three hd hp hb ha hz hc hdis ra rbb rc
  have hn := hd'.nonempty hU
  obtain ⟨p,hp'⟩ := choose_representative (hn.mono fun _ h => h.1)
  obtain ⟨z,hz'⟩ := choose_representative (hn.mono fun _ h => h.2.1)
  obtain ⟨q,hq'⟩ := choose_representative (hn.mono fun _ h => h.2.2)
  have h₁ : ∀ᶠ n in (U : Filter ℕ), X n (p n) < s n ∧ s n < X n (z n) := by
    filter_upwards [hp',hz',hL,hM,hs] with n a b u v w using ⟨w.1 _ (u a),w.2 _ (v b)⟩
  have h₂ : ∀ᶠ n in (U : Filter ℕ), X n (z n) < t n ∧ t n < X n (q n) := by
    filter_upwards [hz',hq',hM,hR,ht] with n a b u v w using ⟨w.1 _ (u a),w.2 _ (v b)⟩
  obtain ⟨l,m⟩ := align_pair hp' hz' h₁ l₁ m₁
  obtain ⟨m',r⟩ := align_pair hz' hq' h₂ m₂ r₁
  refine ⟨L,M,R,fun n => X n (p n),fun n => X n (z n),fun n => X n (q n),
    hL.trans ha,hM.trans hz,hR.trans hc,hd',⟨?_,l,m,m',r⟩,?_⟩
  · filter_upwards [h₁,h₂] with n u v using ⟨u.1.trans u.2,v.1.trans v.2⟩
  · filter_upwards [ho,h₁] with n h u using ⟨h.2.2.2.1,_,_,(u.1.trans u.2).ne⟩

end BLBC
