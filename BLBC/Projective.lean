import BLBC.Geometry

noncomputable section
open Finset
namespace BLBC

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ

def Form.ev (f : Form) (x : Point) := f.a*x.1 + f.b*x.2 + f.c

theorem Form.aff (f : Form) : AffCoord f.ev := by
  intro x y a b hab
  simp only [Form.ev,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show a = 1-b by linarith]
  ring

structure Frame where
  f : Form
  g : Form
  w : Form
  independent : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (a*f.a+b*g.a-c*w.a ≠ 0 ∨ a*f.b+b*g.b-c*w.b ≠ 0 ∨ a*f.c+b*g.c-c*w.c ≠ 0)

def Frame.map (F : Frame) (x : Point) : Point :=
  (F.f.ev x / F.w.ev x, F.g.ev x / F.w.ev x)

theorem Frame.segment {F : Frame} {x y z : Point} (hx : 0 < F.w.ev x)
    (hy : 0 < F.w.ev y) (hz : z ∈ openSegment ℝ x y) :
    F.map z ∈ openSegment ℝ (F.map x) (F.map y) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have hp := add_pos (mul_pos ha hx) (mul_pos hb hy)
  refine ⟨a*F.w.ev x/(a*F.w.ev x+b*F.w.ev y),b*F.w.ev y/(a*F.w.ev x+b*F.w.ev y),
    div_pos (mul_pos ha hx) hp,div_pos (mul_pos hb hy) hp,?_,?_⟩
  · rw [← add_div, div_self hp.ne']
  · apply Prod.ext <;>
      simp only [Frame.map,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,F.f.aff x y a b hab,F.g.aff x y a b hab,F.w.aff x y a b hab] <;>
      field_simp [hp.ne',hx.ne',hy.ne'] <;> ring

theorem frame_preimage {P S : Cloud} (F : Frame) (h : S ⊆ P.image F.map) :
    ∃ A : Cloud, A ⊆ P ∧ S.card ≤ A.card ∧ ∀ x ∈ A, F.map x ∈ S := by
  let A := P.filter (fun x => F.map x ∈ S)
  have he : S ⊆ A.image F.map := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (h hy)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  exact ⟨A,filter_subset _ _, (card_le_card he).trans card_image_le,
    fun _ hx => (mem_filter.mp hx).2⟩

theorem Frame.line_back {P : Cloud} {l : ℕ} (hl : 0 < l) {F : Frame}
    (hp : ∀ x ∈ P, 0 < F.w.ev x) (h : BigLine (P.image F.map) l) : BigLine P l := by
  obtain ⟨a,b,c,S,hn,hs,hc,he⟩ := h
  obtain ⟨A,hA,hca,hmap⟩ := frame_preimage F hs
  have hline : ∀ x ∈ A,
      (a*F.f.a+b*F.g.a-c*F.w.a)*x.1 + (a*F.f.b+b*F.g.b-c*F.w.b)*x.2 =
      -(a*F.f.c+b*F.g.c-c*F.w.c) := by
    intro x hx
    have e := he _ (hmap x hx)
    simp only [Frame.map] at e
    field_simp [(hp x (hA hx)).ne'] at e
    unfold Form.ev at e
    linarith
  refine ⟨_,_,_,A,?_,hA,hc.trans hca,hline⟩
  obtain ⟨x,hx⟩ := card_pos.mp (hl.trans_le (hc.trans hca))
  have heq := hline x hx
  by_contra! hz
  rcases F.independent a b c hn with h1|h2|h3
  · exact h1 hz.1
  · exact h2 hz.2
  · rw [hz.1,hz.2] at heq
    exact h3 (by linarith)

theorem Frame.bad_image {k l : ℕ} {P : Cloud} {F : Frame} (hl : 0 < l)
    (hp : ∀ x ∈ P, 0 < F.w.ev x) (hinj : Set.InjOn F.map (P : Set Point))
    (hb : Bad P k l) : Bad (P.image F.map) k l := by
  refine ⟨fun h => hb.1 (Frame.line_back hl hp h),?_⟩
  rintro ⟨S,hS,hsize⟩
  obtain ⟨A,hA,hca,hmap⟩ := frame_preimage F hS.1
  apply hb.2
  refine ⟨A,⟨hA,?_⟩,hsize.trans hca⟩
  intro x hx y hy hxy z hz hseg
  have hn : F.map x ≠ F.map y := fun e => hxy (hinj (hA hx) (hA hy) e)
  exact hS.2 _ (hmap x hx) _ (hmap y hy) hn (F.map z) (mem_image_of_mem _ hz)
    (Frame.segment (hp x (hA hx)) (hp y (hA hy)) hseg)

/-- Sending the pencil through the origin to vertical lines. -/
def pencil : Frame where
  f := ⟨0,1,0⟩
  g := ⟨0,0,1⟩
  w := ⟨1,0,0⟩
  independent := by
    intro a b c h
    simp
    tauto

theorem pencil_map (x : Point) : pencil.map x = (x.2/x.1,1/x.1) := by
  simp [Frame.map,pencil,Form.ev]

theorem pencil_bad {P : Cloud} {k l : ℕ} (hl : 0 < l)
    (hp : ∀ x ∈ P, 0 < x.1) (hb : Bad P k l) : Bad (P.image pencil.map) k l := by
  refine Frame.bad_image hl (by intro x hx; simpa [pencil,Form.ev] using hp x hx) ?_ hb
  intro x hx y hy he
  rw [pencil_map,pencil_map,Prod.mk.injEq] at he
  have hx1 : x.1 = y.1 := by simpa using he.2
  rw [hx1] at he
  exact Prod.ext hx1 ((div_left_inj' (hp y hy).ne').mp he.1)

/-- The height separation used in the radial construction has no limiting error. -/
theorem pencil_pair {z q : Point} {d : ℝ}
    (hz : 0 < z.1) (hq : q.1 ≤ 1) (hd : 0 < d) (hgap : d ≤ q.1 - z.1)
    (hs : z.2*q.1 = q.2*z.1) :
    (pencil.map z).1 = (pencil.map q).1 ∧ d ≤ (pencil.map z).2 - (pencil.map q).2 := by
  have hq' : 0 < q.1 := by linarith
  have hz' : z.1 ≤ 1 := by linarith
  rw [pencil_map,pencil_map]
  constructor
  · exact (div_eq_div_iff hz.ne' hq'.ne').mpr hs
  · change d ≤ 1/z.1 - 1/q.1
    rw [div_sub_div _ _ hz.ne' hq'.ne', le_div_iff₀ (mul_pos hz hq')]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_one₀ hz' hq'.le hq) hd.le
    linarith

end BLBC

