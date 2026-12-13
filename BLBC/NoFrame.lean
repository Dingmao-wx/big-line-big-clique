import BLBC.UniformTilt
import BLBC.Square
import BLBC.TiltFloor

/-!
A quantitative replacement for taking a SECOND local limit in the manuscript.
All constants for a one-point increase are chosen before the input cloud.
-/
noncomputable section
open Finset
namespace BLBC

theorem horizontal_floor {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {X : Sites}, Normal m K X →
      ∀ A : Finset ℕ, (∀ i ∈ A, |(X i).1| ≤ δ ∧ |(X i).2| ≤ 1) → A.card ≤ m := by
  obtain ⟨d,hd,hf⟩ := span_floor hm hk (3*m)
  refine ⟨min d 1,lt_min hd one_pos,min_le_right _ _,?_⟩
  intro X hX A ha
  obtain ⟨hX,P,hP,_,hupper⟩ := hX
  obtain ⟨D,hD,hstrip,hin,hleft,hright⟩ := unit_crop hX.1 hX.2.1 (4*m+3*m+10)
  have aff : AffCoord Prod.fst := by intro x y a b _; rfl
  obtain ⟨u,hu,hw⟩ := hX.2.2 D hD _ aff
  have hub : (D.filter (fun i => |(X i).1| ≤ 1)).card ≤ 3*m := by
    refine (card_le_card ?_).trans hupper
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact (hP i).mpr ⟨h₂,hstrip i h₁⟩
  refine (card_le_card ?_).trans (hf _ _ _ hu hw hub hleft hright)
  intro i hi
  obtain ⟨h₁,h₂⟩ := ha i hi
  exact mem_filter.mpr ⟨hin i h₂ (le_min_iff.mp h₁).2,(le_min_iff.mp h₁).1⟩

def Cluster (m : ℕ) (K : ℝ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : Sites, Normal m K X ∧ ∃ A : Finset ℕ,
    A.card = n ∧ ∀ i ∈ A, |(X i).1| < ε ∧ |(X i).2| < ε

theorem Cluster.increase {m n : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K)
    (hcl : Cluster m K n) : Cluster m K (n+1) := by
  intro ε he
  obtain ⟨δ,hd,_,hfloor⟩ := horizontal_floor hm hk
  obtain ⟨L,hL,hctrl⟩ := tilt_control hd he
  obtain ⟨M,hub⟩ := normal_cap hm hk (L+1) (by linarith)
  obtain ⟨w,hw,_,hsmall⟩ := tilt_floor hm hk L hL M
  obtain ⟨η,hη,hηδ,htilt⟩ := hctrl w hw
  obtain ⟨X,hX,A,hA,ha⟩ := hcl η hη
  obtain ⟨P,hP,hlo,_⟩ := hX.2
  have hex : ∃ i ∈ P, δ < |(X i).1| := by
    by_contra! h
    have hc := hfloor hX P (fun i hi => ⟨h i hi,((hP i).mp hi).2⟩)
    omega
  obtain ⟨i,hi,hfar⟩ := hex
  have hiA : i ∉ A := fun h => (not_le_of_gt hfar) ((ha i h).1.le.trans hηδ)
  have hreg := frame_regular hm hk X hX.1
  obtain ⟨t,ht,hpi,hvi,hnear⟩ := htilt X (X i) hfar ((hP i).mp hi).1 ((hP i).mp hi).2
    (Cone.dense_four_tail_slopes hreg.directions)
  obtain ⟨b,hbw,hno⟩ := ((Set.countable_range (fun j => |V t (X j)|)).dense_compl ℝ).inter_open_nonempty
    (Set.Ioo (w / 2) w) isOpen_Ioo (Set.nonempty_Ioo.mpr (half_lt_self hw))
  have hb : 0 < b := lt_trans (by linarith : 0 < w/2) hbw.1
  have hsmall' : ∀ S : Finset ℕ, (∀ j ∈ S, |V t (X j)| ≤ b ∧ |U t (X j)| ≤ L) →
      S.card ≤ m := by
    intro S hs
    exact hsmall hX (hub hX) t ht S (fun j hj =>
      ⟨(hs j hj).2,(hs j hj).1.trans hbw.2.le⟩)
  obtain ⟨R,hR,hedge,hcnt⟩ := radial_cut (f := fun j => |U t (X j)|)
    (D := {j | |V t (X j)| ≤ b}) (fun r => uv_finite hreg.local_fin t r b)
    (strip_infinite hb ht) (hreg.ties t) hsmall'
  have hr : 0 < R := by linarith
  let B : Box m X := ⟨t,R,b,hr,hb,fun j e => hno ⟨j,e⟩,hedge,ht,hcnt⟩
  refine ⟨_,B.normal hX.1,insert i A,by rw [card_insert_of_not_mem hiA,hA],?_⟩
  intro j hj
  have hboth : |U t (X j)| < ε*L ∧ |V t (X j)| < ε*(w/2) := by
    rcases mem_insert.mp hj with rfl|hj'
    · exact ⟨hpi,hvi⟩
    · exact hnear _ (ha _ hj').1 (ha _ hj').2
  change |U t (X j) / R| < ε ∧ |V t (X j) / b| < ε
  rw [abs_div,abs_of_pos hr,abs_div,abs_of_pos hb,div_lt_iff₀ hr,div_lt_iff₀ hb]
  exact ⟨hboth.1.trans (mul_lt_mul_of_pos_left hR he),
    hboth.2.trans (mul_lt_mul_of_pos_left hbw.1 he)⟩

/-- No locally finite indexed configuration with the four strip ends can
satisfy uniform interior rank comparisons in every finite convex window. -/
theorem no_frame {m : ℕ} {K : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ K) {X : Sites}
    (hx : X ∈ FrameClass m K) : False := by
  have hr := frame_regular hm hk X hx
  obtain ⟨i,s,_,hi⟩ := hr.off_axis
  obtain ⟨b,_⟩ := hr.near hi one_pos
  have all (n : ℕ) : Cluster m K n := by
    induction n with
    | zero => exact fun _ _ => ⟨_,b.normal hx,∅,rfl,by simp⟩
    | succ n ih => exact ih.increase hm hk
  obtain ⟨δ,hd,h1,hfloor⟩ := horizontal_floor hm hk
  obtain ⟨Y,hy,A,ha,hc⟩ := all (m+1) δ hd
  have h := hfloor hy A (fun i hi => ⟨(hc i hi).1.le,(hc i hi).2.le.trans h1⟩)
  omega

end BLBC

