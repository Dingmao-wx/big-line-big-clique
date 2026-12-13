import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace BLBC
abbrev Point := ℝ × ℝ
abbrev Cloud := Finset Point

/-- The blocker is quantified over the ambient cloud, including when testing a subclique. -/
def Sees (P : Cloud) (x y : Point) : Prop :=
  ∀ z ∈ P, z ∉ openSegment ℝ x y

def Clique (P S : Cloud) : Prop :=
  S ⊆ P ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Sees P x y

def BigClique (P : Cloud) (k : ℕ) : Prop :=
  ∃ S, Clique P S ∧ k ≤ S.card

def BigLine (P : Cloud) (l : ℕ) : Prop :=
  ∃ (a b c : ℝ) (D : Cloud), (a ≠ 0 ∨ b ≠ 0) ∧ D ⊆ P ∧
    l ≤ D.card ∧ ∀ x ∈ D, a*x.1 + b*x.2 = c

def Bad (P : Cloud) (k l : ℕ) : Prop := ¬ BigLine P l ∧ ¬ BigClique P k
def Threshold (k l : ℕ) : Prop := ∃ N : ℕ, ∀ P : Cloud,
  N ≤ P.card → BigLine P l ∨ BigClique P k
def Conjecture : Prop := ∀ k l : ℕ, 0 < k → 0 < l → Threshold k l

/-- A restriction containing every ambient blocker of every retained pair. -/
structure ClosedIn (D P : Cloud) : Prop where
  sub : D ⊆ P
  keep : ∀ {x y z}, x ∈ D → y ∈ D → z ∈ P → z ∈ openSegment ℝ x y → z ∈ D

theorem ClosedIn.refl (P : Cloud) : ClosedIn P P :=
  ⟨Subset.rfl, fun _ _ hz _ => hz⟩

theorem ClosedIn.trans {A D P : Cloud} (h : ClosedIn A D) (g : ClosedIn D P) :
    ClosedIn A P :=
  ⟨fun _ ha => g.sub (h.sub ha), fun hx hy hz hseg =>
    h.keep hx hy (g.keep (h.sub hx) (h.sub hy) hz hseg) hseg⟩

theorem sees_symm {P : Cloud} {x y : Point} (h : Sees P x y) : Sees P y x := by
  intro z hz
  rw [openSegment_symm]
  exact h z hz

theorem ClosedIn.sees_iff {D P : Cloud} (h : ClosedIn D P)
    {x y : Point} (hx : x ∈ D) (hy : y ∈ D) : Sees D x y ↔ Sees P x y :=
  ⟨fun hs z hz he => hs z (h.keep hx hy hz he) he, fun hs z hz => hs z (h.sub hz)⟩

theorem ClosedIn.liftClique {D S P : Cloud} (h : ClosedIn D P) (hc : Clique D S) :
    Clique P S :=
  ⟨fun _ hx => h.sub (hc.1 hx), fun x hx y hy hxy =>
    (h.sees_iff (hc.1 hx) (hc.1 hy)).mp (hc.2 x hx y hy hxy)⟩

theorem ClosedIn.bad {D P : Cloud} {k l : ℕ} (h : ClosedIn D P) (hb : Bad P k l) :
    Bad D k l := by
  constructor
  · rintro ⟨a,b,c,S,hn,hs,hc,he⟩
    exact hb.1 ⟨a,b,c,S,hn,fun _ hx => h.sub (hs hx),hc,he⟩
  · rintro ⟨S,hS,hc⟩
    exact hb.2 ⟨S,h.liftClique hS,hc⟩

def AffCoord (u : Point → ℝ) : Prop :=
  ∀ (x y : Point) (a b : ℝ), a+b=1 → u (a • x + b • y) = a*u x+b*u y

theorem generic (P : Cloud) : ∃ u, AffCoord u ∧ Set.InjOn u (P : Set Point) := by
  let r : Point × Point → ℝ := fun q => (q.2.1-q.1.1)/(q.1.2-q.2.2)
  obtain ⟨w,_,hw⟩ := exists_max_image (insert 0 ((P ×ˢ P).image r)) id ⟨0, mem_insert_self _ _⟩
  let t := w+1
  have ht : t ∉ (P ×ˢ P).image r := by
    intro ht
    have hh : w+1 ≤ w := hw t (mem_insert_of_mem ht)
    linarith
  refine ⟨fun x => x.1+t*x.2, ?_, ?_⟩
  · intro x y a b _
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro x hx y hy he
    change x.1 + t*x.2 = y.1 + t*y.2 at he
    by_cases h : x.2 = y.2
    · rw [h] at he
      exact Prod.ext (add_right_cancel he) h
    · exfalso
      apply ht
      refine mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linarith)

theorem coord_between {u : Point → ℝ} (hu : AffCoord u) {x y z : Point}
    (h : z ∈ openSegment ℝ x y) :
    min (u x) (u y) ≤ u z ∧ u z ≤ max (u x) (u y) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
  rw [hu _ _ _ _ hab]
  constructor
  · calc
      _ = (a+b)*min (u x) (u y) := by rw [hab,one_mul]
      _ ≤ _ := by rw [add_mul]; exact add_le_add
                        (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
                        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
  · calc
      _ ≤ (a+b)*max (u x) (u y) := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      _ = _ := by rw [hab,one_mul]

theorem coord_strict {u : Point → ℝ} (hu : AffCoord u) {x y z : Point}
    (h : z ∈ openSegment ℝ x y) (hxy : u x < u y) : u x < u z ∧ u z < u y := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
  rw [hu _ _ _ _ hab]
  constructor
  · nlinarith [mul_pos hb (sub_pos.mpr hxy), congrArg (· * u x) hab]
  · nlinarith [mul_pos ha (sub_pos.mpr hxy), congrArg (· * u y) hab]

theorem generic_cut (P : Cloud) (m : ℕ) (hm : m ≤ P.card) :
    ∃ A B : Cloud, ClosedIn A P ∧ ClosedIn B P ∧ A.card = m ∧
      A.card+B.card=P.card ∧ Disjoint A B := by
  obtain ⟨u,hu,hj⟩ := generic P
  suffices H : ∃ A : Cloud, A ⊆ P ∧ A.card = m ∧
      ∀ x ∈ A, ∀ y ∈ P, y ∉ A → u x < u y by
    obtain ⟨A,hA,hcard,hcut⟩ := H
    refine ⟨A,P \ A,⟨hA,?_⟩,⟨sdiff_subset,?_⟩,hcard,?_,disjoint_sdiff⟩
    · intro x y z hx hy hz h
      by_contra hno
      exact (not_lt_of_ge (coord_between hu h).2)
        (max_lt (hcut x hx z hz hno) (hcut y hy z hz hno))
    · intro x y z hx hy hz h
      obtain ⟨hxp,hxa⟩ := mem_sdiff.mp hx
      obtain ⟨hyp,hya⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨hz,fun hza => ?_⟩
      exact (not_lt_of_ge (coord_between hu h).1)
        (lt_min (hcut z hza x hxp hxa) (hcut z hza y hyp hya))
    · rw [add_comm,card_sdiff_add_card_eq_card hA]
  induction m with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨A,hA,hcard,hcut⟩ := ih (by omega)
    have hn : (P \ A).Nonempty := card_pos.mp (by rw [card_sdiff hA]; omega)
    obtain ⟨x,hx,hmin⟩ := exists_min_image _ u hn
    obtain ⟨hxp,hxa⟩ := mem_sdiff.mp hx
    refine ⟨insert x A,insert_subset hxp hA,by rw [card_insert_of_not_mem hxa,hcard],?_⟩
    intro z hz y hy hny
    simp only [mem_insert,not_or] at hny
    rcases mem_insert.mp hz with rfl|hz
    · exact lt_of_le_of_ne (hmin y (mem_sdiff.mpr ⟨hy,hny.2⟩))
        (fun he => hny.1 (hj hy hxp he.symm))
    · exact hcut _ hz y hy hny.2

theorem clique_insert {P S : Cloud} (hS : Clique P S) {x : Point}
    (hx : x ∈ P) (h : ∀ y ∈ S, Sees P x y) : Clique P (insert x S) := by
  refine ⟨insert_subset hx hS.1, ?_⟩
  intro y hy z hz hne
  rcases mem_insert.mp hy with hye|hyS <;> rcases mem_insert.mp hz with hze|hzS
  · exact False.elim (hne (hye.trans hze.symm))
  · rw [hye]; exact h _ hzS
  · rw [hze]; exact sees_symm (h _ hyS)
  · exact hS.2 _ hyS _ hzS hne

/-- Each disjoint closed block meeting the lower threshold contributes
a distinct non-neighbour of an exterior point. No convexity is required
of the subset of all non-neighbours. -/
theorem exterior_blocks {k l N : ℕ}
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    {P : Cloud} (hb : Bad P (k+1) l) {x : Point} (hx : x ∈ P)
    (q : ℕ) (D : Cloud) (hd : ClosedIn D P) (hout : x ∉ D) (hq : q*N ≤ D.card) :
    ∃ F : Cloud, F ⊆ D ∧ F.card = q ∧ ∀ y ∈ F, ¬Sees P x y := by
  classical
  induction q generalizing D with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ q rec =>
    rw [Nat.succ_mul] at hq
    obtain ⟨A,B,hA,hB,ha,hab,hdis⟩ := generic_cut D N (by omega)
    have hAP := hA.trans hd
    obtain ⟨S,hs,hsize⟩ := (ih A ha.ge).resolve_left (hAP.bad hb).1
    have hxA : x ∉ S := fun h => hout (hA.sub (hs.1 h))
    have hy : ∃ y ∈ S, ¬Sees P x y := by
      by_contra! he
      apply hb.2
      refine ⟨insert x S,clique_insert (hAP.liftClique hs) hx he,?_⟩
      rw [card_insert_of_not_mem hxA]
      omega
    obtain ⟨y,hyS,hny⟩ := hy
    obtain ⟨F,hF,hcf,hnf⟩ := rec B (hB.trans hd)
      (fun h => hout (hB.sub h)) (by omega)
    have hyF : y ∉ F := fun h => disjoint_left.mp hdis (hs.1 hyS) (hF h)
    refine ⟨insert y F,insert_subset (hA.sub (hs.1 hyS)) (Subset.trans hF hB.sub),
      by rw [card_insert_of_not_mem hyF,hcf],?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact hny
    · exact hnf _ h

theorem size_monotone {k l : ℕ} {P : Cloud} (h : Bad P k l)
    (m : ℕ) (hm : m ≤ P.card) : ∃ D : Cloud, D.card=m ∧ Bad D k l := by
  obtain ⟨A,_,hc,_,ha,_⟩ := generic_cut P m hm
  exact ⟨A,ha,hc.bad h⟩

theorem threshold_one (l : ℕ) : Threshold 1 l := by
  refine ⟨1, fun P h => Or.inr ?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨{x},⟨singleton_subset_iff.mpr hx,by simp⟩,by simp⟩

theorem threshold_two (l : ℕ) : Threshold 2 l := by
  refine ⟨2, fun P h => Or.inr ?_⟩
  obtain ⟨D,_,hd,_,hc,_⟩ := generic_cut P 2 h
  refine ⟨D,hd.liftClique ⟨Subset.rfl,?_⟩,hc.ge⟩
  obtain ⟨u,hu,hj⟩ := generic D
  intro x hx y hy hxy z hz hseg
  have hne : u x ≠ u y := fun he => hxy (hj hx hy he)
  have hz' : z ≠ x ∧ z ≠ y := by
    rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨hl,hr⟩ := coord_strict hu hseg h
      exact ⟨fun e => hl.ne (congrArg u e.symm),fun e => hr.ne (congrArg u e)⟩
    · rw [openSegment_symm] at hseg
      obtain ⟨hl,hr⟩ := coord_strict hu hseg h
      exact ⟨fun e => hr.ne (congrArg u e),fun e => hl.ne (congrArg u e.symm)⟩
  have hsub : ({z,x,y} : Cloud) ⊆ D := insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hy))
  have hh := card_le_card hsub
  simp [hz'.1,hz'.2,hxy,hc] at hh

end BLBC

