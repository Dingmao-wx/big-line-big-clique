import BLBC.CloudRank
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

noncomputable section

open Finset

namespace BLBC

private theorem radial_numbering (P : Cloud) (F : Point → Point) :
    ∃ e : ℕ → Point, (range P.card).image e = P ∧ Set.InjOn e (range P.card : Set ℕ) ∧
      ∀ i j : ℕ, i ≤ j → j < P.card → rad (F (e i)) ≤ rad (F (e j)) := by
  classical
  let key (p : Point) : ℝ ×ₗ (ℝ ×ₗ ℝ) := toLex (rad (F p), toLex p)
  have hinj : Function.Injective key := by
    intro p q h
    exact congrArg (fun t => ofLex (ofLex t).2) h
  let order : LinearOrder Point := LinearOrder.lift' key hinj
  let enum := @Finset.orderEmbOfFin Point order P P.card rfl
  let e (i : ℕ) : Point := if hi : i < P.card then enum ⟨i, hi⟩ else 0
  have he (i : ℕ) (hi : i < P.card) : e i = enum ⟨i, hi⟩ := dif_pos hi
  refine ⟨e, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      rw [he i (mem_range.mp hi)]
      exact @Finset.orderEmbOfFin_mem Point order P P.card rfl _
    · intro hp
      have he' : Set.range enum = (P : Set Point) :=
        @Finset.range_orderEmbOfFin Point order P P.card rfl
      have hp' : p ∈ (P : Set Point) := hp
      rw [← he'] at hp'
      obtain ⟨i, rfl⟩ := hp'
      exact mem_image.mpr ⟨i, mem_range.mpr i.isLt, he i i.isLt⟩
  · intro i hi j hj heq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [he i hi', he j hj'] at heq
    exact congrArg Fin.val (enum.injective heq)
  · intro i j hij hj
    have hi := hij.trans_lt hj
    rw [he i hi, he j hj]
    have hle : key (enum ⟨i, hi⟩) ≤ key (enum ⟨j, hj⟩) :=
      @OrderEmbedding.monotone (Fin P.card) Point _ order.toPreorder enum ⟨i, hi⟩ ⟨j, hj⟩ hij
    exact Prod.Lex.monotone_fst _ _ hle

private theorem filter_card_of_numbering (D : Finset ℕ) (e : ℕ → Point)
    (he : Set.InjOn e (D : Set ℕ)) (q : Point → Prop) [DecidablePred q] :
    (D.filter (fun i => q (e i))).card = ((D.image e).filter q).card := by
  classical
  rw [filter_image]
  exact (card_image_of_injOn (fun _ hi _ hj h => he (mem_filter.mp hi).1 (mem_filter.mp hj).1 h)).symm

private theorem finiteOrders_of_numbering {m : ℕ} {K : ℝ} {P : Cloud}
    (hc : Controlled m K P) (F : Point → Point) (e : ℕ → Point)
    (hF : ∀ (p q : Point) (s t : ℝ), s + t = 1 → F (s • p + t • q) = s • F p + t • F q)
    (he : (range P.card).image e = P) (hinj : Set.InjOn e (range P.card : Set ℕ)) :
    FiniteOrders m K P.card (F ∘ e) := by
  classical
  intro W hW D hD f hf
  let Q := D.image e
  have hDsub : D ⊆ range P.card := fun i hi => mem_range.mpr ((hD i).mp hi).1
  have hDeq : D = (range P.card).filter (fun i => F (e i) ∈ W) := by
    ext i
    simp only [hD, mem_filter, mem_range, Function.comp_apply]
  have hQ : Q = P.filter (fun p => F p ∈ W) := by
    dsimp only [Q]
    rw [hDeq, ← filter_image (f := e) (p := fun p => F p ∈ W), he]
  have hclosed : ClosedIn Q P := by
    refine ⟨hQ.symm ▸ filter_subset _ _, ?_⟩
    intro p q z hp hq hz hseg
    rw [hQ] at hp hq ⊢
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hseg
    refine mem_filter.mpr ⟨hz, ?_⟩
    rw [hF _ _ _ _ hst]
    exact hW (mem_filter.mp hp).2 (mem_filter.mp hq).2 hs.le ht.le hst
  have hcoord : AffCoord (f ∘ F) := by
    intro p q s t hst
    simp only [Function.comp_apply, hF p q s t hst, hf _ _ _ _ hst]
  have heD : Set.InjOn e (D : Set ℕ) := hinj.mono hDsub
  have hcard : Q.card = D.card := card_image_of_injOn heD
  obtain ⟨u, hr, hC⟩ := hc Q hclosed (f ∘ F) hcoord
  refine ⟨u, ⟨hr.mono, ?_, ?_⟩, by simpa only [hcard] using hC⟩
  · intro i hi hiD c
    change u i < c ↔ i ≤ ((D.filter (fun j => f (F (e j)) < c)).card : ℤ)
    have hcnt : (D.filter (fun j => f (F (e j)) < c)).card =
        (Q.filter (fun p => f (F p) < c)).card :=
      filter_card_of_numbering D e heD (fun p => f (F p) < c)
    rw [hcnt]
    exact hr.ltcut i hi (by rwa [hcard]) c
  · intro i hi hiD c
    change u i ≤ c ↔ i ≤ ((D.filter (fun j => f (F (e j)) ≤ c)).card : ℤ)
    have hcnt : (D.filter (fun j => f (F (e j)) ≤ c)).card =
        (Q.filter (fun p => f (F p) ≤ c)).card :=
      filter_card_of_numbering D e heD (fun p => f (F p) ≤ c)
    rw [hcnt]
    exact hr.lecut i hi (by rwa [hcard]) c

private noncomputable def unitCoordinate (a b z : ℝ) : ℝ :=
  (2 * z - (a + b)) / (b - a)

private theorem aff_unitCoordinate {x : Point → ℝ} (hx : AffCoord x) (a b : ℝ) :
    AffCoord (fun p => unitCoordinate a b (x p)) := by
  intro p q s t hst
  simp only [unitCoordinate, hx _ _ _ _ hst]
  calc
    _ = s * ((2 * x p - (a + b)) / (b - a)) +
        t * ((2 * x q - (a + b)) / (b - a)) + (s + t - 1) * ((a + b) / (b - a)) := by ring
    _ = _ := by rw [hst, sub_self, zero_mul, add_zero]

private theorem unitCoordinate_abs {a b : ℝ} (hab : a < b) (z : ℝ) :
    |unitCoordinate a b z| ≤ 1 ↔ a ≤ z ∧ z ≤ b := by
  have hb := sub_pos.mpr hab
  rw [unitCoordinate, abs_le, le_div_iff₀ hb, div_le_iff₀ hb]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem unitCoordinate_right {a b : ℝ} (hab : a < b) (z : ℝ) :
    1 < unitCoordinate a b z ↔ b < z := by
  rw [unitCoordinate, lt_div_iff₀ (sub_pos.mpr hab)]
  constructor <;> intro h <;> linarith

private theorem unitCoordinate_left {a b : ℝ} (hab : a < b) (z : ℝ) :
    1 < -unitCoordinate a b z ↔ z < a := by
  have hneg : 1 < -unitCoordinate a b z ↔ unitCoordinate a b z < -1 := by
    constructor <;> intro h <;> linarith
  rw [hneg, unitCoordinate, div_lt_iff₀ (sub_pos.mpr hab)]
  constructor <;> intro h <;> linarith

/-- Normalize a rich box and number the original points in radial order.
The numbering preserves the multiplicities of the normalized sites. -/
theorem box_sample {m M T : ℕ} {K : ℝ} {P : Cloud} {x y : Point → ℝ}
    {a b c d : ℝ} (hc : Controlled m K P) (hx : AffCoord x) (hy : AffCoord y)
    (hr : RichBox m M T P x y a b c d) :
    ∃ X : Sites, FiniteOrders m K P.card X ∧
      (∀ i j : ℕ, i ≤ j → j < P.card → rad (X i) ≤ rad (X j)) ∧
      m+1 ≤ (unitIndices P.card X).card ∧ (unitIndices P.card X).card ≤ M ∧
      ∀ t, T ≤ (tailIndices P.card X t).card := by
  classical
  obtain ⟨hab, hcd, hunitlo, hunithi, hleft, hright, hbelow, habove⟩ := hr
  let F (p : Point) : Point := (unitCoordinate a b (x p), unitCoordinate c d (y p))
  have hF (p q : Point) (s t : ℝ) (hst : s + t = 1) :
      F (s • p + t • q) = s • F p + t • F q :=
    Prod.ext (aff_unitCoordinate hx a b p q s t hst) (aff_unitCoordinate hy c d p q s t hst)
  obtain ⟨e, he, hinj, hsort⟩ := radial_numbering P F
  let X : Sites := F ∘ e
  have hunit : (unitIndices P.card X).card = (flatBox P x y a b c d).card := by
    have hc' := filter_card_of_numbering (range P.card) e hinj (fun p => rad (F p) ≤ 1)
    rw [he] at hc'
    simpa only [X, unitIndices, Function.comp_apply, rad, F, max_le_iff,
      unitCoordinate_abs hab, unitCoordinate_abs hcd, flatBox, and_assoc] using hc'
  refine ⟨X, finiteOrders_of_numbering hc F e hF he hinj, hsort,
    by rwa [hunit], by rwa [hunit], ?_⟩
  intro t
  have htail := filter_card_of_numbering (range P.card) e hinj (fun p =>
    1 < Cone.dot (F p) (Cone.axis t 0) ∧ |Cone.dot (F p) (Cone.normal (Cone.axis t 0))| ≤ 1)
  rw [he] at htail
  change (tailIndices P.card X t).card = _ at htail
  rw [htail]
  fin_cases t
  · simpa [Cone.axis, Cone.dot, Cone.normal, F, unitCoordinate_abs hcd,
      unitCoordinate_right hab] using hright
  · simpa [Cone.axis, Cone.dot, Cone.normal, F, unitCoordinate_abs hab,
      unitCoordinate_right hcd] using habove
  · simpa [Cone.axis, Cone.dot, Cone.normal, F, unitCoordinate_abs hcd,
      unitCoordinate_left hab] using hleft
  · simpa [Cone.axis, Cone.dot, Cone.normal, F, unitCoordinate_abs hab,
      unitCoordinate_left hcd] using hbelow

end BLBC


