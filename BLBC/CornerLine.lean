import BLBC.Corner
import BLBC.PencilLine
import BLBC.Divide

noncomputable section

open Filter Finset

namespace BLBC

/-- A cloud to the right of a large two-coordinate cluster has a large
cluster in some nonzero linear combination of the coordinates. -/
theorem corner_line {U : Ultrafilter ℕ} {P D I : Clouds} {X Y : Heights}
    {N k l : ℕ} {u v : ℝ} (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hp : BoundedSize U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k + 1) l)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n) ∧
      ∀ p ∈ P n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1)
    (hD : Subcloud U D P) (hlarge : Large U D) (hi : Subcloud U I P) (hil : Large U I)
    (hu : Clusters U I X u) (hv : Clusters U I Y v) {β : ℝ} (hβ : 0 < β)
    (hsep : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, u + β ≤ X n p) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ HasCluster U D (fun n p => a * X n p + b * Y n p) := by
  classical
  have hDpos : 0 < mass U D := (mass_pos_iff hU (hp.mono hD)).mpr hlarge
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlpos : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  let ε := mass U D / (2 * (N : ℝ) * (l : ℝ))
  have hε : 0 < ε := div_pos hDpos (by positivity)
  obtain ⟨Q, S, δ, hδ, hQpos, hSmass, hQx, hQy, hcorner⟩ :=
    corner hU hp (hx.mono (fun _ h => ⟨h.1, h.2.1⟩)) hi hil hu hv hε
  have hQclosed := hcorner.mono (fun _ h => h.1)
  have hQP : Subcloud U Q P := hQclosed.mono (fun _ h => h.sub)
  have hSP : Subcloud U S P := hcorner.mono (fun _ h => h.2.1)
  let Z : Clouds := fun n => (P n).filter (fun z => δ ≤ max |X n z - u| |Y n z - v|)
  have hZP : Subcloud U Z P := Eventually.of_forall (fun _ => filter_subset _ _)
  have hbefore : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, ∀ q ∈ Q n, X n q < X n p := by
    filter_upwards [hQx (β / 2) (half_pos hβ), hsep] with n hq hp
    intro p hpD q hqQ
    linarith only [(abs_le.mp (hq q hqQ)).2, hp p hpD, hβ]
  have hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (D n) (Q n) :=
    hbefore.mono (fun n hn => disjoint_left.mpr (fun p hp hq => (lt_irrefl _) (hn p hp p hq)))
  have ht : Triad U l D P Q :=
    ambient_triad hp (hb.mono (fun _ h => h.1)) hD (sub_refl U P) hQP hdis
  have htS : Triad U l D S Q := ht.mono (sub_refl U D) hSP (sub_refl U Q)
  have htZ : Triad U l D Z Q := ht.mono (sub_refl U D) hZP (sub_refl U Q)
  have hcover : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, ∀ z ∈ P n, ∀ q ∈ Q n,
      z ∈ openSegment ℝ p q →
      (p ∈ D n ∧ z ∈ S n ∧ q ∈ Q n) ∨ (p ∈ D n ∧ z ∈ Z n ∧ q ∈ Q n) := by
    filter_upwards [hcorner, hx, hbefore] with n hcn hxn hbn
    intro p hp z hz q hq hseg
    have hseg' : z ∈ openSegment ℝ q p := by rwa [openSegment_symm]
    have hqz := (coord_strict hxn.1 hseg' (hbn p hp q hq)).1
    rcases hcn.2.2 q hq z hz hqz with hS | hZ
    · exact Or.inl ⟨hp, hS, hq⟩
    · exact Or.inr ⟨hp, mem_filter.mpr ⟨hz, hZ⟩, hq⟩
  have hsplit := divide_triMass ht (sub_refl U D) hSP (sub_refl U Q)
    (sub_refl U D) hZP (sub_refl U Q) hcover
  have hcross := cross_mass hU hN ih hp hb hD hQclosed hdis
  have hsmall : (N : ℝ) * triMass U D S Q ≤ mass U D * mass U Q / 2 := by
    calc
      _ ≤ (N : ℝ) * ((l : ℝ) * mass U S * mass U Q) :=
        mul_le_mul_of_nonneg_left (triMass_pairs htS).2.2 hNpos.le
      _ ≤ (N : ℝ) * ((l : ℝ) * ε * mass U Q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmass hlpos.le) hQpos.le) hNpos.le
      _ = _ := by dsimp only [ε]; field_simp [hNpos.ne', hlpos.ne']; ring
  have hzpos : 0 < triMass U D Z Q := by
    by_contra! hnonpos
    have hbound := hcross.trans (mul_le_mul_of_nonneg_left hsplit hNpos.le)
    rw [mul_add] at hbound
    have hnon := mul_nonpos_of_nonneg_of_nonpos hNpos.le hnonpos
    linarith only [hbound, hsmall, hnon, mul_pos hDpos hQpos]
  have hcoord : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n) ∧
      (∀ p ∈ D n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1) ∧
      (∀ p ∈ Z n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1) := by
    filter_upwards [hx, hD, hZP] with n hxn hDn hZn
    exact ⟨hxn.1, hxn.2.1, fun p hp => hxn.2.2 p (hDn hp), fun p hp => hxn.2.2 p (hZn hp)⟩
  exact pencil_line hU htZ ((triMass_pos_iff hU htZ).mp hzpos) hcoord hQx hQy hδ
    (Eventually.of_forall (fun n z hz => (mem_filter.mp hz).2))

end BLBC

