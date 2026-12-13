import BLBC.DiffuseLine
import BLBC.Diffuse

noncomputable section

open Filter Finset Topology

namespace BLBC

private theorem cluster_divide {U : Ultrafilter ℕ} {A : Clouds} {g : Heights} {x c : ℝ}
    (hg : Clusters U A g x) (hc : c ≠ 0) :
    Clusters U A (fun n p => g n p / c) (x / c) := by
  intro ε hε
  have hcp := abs_pos.mpr hc
  filter_upwards [hg (ε * |c|) (mul_pos hε hcp)] with n hn
  intro p hp
  rw [← sub_div, abs_div]
  exact (div_le_iff₀ hcp).mpr (hn p hp)

/-- On the diffuse subcloud, no nonzero linear projection can have a large
cluster unless an affine line captures all the ambient mass. -/
theorem no_projected_line {U : Ultrafilter ℕ} {P D : Clouds} {X Y : Heights} {N k l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hp : BoundedSize U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k + 1) l)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n) ∧
      ∀ p ∈ P n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1)
    (hD : Subcloud U D P) (hd : ¬ HasCluster U D X)
    (hline : ∃ β : ℝ, 0 < β ∧ ∀ s t : ℝ,
      0 < mass U (fun n => (P n).filter fun p => β ≤ |Y n p - s * X n p - t|))
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ HasCluster U D (fun n p => a * X n p + b * Y n p) := by
  rintro ⟨A, hlarge, hAD, v, hcl⟩
  by_cases hb₀ : b = 0
  · subst b
    have ha₀ : a ≠ 0 := hab.resolve_right (by simp)
    have hdiv := cluster_divide hcl ha₀
    have he : (fun n p => (a * X n p + 0 * Y n p) / a) = X := by
      funext n p
      simp only [zero_mul, add_zero]
      field_simp [ha₀]
    rw [he] at hdiv
    exact hd ⟨A, hlarge, hAD, v / a, hdiv⟩
  · let s := -a / b
    let t := v / b
    let g : Heights := fun n p => Y n p - s * X n p - t
    have hg : ∀ᶠ n in (U : Filter ℕ), AffCoord (g n) := by
      filter_upwards [hx] with n h
      intro p q r u hru
      dsimp only [g]
      rw [h.1 _ _ _ _ hru, h.2.1 _ _ _ _ hru, show r = 1 - u by linarith only [hru]]
      ring
    have hgc : Clusters U A g 0 := by
      intro ε hε
      filter_upwards [cluster_divide hcl hb₀ ε hε] with n hn
      intro p hpA
      have he : g n p = (a * X n p + b * Y n p) / b - v / b := by
        dsimp only [g, s, t]
        field_simp [hb₀]
        ring
      simpa only [sub_zero, he] using hn p hpA
    have hX : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧
        ∀ p ∈ P n, 0 < X n p ∧ X n p < 1 :=
      hx.mono fun _ hn => ⟨hn.1, fun p hp' => ⟨(hn.2.2 p hp').1, (hn.2.2 p hp').2.1⟩⟩
    obtain ⟨β, hβ, hβline⟩ := hline
    have he := diffuse_line hU hl hN ih hp hb hX hg (hAD.trans hD) hlarge
      (no_cluster_subcloud hd hAD) hgc hβ
    exact (hβline s t).ne' he

/-- A large vertical cluster has a large subcloud clustered in the second
coordinate whenever the ambient cloud has a large diffuse first coordinate. -/
theorem point_atom {U : Ultrafilter ℕ} {P D : Clouds} {X Y : Heights} {N k l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hp : BoundedSize U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k + 1) l)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n) ∧
      ∀ p ∈ P n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1)
    (hD : Subcloud U D P) (hd : ¬ HasCluster U D X) (hlg : Large U D)
    {I : Clouds} {u : ℝ} (hi : Subcloud U I P) (hil : Large U I) (hu : Clusters U I X u) :
    HasCluster U I Y := by
  apply Classical.byContradiction
  intro hno
  let g : Heights := fun n p => X n p - u
  have hg : ∀ᶠ n in (U : Filter ℕ), AffCoord (g n) := by
    filter_upwards [hx] with n hn
    intro p q a b hab
    dsimp only [g]
    rw [hn.1 _ _ _ _ hab, show a = 1 - b by linarith only [hab]]
    ring
  have hgcl : Clusters U I g 0 := by
    intro ε hε
    simpa only [g, sub_zero] using hu ε hε
  have hY : ∀ᶠ n in (U : Filter ℕ), AffCoord (Y n) ∧
      ∀ p ∈ P n, 0 < Y n p ∧ Y n p < 1 :=
    hx.mono fun _ hn => ⟨hn.2.1, fun p hp' => (hn.2.2 p hp').2.2⟩
  have hbD := hp.mono hD
  have hmD := (mass_pos_iff hU hbD).mpr hlg
  obtain ⟨δ, hδ, hsmall⟩ := (diffuse_iff hU hbD).mp hd |u| (mass U D / 2) (half_pos hmD)
  let E : Clouds := fun n => (D n).filter fun p => |X n p - u| ≤ δ
  have hED : Subcloud U E D := Eventually.of_forall fun _ => filter_subset _ _
  have hE : mass U E ≤ mass U D / 2 := by
    apply le_of_tendsto (mass_tendsto (hbD.mono hED))
    have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := (eventually_gt_atTop 0).filter_mono hU
    filter_upwards [hsmall, hpos] with n hn hnp
    exact (div_le_iff₀ (Nat.cast_pos.mpr hnp)).mpr (hn u le_rfl)
  let O : Clouds := fun n => (P n).filter fun p => δ ≤ |g n p|
  have hO : mass U O = 0 := diffuse_line hU hl hN ih hp hb hY hg hi hil hno hgcl hδ
  have hOP : Subcloud U O P := Eventually.of_forall fun _ => filter_subset _ _
  have hsub : Subcloud U (fun n => D n \ E n) O := by
    filter_upwards [hD] with n hn
    intro p hp'
    obtain ⟨hpD, hpE⟩ := mem_sdiff.mp hp'
    have hlt : δ < |X n p - u| := lt_of_not_ge fun h => hpE (mem_filter.mpr ⟨hpD, h⟩)
    exact mem_filter.mpr ⟨hn hpD, hlt.le⟩
  have hrest := mass_mono hsub (hp.mono hOP)
  rw [mass_sdiff hbD hED, hO] at hrest
  linarith only [hrest, hE, hmD]

end BLBC
