import BLBC.RelativeFlat
import BLBC.NoProjectedLine
import BLBC.CornerLine
import BLBC.Reflect
import BLBC.Tight

namespace BLBC
open Filter Finset Topology

theorem planar_contradiction {U : Ultrafilter ℕ} {P D I : Clouds} {X Y : Heights}
    {N k l : ℕ} {u : ℝ} (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (hN : 1 ≤ N)
    (ih : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k)
    (hp : BoundedSize U P) (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) (k+1) l)
    (hx : ∀ᶠ n in (U : Filter ℕ), AffCoord (X n) ∧ AffCoord (Y n) ∧
      ∀ p∈P n, 0 < X n p ∧ X n p < 1 ∧ 0 < Y n p ∧ Y n p < 1)
    (hD : Subcloud U D P) (hd : ¬ HasCluster U D X) (hlg : Large U D)
    (hi : Subcloud U I P) (hil : Large U I) (hu : Clusters U I X u)
    (hline : ∃ β : ℝ, 0 < β ∧ ∀ s t : ℝ,
      0 < mass U (fun n => (P n).filter fun p => β ≤ |Y n p - s * X n p - t|)) : False := by
  obtain ⟨J,hj,hji,v,hv⟩ := point_atom hU hl hN ih hp hb hx hD hd hlg hi hil hu
  obtain ⟨E,β,he,hs,hβ,hside⟩ := positive_side hU hp hD hlg hd u
  have hep := hs.trans hD
  have hjp := hji.trans hi
  have hn := no_projected_line hU hl hN ih hp hb hx hep (no_cluster_subcloud hd hs) hline
  rcases hside with h|h
  · obtain ⟨a,b,hab,hcl⟩ := corner_line hU hl hN ih hp hb hx hep he hjp hj (hu.mono hji) hv hβ h
    exact hn a b hab hcl
  · let W : Heights := fun n p => 1-X n p
    have hw : ∀ᶠ n in (U : Filter ℕ), AffCoord (W n) ∧ AffCoord (Y n) ∧
        ∀ p∈P n, 0 < W n p ∧ W n p < 1 ∧ 0 < Y n p ∧ Y n p < 1 := by
      filter_upwards [hx] with n h'
      refine ⟨?_,h'.2.1,?_⟩
      · intro p q a b hab
        dsimp only [W]
        rw [h'.1 p q a b hab]
        linarith
      · intro p hpn
        obtain ⟨h₁,h₂,h₃⟩ := h'.2.2 p hpn
        exact ⟨sub_pos.mpr h₂,sub_lt_self _ h₁,h₃⟩
    obtain ⟨a,b,hab,hcl⟩ := corner_line hU hl hN ih hp hb hw hep he hjp hj
      (reflect_coord (hu.mono hji)) hv hβ h
    exact hn (-a) b (by simpa using hab) (reflect_cluster hcl)

theorem diffuse_nonconstant {U : Ultrafilter ℕ} {P D : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hd : Large U D) (hs : Subcloud U D P)
    (h : ¬ HasCluster U D f)
    (hx : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, 0 < f n p ∧ f n p < 1) :
    ∀ᶠ n in (U : Filter ℕ), ∃ p q, f n p ≠ f n q := by
  by_contra hn
  have heq : ∀ᶠ n in (U : Filter ℕ), ∀ p q, f n p = f n q := by
    simpa using Ultrafilter.eventually_not.mpr hn
  have hb : ∀ᶠ n in (U : Filter ℕ), 0 ≤ f n 0 ∧ f n 0 ≤ 1 := by
    filter_upwards [heq,hx,hs,hd.card_ge hU 1] with n he h' hsub hcard
    obtain ⟨p,hp⟩ := card_pos.mp hcard
    rw [he 0 p]
    exact ⟨(h' p (hsub hp)).1.le,(h' p (hsub hp)).2.le⟩
  obtain ⟨x,_,_,hlim⟩ := ultra_converge hb
  apply h
  refine ⟨D,hd,sub_refl U D,x,?_⟩
  intro ε he
  filter_upwards [heq,Metric.tendsto_nhds.mp hlim ε he] with n hn' hh p _
  rw [hn' p 0]
  simpa [Real.dist_eq] using hh.le

end BLBC
