import BLBC.Minority
import BLBC.RankGrid
import BLBC.PairCost

open Filter Finset
namespace BLBC

theorem tiny_atoms {U : Ultrafilter ℕ} {P : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (hat : HasCluster U P f)
    {E : Clouds} (he : Large U E) (hes : Subcloud U E P) (hd : ¬ HasCluster U E f)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n)) {ε : ℝ} (heps : 0 < ε) :
    ∃ T A : Clouds, (∀ᶠ n in (U : Filter ℕ), ClosedIn (T n) (P n)) ∧ Mixture U T A f ∧
      0 < mass U A ∧ mass U A ≤ ε * mass U T := by
  classical
  obtain ⟨D,hm,hmass,hl⟩ := split_mixture hU hp hat he hes hd
  choose! g hg₁ hg₂ hg₃ using fun n (h : AffCoord (f n)) => refine_order (P n) h
  have hg : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (g n) (P n : Set Point) ∧
      ∀ p ∈ P n, ∀ q ∈ P n, f n p < f n q → g n p < g n q :=
    hf.mono fun n h => ⟨hg₂ n h,hg₃ n h⟩
  obtain ⟨i,j,hij,hp',hsm⟩ := sparse_window hU hp hm.sub hl hm.diffuse hm.atoms hg heps
  obtain ⟨T,ht,hm',hsm'⟩ := positive_window (g := g) hU hp hm.sub hmass
    (hf.mono fun n h => ⟨hg₁ n h,hg₂ n h⟩) i j hij hp' heps hsm
  exact ⟨T,_,ht,hm.restrict (ht.mono fun _ h => h.sub),hm',hsm'⟩

theorem collision_cost {U : Ultrafilter ℕ} {l : ℕ} {P A B Z Q : Clouds} {X : Heights}
    {m t δ r : ℝ} (ht : Triad U l B Z Q) (hp : BoundedSize U P) (hb : Subcloud U B P)
    (ha : Subcloud U A P) (hz : Subcloud U Z P) (hm : 0 ≤ m) (ht' : 0 ≤ t)
    (hx : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, 0 < X n p ∧ X n p < 1)
    (hpeak : ∀ᶠ n in (U : Filter ℕ), ∀ y : ℝ, |y| ≤ 1 →
      (((P n).filter fun p => |X n p - y| ≤ δ).card : ℝ) ≤ 2*m*n)
    (hdiff : ∀ᶠ n in (U : Filter ℕ), ∀ y : ℝ, |y| ≤ 1 →
      (((P n \ A n).filter fun p => |X n p - y| ≤ r).card : ℝ) ≤ t*n)
    (hclose : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ B n, ∀ z ∈ Z n, ∀ q ∈ Q n,
      z ∈ openSegment ℝ p q → |X n z-X n p| ≤ min δ r) :
    triMass U B Z Q ≤ l*(2*m)*mass U A + l*t*mass U P := by
  classical
  let D : Clouds := fun n => B n ∩ A n
  let E : Clouds := fun n => B n \ A n
  have hd : Subcloud U D B := sub_inter_left _ _ _
  have he : Subcloud U E B := Eventually.of_forall fun _ => sdiff_subset
  have hsplit : triMass U B Z Q ≤ triMass U D Z Q + triMass U E Z Q := by
    apply divide_triMass ht hd (sub_refl _ _) (sub_refl _ _) he (sub_refl _ _) (sub_refl _ _)
    apply Eventually.of_forall
    intro n p h z hh q hq _
    by_cases hv : p ∈ A n
    · exact Or.inl ⟨mem_inter.mpr ⟨h,hv⟩,hh,hq⟩
    · exact Or.inr ⟨mem_sdiff.mpr ⟨h,hv⟩,hh,hq⟩
  have hx' : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, |X n p| ≤ 1 := by
    filter_upwards [hx] with n h p hpn
    rw [abs_of_pos (h p hpn).1]
    exact (h p hpn).2.le
  apply hsplit.trans
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mass_mono (sub_inter_right U B A) (hp.mono ha)) (by positivity))
    apply triMass_fiber_left (ht.mono hd (sub_refl _ _) (sub_refl _ _))
        (F := fun n p => (P n).filter fun z => |X n z-X n p| ≤ δ)
    · filter_upwards [hd,hb,hx',hpeak] with n u v w h p hpn using h _ (w _ (v (u hpn)))
    · filter_upwards [hd,hz,hclose] with n u v h p hpn z hzn q hqn hs using
        mem_filter.mpr ⟨v hzn, (le_min_iff.mp (h p (u hpn) z hzn q hqn hs)).1⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_mono hz hp) (by positivity))
    apply triMass_fiber (ht.mono he (sub_refl _ _) (sub_refl _ _))
        (F := fun n z => (P n \ A n).filter fun p => |X n p-X n z| ≤ r)
    · filter_upwards [hz,hx',hdiff] with n v w h z hzn using h _ (w _ (v hzn))
    · filter_upwards [hb,hclose] with n u h p hpn z hzn q hqn hs
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hpn
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨u h₁,h₂⟩, by
        rw [abs_sub_comm]; exact (le_min_iff.mp (h p h₁ z hzn q hqn hs)).2⟩

end BLBC
