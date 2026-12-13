import BLBC.Divide
import BLBC.RankWindow
import BLBC.Untie

open Filter Finset
namespace BLBC

structure Mixture (U : Ultrafilter ℕ) (P A : Clouds) (f : Heights) : Prop where
  sub : Subcloud U A P
  diffuse : ¬ HasCluster U (fun n => P n \ A n) f
  atoms : ∀ E : Clouds, Large U E → Subcloud U E A → HasCluster U E f

theorem split_mixture {U : Ultrafilter ℕ} {P : Clouds} {f : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (hat : HasCluster U P f)
    {E : Clouds} (he : Large U E) (hes : Subcloud U E P) (hd : ¬ HasCluster U E f) :
    ∃ A : Clouds, Mixture U P A f ∧ 0 < mass U A ∧ Large U (fun n => P n \ A n) := by
  classical
  obtain ⟨D,hD,hnd,hf⟩ := split_mass hU hp f
  let A : Clouds := fun n => P n \ D n
  have ha : Subcloud U A P := Eventually.of_forall fun _ => sdiff_subset
  have hd' : ¬ HasCluster U (fun n => P n \ A n) f := by
    apply no_cluster_subcloud hnd
    apply Eventually.of_forall
    intro n p h
    obtain ⟨hp',hnot⟩ := mem_sdiff.mp h
    exact Classical.byContradiction fun hn => hnot (mem_sdiff.mpr ⟨hp',hn⟩)
  refine ⟨A,⟨ha,hd',hf⟩,?_,?_⟩
  · obtain ⟨B,hb,hs,x,hx⟩ := hat
    exact ((mass_pos_iff hU (hp.mono hs)).mpr hb).trans_le (cluster_in_atoms hU hp ha hs hd' hx)
  · by_contra h
    have hsub := sub_inter_right U E A
    have hna : ¬ Large U (fun n => E n ∩ A n) :=
      fun ht => no_cluster_subcloud hd (sub_inter_left U E A) (hf _ ht hsub)
    obtain ⟨c,hc⟩ := he
    have hsmall (S : Clouds) (hn : ¬ Large U S) : ∀ᶠ n in (U : Filter ℕ),
        (2*c)*(S n).card < n := by
      have hn' : ¬ ∀ᶠ n in (U : Filter ℕ), n ≤ (2*c)*(S n).card := fun h' => hn ⟨_,h'⟩
      simpa only [not_le] using (Ultrafilter.eventually_not.mpr hn')
    obtain ⟨n,hn,hs,h₃,h₄⟩ := (hc.and (hes.and ((hsmall _ hna).and (hsmall _ h)))).exists
    have hcov : E n ⊆ (E n ∩ A n) ∪ (P n \ A n) := by
      intro p hpn
      by_cases hh : p ∈ A n
      · exact mem_union_left _ (mem_inter.mpr ⟨hpn,hh⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hs hpn,hh⟩)
    have hle := hn.trans (Nat.mul_le_mul_left _ ((card_le_card hcov).trans (card_union_le _ _)))
    rw [Nat.mul_add] at hle
    rw [Nat.mul_assoc] at h₃ h₄
    omega

theorem Mixture.restrict {U : Ultrafilter ℕ} {P A Q : Clouds} {f : Heights}
    (h : Mixture U P A f) (hs : Subcloud U Q P) :
    Mixture U Q (fun n => Q n ∩ A n) f := by
  refine ⟨sub_inter_left _ _ _,no_cluster_subcloud h.diffuse ?_,?_⟩
  · filter_upwards [hs] with n hn p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨hn h₁,fun hh => h₂ (mem_inter.mpr ⟨h₁,hh⟩)⟩
  · intro E he hE
    exact h.atoms E he (hE.trans (sub_inter_right _ _ _))

theorem positive_window {U : Ultrafilter ℕ} {P A : Clouds} {g : Heights}
    (hU : (U : Filter ℕ) ≤ atTop) (hp : BoundedSize U P) (ha : Subcloud U A P)
    (hm : 0 < mass U A) (hg : ∀ᶠ n in (U : Filter ℕ),
      AffCoord (g n) ∧ Set.InjOn (g n) (P n : Set Point))
    (i j : ℕ → ℕ) (hij : ∀ᶠ n in (U : Filter ℕ), i n ≤ j n ∧ j n ≤ (P n).card)
    (hpos : 0 < mass U (fun n => rankWindow (P n) (g n) (i n) (j n)))
    {ε : ℝ} (he : 0 < ε)
    (hsmall : mass U (fun n => rankWindow (P n) (g n) (i n) (j n) ∩ A n) ≤
      ε * mass U (fun n => rankWindow (P n) (g n) (i n) (j n))) :
    ∃ T : Clouds, (∀ᶠ n in (U : Filter ℕ), ClosedIn (T n) (P n)) ∧
      0 < mass U (fun n => T n ∩ A n) ∧ mass U (fun n => T n ∩ A n) ≤ ε * mass U T := by
  let S : Clouds := fun n => rankWindow (P n) (g n) (i n) (j n)
  have hs : Subcloud U S P := Eventually.of_forall fun _ => rankWindow_subset _ _ _ _
  rcases (mass_nonneg ((hp.mono hs).mono (sub_inter_left U S A))).eq_or_lt with hz|hlt
  · obtain ⟨T,hst,ht,h₁,h₂⟩ := extend_window hU hp hg ha i j hij hpos hz.symm hm (mul_pos he hpos)
    exact ⟨T,ht,h₁,h₂.trans (mul_le_mul_of_nonneg_left
      (mass_mono hst (hp.mono (ht.mono fun _ h => h.sub))) he.le)⟩
  · exact ⟨S,hg.mono (fun _ h => rankWindow_closed h.1 _ _),hlt,hsmall⟩

end BLBC
