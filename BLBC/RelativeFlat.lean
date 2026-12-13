import BLBC.RefineTriple
import BLBC.BandExtract
import BLBC.Horizontal

open Filter Finset
namespace BLBC

def RelativeFlat (U : Ultrafilter ℕ) (A : Clouds) (f : Heights) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, ∀ q ∈ A n,
    |f n p - f n q| ≤ ε * f n q

theorem RelativeFlat.mono {U : Ultrafilter ℕ} {A B : Clouds} {f : Heights}
    (h : RelativeFlat U A f) (hg : Subcloud U B A) : RelativeFlat U B f := by
  intro ε he
  filter_upwards [h ε he,hg] with n hn hs using fun p hp q hq => hn p (hs hp) q (hs hq)

theorem Large.card_ge {U : Ultrafilter ℕ} {D : Clouds} (hd : Large U D)
    (hU : (U : Filter ℕ) ≤ atTop) (N : ℕ) : ∀ᶠ n in (U : Filter ℕ), N ≤ (D n).card := by
  obtain ⟨c,hc⟩ := hd
  filter_upwards [hc,hU (eventually_ge_atTop (c*N+1))] with n hn hge
  by_contra! h
  have := Nat.mul_le_mul_left c h.le
  omega

theorem relative_flat_refines {U : Ultrafilter ℕ} {A : Clouds} {f : Heights} {k l : ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hns : NoSpread k l)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (A n) k l) (hp : BoundedSize U A)
    (hat : AtomicOn U A) (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n))
    (hpos : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, 0 < f n p) :
    Refines U A (fun E => RelativeFlat U E f) := by
  classical
  intro D hd hda
  obtain ⟨K,hK⟩ := hp
  obtain ⟨c,hc⟩ := hd
  obtain ⟨N,C,_,_,hband⟩ := band_extract hns (K*c+1) (by omega)
  have hex : ∀ᶠ n in (U : Filter ℕ), ∃ d : ℝ, 0 < d ∧
      (D n).card ≤ C * ((D n).filter fun p => d ≤ f n p ∧ f n p ≤ 2*d).card := by
    filter_upwards [hb,hK,hc,hf,hpos,hda,(Large.card_ge (D := D) ⟨c,hc⟩ hU N)]
      with n hn hkn hcn hfn hpn hsn hN
    apply hband (A n) hn (hN.trans (card_le_card hsn)) _ hfn hpn _ hsn
    exact (hkn.trans (Nat.mul_le_mul_left K hcn)).trans (by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
  choose! d hdpos hdsize using fun n (h : ∃ d : ℝ, 0 < d ∧
    (D n).card ≤ C * ((D n).filter fun p => d ≤ f n p ∧ f n p ≤ 2*d).card) => h
  let E : Clouds := fun n => (D n).filter fun p => d n ≤ f n p ∧ f n p ≤ 2*d n
  have he : Large U E := by
    refine ⟨c*C, ?_⟩
    filter_upwards [hc,hex] with n hn hdn
    rw [Nat.mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ (hdsize n hdn))
  have hs : Subcloud U E D := Eventually.of_forall fun _ => filter_subset _ _
  let g : Heights := fun n p => f n p / d n
  have hg : ∀ᶠ n in (U : Filter ℕ), AffCoord (g n) := by
    filter_upwards [hf] with n hfn
    intro x y a b hab
    dsimp only [g]
    rw [hfn x y a b hab]
    ring
  have hbd : ∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ E n, |g n p| ≤ M := by
    refine ⟨2, ?_⟩
    filter_upwards [hex] with n hn
    intro p hpn
    have hh := (mem_filter.mp hpn).2
    have hp := hdpos n hn
    exact abs_le.mpr ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr hh.2⟩
  obtain ⟨B,hl,hsub,x,hx⟩ := hat E he (hs.trans hda) g hg hbd
  refine ⟨B,hl,hsub.trans hs,?_⟩
  intro ε hε
  filter_upwards [hx (ε/2) (by linarith),hsub,hex] with n hcl hn hdn
  intro p hp q hq
  have hdiff : |g n p - g n q| ≤ ε := by
    have h₁ := abs_le.mp (hcl p hp)
    have h₂ := abs_le.mp (hcl q hq)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hd' := hdpos n hdn
  dsimp only [g] at hdiff
  rw [← sub_div,abs_div,abs_of_pos hd'] at hdiff
  exact ((div_le_iff₀ hd').mp hdiff).trans
    (mul_le_mul_of_nonneg_left (mem_filter.mp (hn hq)).2.1 hε.le)

end BLBC
