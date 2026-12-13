import BLBC.TripleMass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
noncomputable section
namespace BLBC

def fracMass (U : Ultrafilter ℕ) (D A : Clouds) := mass U D / mass U A

structure ExtremalBox (U : Ultrafilter ℕ) (l : ℕ) (A B C : Clouds) (M η : ℝ)
    : Prop extends Triad U l A B C where
  pa : 0 < mass U A
  pb : 0 < mass U B
  pc : 0 < mass U C
  pos : 0 < M
  near : (1-η)*M ≤ triMass U A B C
  box : ∀ D E F : Clouds, Subcloud U D A → Subcloud U E B → Subcloud U F C →
    triMass U D E F ≤ M * (fracMass U D A * fracMass U E B * fracMass U F C) ^ (2/3:ℝ)

theorem sub_refl (U : Ultrafilter ℕ) (A : Clouds) : Subcloud U A A :=
  Eventually.of_forall fun _ => Finset.Subset.refl _

theorem triMass_bound {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) : triMass U A B C ≤
      l * (mass U A * mass U B * mass U C) ^ (2 / 3 : ℝ) := by
  obtain ⟨hab,hac,hbc⟩ := triMass_pairs ht
  have h := triMass_nonneg ht
  have ha := mass_nonneg ht.ha
  have hb := mass_nonneg ht.hb
  have hc := mass_nonneg ht.hc
  have hpow : triMass U A B C ^ 3 ≤
      ((l:ℝ) * (mass U A * mass U B * mass U C) ^ (2 / 3 : ℝ)) ^ 3 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ mass U A * mass U B * mass U C)]
    norm_num
    calc
      _ = triMass U A B C * triMass U A B C * triMass U A B C := by ring
      _ ≤ (l * mass U A * mass U B) * (l * mass U A * mass U C) *
          (l * mass U B * mass U C) := mul_le_mul (mul_le_mul hab hac h (by positivity))
            hbc h (by positivity)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) hpow

def volume (U : Ultrafilter ℕ) (A B C : Clouds) : ℝ :=
  (mass U A * mass U B * mass U C) ^ (2/3:ℝ)

theorem extremal_box {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) (hU : (U : Filter ℕ) ≤ atTop)
    (hd : DenseTriples U A B C) {η : ℝ} (hη : 0 < η) :
    ∃ (D E F : Clouds) (M : ℝ), Subcloud U D A ∧ Subcloud U E B ∧
      Subcloud U F C ∧ ExtremalBox U l D E F M η := by
  let S : Set ℝ := {r | ∃ D E F : Clouds, Subcloud U D A ∧ Subcloud U E B ∧
    Subcloud U F C ∧ 0 < volume U D E F ∧ r = triMass U D E F / volume U D E F}
  have hv {D E F : Clouds} (ht' : Triad U l D E F) :
      0 ≤ volume U D E F := by
    unfold volume
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (mass_nonneg ht'.ha) (mass_nonneg ht'.hb))
      (mass_nonneg ht'.hc)) _
  have hT := (triMass_pos_iff hU ht).mpr hd
  have hV : 0 < volume U A B C := by
    have hl : 0 < (l:ℝ) * volume U A B C := hT.trans_le (triMass_bound ht)
    exact pos_of_mul_pos_right hl (by positivity)
  have hmem : triMass U A B C / volume U A B C ∈ S :=
    ⟨A,B,C,sub_refl _ _,sub_refl _ _,sub_refl _ _,hV,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨l,?_⟩
    rintro _ ⟨D,E,F,ha,hb,hc,hpos,rfl⟩
    exact (div_le_iff₀ hpos).mpr (triMass_bound (ht.mono ha hb hc))
  have hM : 0 < sSup S := (div_pos hT hV).trans_le (le_csSup hbd hmem)
  have hnear : (1-η) * sSup S < sSup S := by nlinarith
  obtain ⟨r,⟨D,E,F,ha,hb,hc,hpos,rfl⟩,hr⟩ :=
    exists_lt_of_lt_csSup (show S.Nonempty from ⟨_,hmem⟩) hnear
  have ht' := ht.mono ha hb hc
  have hprod : 0 < mass U D * mass U E * mass U F := by
    by_contra! hu
    have hn := mul_nonneg (mul_nonneg (mass_nonneg ht'.ha) (mass_nonneg ht'.hb)) (mass_nonneg ht'.hc)
    unfold volume at hpos
    rw [le_antisymm hu hn, Real.zero_rpow (by norm_num)] at hpos
    exact lt_irrefl _ hpos
  have hde := pos_of_mul_pos_left hprod (mass_nonneg ht'.hc)
  have hpd := pos_of_mul_pos_left hde (mass_nonneg ht'.hb)
  have hpe := pos_of_mul_pos_right hde (mass_nonneg ht'.ha)
  have hpf := pos_of_mul_pos_right hprod hde.le
  refine ⟨D,E,F,sSup S * volume U D E F,ha,hb,hc,ht',hpd,hpe,hpf,mul_pos hM hpos,?_,?_⟩
  · rw [← mul_assoc]
    exact ((lt_div_iff₀ hpos).mp hr).le
  intro X Y Z hx hy hz
  have h₁ := hx.trans ha
  have h₂ := hy.trans hb
  have h₃ := hz.trans hc
  have ht'' := ht.mono h₁ h₂ h₃
  have hvol : volume U D E F *
      (fracMass U X D * fracMass U Y E * fracMass U Z F) ^ (2/3:ℝ) = volume U X Y Z := by
    have hnn := mul_nonneg (mul_nonneg (div_nonneg (mass_nonneg ht''.ha) hpd.le)
      (div_nonneg (mass_nonneg ht''.hb) hpe.le)) (div_nonneg (mass_nonneg ht''.hc) hpf.le)
    unfold volume fracMass
    rw [← Real.mul_rpow hprod.le hnn]
    congr 1
    field_simp
  rw [mul_assoc, hvol]
  rcases (hv ht'').eq_or_lt with he|hg
  · have hle := triMass_bound ht''
    change _ ≤ (l:ℝ) * volume U X Y Z at hle
    rw [← he,mul_zero] at hle
    rw [← he,mul_zero]
    exact hle
  · exact (div_le_iff₀ hg).mp (le_csSup hbd ⟨X,Y,Z,h₁,h₂,h₃,hg,rfl⟩)

end BLBC
