import BLBC.Quota
import BLBC.Extremum

noncomputable section

open Filter Finset

namespace BLBC

private theorem close_band_of_clusters {U : Ultrafilter ℕ} {A D : Clouds} {f : Heights}
    {ε s t x y : ℝ} (hb : BoundedSize U A) (hp : 0 < mass U A)
    (hD : Subcloud U D A) (hm : 1 - ε < fracMass U D A)
    (hx : Clusters U A (fun _ p => p.1) x) (hy : Clusters U D f y)
    (hline : y = s * x + t) : CloseBand U A f ε s t := by
  let band : Clouds := fun n => (A n).filter (fun p => |f n p - s * p.1 - t| < 1 / 4)
  let δ : ℝ := 1 / (8 * (|s| + 1))
  have hden : 0 < 8 * (|s| + 1) := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hden
  have hsum : δ + |s| * δ = 1 / 8 := by
    dsimp only [δ]
    field_simp [hden.ne']
    ring
  have hsub : Subcloud U D band := by
    filter_upwards [hD, hx δ hδ, hy δ hδ] with n hsub hxₙ hyₙ
    intro p hp
    refine mem_filter.mpr ⟨hsub hp, ?_⟩
    have heq : f n p - s * p.1 - t = (f n p - y) - s * (p.1 - x) := by rw [hline]; ring
    rw [heq]
    calc
      _ ≤ |f n p - y| + |s * (p.1 - x)| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (f n p - y) (-(s * (p.1 - x)))
      _ ≤ δ + |s| * δ := by
        rw [abs_mul]
        exact add_le_add (hyₙ p hp) (mul_le_mul_of_nonneg_left (hxₙ p (hsub hp)) (abs_nonneg _))
      _ = 1 / 8 := hsum
      _ < 1 / 4 := by norm_num
  have hb' : BoundedSize U band := hb.mono (Eventually.of_forall (fun _ => filter_subset _ _))
  exact ((lt_div_iff₀ hp).mp hm).trans_le (mass_mono hsub hb')

private theorem clusters_half {U : Ultrafilter ℕ} {E : Clouds} {f : Heights} {k : ℝ}
    (h : Clusters U E (fun n p => 2 * f n p) k) : Clusters U E f (k / 2) := by
  intro δ hδ
  filter_upwards [h (2 * δ) (by positivity)] with n hn
  intro p hp
  have hbound := hn p hp
  change |2 * f n p - k| ≤ 2 * δ at hbound
  rw [show 2 * f n p - k = 2 * (f n p - k / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbound
  linarith

/-- Compatible principal atoms give one affine line whose quarter-width band
has the required mass in all three clouds. -/
theorem close_line {U : Ultrafilter ℕ} {A B C D E F : Clouds} {f : Heights} {ε i j k : ℝ}
    (ha : BoundedSize U A) (hb : BoundedSize U B) (hc : BoundedSize U C)
    (hpa : 0 < mass U A) (hpb : 0 < mass U B) (hpc : 0 < mass U C)
    (xa : Clusters U A (fun _ p => p.1) 0) (xb : Clusters U B (fun _ p => p.1) (1 / 2))
    (xc : Clusters U C (fun _ p => p.1) 1)
    (hd : Subcloud U D A) (he : Subcloud U E B) (hg : Subcloud U F C)
    (hm1 : 1 - ε < fracMass U D A) (hm2 : 1 - ε < fracMass U E B)
    (hm3 : 1 - ε < fracMass U F C)
    (hi : Clusters U D f i) (hj : Clusters U F f j)
    (hk : Clusters U E (fun n p => 2 * f n p) k) (h : i + j = k) :
    ∃ s t : ℝ, CloseBand U A f ε s t ∧ CloseBand U B f ε s t ∧ CloseBand U C f ε s t := by
  refine ⟨j - i, i, ?_, ?_, ?_⟩
  · exact close_band_of_clusters ha hpa hd hm1 xa hi (by ring)
  · exact close_band_of_clusters hb hpb he hm2 xb (clusters_half hk) (by linarith)
  · exact close_band_of_clusters hc hpc hg hm3 xc hj (by ring)

end BLBC
