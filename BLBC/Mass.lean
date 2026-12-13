import BLBC.Bulk
import BLBC.Diagonal

namespace BLBC
open Filter Topology

/-- The limiting count divided by the ambient index. -/
noncomputable def mass (U : Ultrafilter ℕ) (A : Clouds) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => ((A n).card : ℝ) / n)

theorem mass_tendsto {U : Ultrafilter ℕ} {A : Clouds} (hb : BoundedSize U A) :
    Tendsto (fun n => ((A n).card : ℝ) / n) (U : Filter ℕ) (𝓝 (mass U A)) := by
  obtain ⟨c, hc⟩ := hb
  have hbounded : ∀ᶠ n in (U : Filter ℕ),
      0 ≤ ((A n).card : ℝ) / n ∧ ((A n).card : ℝ) / n ≤ c := by
    filter_upwards [hc] with n hn
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp
    · apply (div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
      exact_mod_cast hn
  obtain ⟨x, _, _, hx⟩ := ultra_converge hbounded
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem mass_nonneg {U : Ultrafilter ℕ} {A : Clouds} (hb : BoundedSize U A) :
    0 ≤ mass U A :=
  ge_of_tendsto' (mass_tendsto hb) (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem mass_pos_iff {U : Ultrafilter ℕ} {A : Clouds} (hU : (U : Filter ℕ) ≤ atTop)
    (hb : BoundedSize U A) : 0 < mass U A ↔ Large U A := by
  have hindex : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := (eventually_ge_atTop 1).filter_mono hU
  constructor
  · intro hpos
    have hhalf : 0 < mass U A / 2 := by positivity
    have hnear : ∀ᶠ n in (U : Filter ℕ), mass U A / 2 < ((A n).card : ℝ) / n :=
      (mass_tendsto hb).eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨c, hc⟩ := exists_nat_gt (1 / (mass U A / 2))
    have hscale : 1 < (c : ℝ) * (mass U A / 2) := (div_lt_iff₀ hhalf).mp hc
    refine ⟨c, ?_⟩
    filter_upwards [hnear, hindex] with n hn hnp
    have hscaled : 1 ≤ (c : ℝ) * (((A n).card : ℝ) / n) := hscale.le.trans
      (mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg _))
    rw [← mul_div_assoc] at hscaled
    have hreal := (le_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hnp)).mp hscaled
    rw [one_mul] at hreal
    exact_mod_cast hreal
  · rintro ⟨c, hc⟩
    have hcp : 0 < (c : ℝ) + 1 := by positivity
    have hlo : ∀ᶠ n in (U : Filter ℕ), 1 / ((c : ℝ) + 1) ≤ ((A n).card : ℝ) / n := by
      filter_upwards [hc, hindex] with n hn hnp
      have hreal : (n : ℝ) ≤ (c : ℝ) * ((A n).card : ℝ) := by exact_mod_cast hn
      have hbound : (n : ℝ) ≤ ((A n).card : ℝ) * ((c : ℝ) + 1) := by
        rw [mul_comm]
        exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      have hnp' : 0 < (n : ℝ) := Nat.cast_pos.mpr hnp
      exact (div_le_div_iff₀ hcp hnp').mpr (by simpa only [one_mul] using hbound)
    exact (one_div_pos.mpr hcp).trans_le (ge_of_tendsto (mass_tendsto hb) hlo)

theorem mass_mono {U : Ultrafilter ℕ} {A B : Clouds} (h : Subcloud U A B)
    (hb : BoundedSize U B) : mass U A ≤ mass U B := by
  apply le_of_tendsto_of_tendsto (mass_tendsto (hb.mono h)) (mass_tendsto hb)
  filter_upwards [h] with n hn
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hn)) (Nat.cast_nonneg _)

theorem BoundedSize.union {U : Ultrafilter ℕ} {A B : Clouds}
    (ha : BoundedSize U A) (hb : BoundedSize U B) : BoundedSize U (fun n => A n ∪ B n) := by
  classical
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with n hna hnb
  rw [Nat.add_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hna hnb)

theorem mass_add {U : Ultrafilter ℕ} {A B : Clouds}
    (ha : BoundedSize U A) (hb : BoundedSize U B)
    (hdis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n)) :
    mass U (fun n => A n ∪ B n) = mass U A + mass U B := by
  classical
  have he : (fun n => ((A n).card : ℝ) / n + ((B n).card : ℝ) / n) =ᶠ[(U : Filter ℕ)]
      (fun n => ((A n ∪ B n).card : ℝ) / n) := by
    filter_upwards [hdis] with n hn
    rw [Finset.card_union_of_disjoint hn, Nat.cast_add, add_div]
  exact tendsto_nhds_unique (mass_tendsto (ha.union hb))
    (((mass_tendsto ha).add (mass_tendsto hb)).congr' he)

theorem mass_empty (U : Ultrafilter ℕ) : mass U (fun _ => ∅) = 0 := by
  have h : Tendsto (fun n : ℕ => ((∅ : Cloud).card : ℝ) / n) (U : Filter ℕ) (𝓝 (0 : ℝ)) := by
    simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  exact h.limUnder_eq

theorem mass_congr {U : Ultrafilter ℕ} {A B : Clouds} (hb : BoundedSize U B)
    (h : A =ᶠ[(U : Filter ℕ)] B) : mass U A = mass U B := by
  have hsub : Subcloud U A B := h.mono (fun _ hn => hn ▸ Finset.Subset.rfl)
  have he : (fun n => ((B n).card : ℝ) / n) =ᶠ[(U : Filter ℕ)]
      (fun n => ((A n).card : ℝ) / n) := h.mono (fun n hn => by
        change ((B n).card : ℝ) / n = ((A n).card : ℝ) / n
        rw [hn])
  exact tendsto_nhds_unique (mass_tendsto (hb.mono hsub)) ((mass_tendsto hb).congr' he)

end BLBC
