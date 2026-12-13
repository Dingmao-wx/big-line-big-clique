import BLBC.Mass
import BLBC.TripleBulk

noncomputable section

open Filter Topology Finset Classical

namespace BLBC

/-- The limiting number of blocker triples divided by the square of the index. -/
noncomputable def triMass (U : Ultrafilter ℕ) (A B C : Clouds) : ℝ :=
  limUnder (U : Filter ℕ) (fun n => (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2)

structure Triad (U : Ultrafilter ℕ) (l : ℕ) (A B C : Clouds) : Prop where
  ha : BoundedSize U A
  hb : BoundedSize U B
  hc : BoundedSize U C
  dis : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (C n)
  line : ∀ᶠ n in (U : Filter ℕ), ¬ BigLine (A n ∪ B n ∪ C n) l

theorem Triad.mono {U : Ultrafilter ℕ} {l : ℕ} {A B C A' B' C' : Clouds}
    (ht : Triad U l A B C) (h₁ : Subcloud U A' A) (h₂ : Subcloud U B' B)
    (h₃ : Subcloud U C' C) : Triad U l A' B' C' := by
  refine ⟨ht.ha.mono h₁, ht.hb.mono h₂, ht.hc.mono h₃, ?_, ?_⟩
  · filter_upwards [ht.dis, h₁, h₃] with n hdis hA hC
    exact (hdis.mono_left hA).mono_right hC
  · filter_upwards [ht.line, h₁, h₂, h₃] with n hline hA hB hC
    rintro ⟨a, b, c, S, hab, hsub, hcard, hS⟩
    exact hline ⟨a, b, c, S, hab, hsub.trans (union_subset_union (union_subset_union hA hB) hC),
      hcard, hS⟩

private theorem blocker_count_pairs {A B C : Cloud} {l : ℕ} (hd : Disjoint A C)
    (hl : ¬ BigLine (A ∪ B ∪ C) l) :
    blockerTripleCount A B C ≤ l * A.card * B.card ∧
    blockerTripleCount A B C ≤ l * A.card * C.card ∧
    blockerTripleCount A B C ≤ l * B.card * C.card := by
  let T := (A ×ˢ B ×ˢ C).filter (fun t : PointTriple => t.2.1 ∈ openSegment ℝ t.1 t.2.2)
  let swap (t : PointTriple) : PointTriple := (t.1, t.2.2, t.2.1)
  let R := T.image swap
  have hcard : R.card = blockerTripleCount A B C := by
    apply card_image_of_injective
    intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj h₂
    exact Prod.ext h₁ (Prod.ext h₄ h₃)
  have hgeom (t : PointTriple) (ht : t ∈ R) :
      t.1 ∈ A ∧ t.2.1 ∈ C ∧ t.2.2 ∈ B ∧ t.2.2 ∈ openSegment ℝ t.1 t.2.1 := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨hprod, hseg⟩ := mem_filter.mp hs
    obtain ⟨hp, hrest⟩ := mem_product.mp hprod
    obtain ⟨hz, hq⟩ := mem_product.mp hrest
    exact ⟨hp, hq, hz, hseg⟩
  have htri (t : PointTriple) (ht : t ∈ R) : CollinearTripleIn (A ∪ B ∪ C) t := by
    obtain ⟨hp, hq, hz, hseg⟩ := hgeom t ht
    have hpq : t.1 ≠ t.2.1 := fun e => Finset.disjoint_left.mp hd hp (e.symm ▸ hq)
    exact collinearTripleIn_of_blocker (mem_union_left _ (mem_union_left _ hp))
      (mem_union_right _ hq) (mem_union_left _ (mem_union_right _ hz)) hpq hseg
  have bound (i j : Fin 3) (hij : i ≠ j) (D E : Cloud)
      (hR : ∀ t ∈ R, triplePoint t i ∈ D ∧ triplePoint t j ∈ E) :
      R.card ≤ l * D.card * E.card := by
    have heq : R.filter (fun t => triplePoint t i ∈ D ∧ triplePoint t j ∈ E) = R :=
      filter_eq_self.mpr hR
    have h := triple_marginal_card_le hl htri hij D E
    rw [heq] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le l 3)))
  rw [← hcard]
  exact ⟨bound 0 2 (by decide) A B (fun t ht => ⟨(hgeom t ht).1, (hgeom t ht).2.2.1⟩),
    bound 0 1 (by decide) A C (fun t ht => ⟨(hgeom t ht).1, (hgeom t ht).2.1⟩),
    bound 2 1 (by decide) B C (fun t ht => ⟨(hgeom t ht).2.2.1, (hgeom t ht).2.1⟩)⟩

private theorem normalize_pair_le {q l a b n : ℕ} (h : q ≤ l * a * b) :
    (q : ℝ) / (n : ℝ) ^ 2 ≤ (l : ℝ) * ((a : ℝ) / n) * ((b : ℝ) / n) := by
  calc
    _ ≤ ((l : ℝ) * a * b) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
    _ = _ := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hne, pow_two]

private theorem tri_mass_eventual_pairs {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) :
    ∀ᶠ n in (U : Filter ℕ),
      (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2 ≤
        (l : ℝ) * ((A n).card / (n : ℝ)) * ((B n).card / (n : ℝ)) ∧
      (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2 ≤
        (l : ℝ) * ((A n).card / (n : ℝ)) * ((C n).card / (n : ℝ)) ∧
      (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2 ≤
        (l : ℝ) * ((B n).card / (n : ℝ)) * ((C n).card / (n : ℝ)) := by
  filter_upwards [ht.dis, ht.line] with n hdis hline
  obtain ⟨hAB, hAC, hBC⟩ := blocker_count_pairs hdis hline
  exact ⟨normalize_pair_le hAB, normalize_pair_le hAC, normalize_pair_le hBC⟩

private theorem normalize_card_le {a b n : ℕ} (h : a ≤ b * n) :
    (a : ℝ) / (n : ℝ) ≤ (b : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
    exact_mod_cast h

theorem triMass_tendsto {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) :
    Tendsto (fun n => (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2)
      (U : Filter ℕ) (𝓝 (triMass U A B C)) := by
  obtain ⟨a, ha⟩ := ht.ha
  obtain ⟨b, hb⟩ := ht.hb
  have hbounded : ∀ᶠ n in (U : Filter ℕ),
      0 ≤ (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2 ∧
      (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2 ≤ (l : ℝ) * a * b := by
    filter_upwards [ha, hb, tri_mass_eventual_pairs ht] with n haₙ hbₙ h
    refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg _), h.1.trans ?_⟩
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (normalize_card_le haₙ) (Nat.cast_nonneg _)
    · exact normalize_card_le hbₙ
    · positivity
    · positivity
  obtain ⟨x, _, _, hx⟩ := ultra_converge hbounded
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem triMass_nonneg {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) : 0 ≤ triMass U A B C :=
  ge_of_tendsto' (triMass_tendsto ht) (fun _ => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem triMass_pos_iff {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (hU : (U : Filter ℕ) ≤ atTop) (ht : Triad U l A B C) :
    0 < triMass U A B C ↔ DenseTriples U A B C := by
  have hindex : ∀ᶠ n in (U : Filter ℕ), 1 ≤ n := (eventually_ge_atTop 1).filter_mono hU
  constructor
  · intro hpos
    have hhalf : 0 < triMass U A B C / 2 := by positivity
    have hnear : ∀ᶠ n in (U : Filter ℕ), triMass U A B C / 2 <
        (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2 :=
      (triMass_tendsto ht).eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨c, hc⟩ := exists_nat_gt (1 / (triMass U A B C / 2))
    have hscale : 1 < (c : ℝ) * (triMass U A B C / 2) := (div_lt_iff₀ hhalf).mp hc
    refine ⟨c, ?_⟩
    filter_upwards [hnear, hindex] with n hn hnp
    have hscaled : 1 ≤ (c : ℝ) * ((blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2) :=
      hscale.le.trans (mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg _))
    rw [← mul_div_assoc] at hscaled
    have hreal := (le_div_iff₀ (pow_pos (show 0 < (n : ℝ) by exact_mod_cast hnp) 2)).mp hscaled
    rw [one_mul] at hreal
    exact_mod_cast hreal
  · rintro ⟨c, hc⟩
    have hcp : 0 < (c : ℝ) + 1 := by positivity
    have hlo : ∀ᶠ n in (U : Filter ℕ), 1 / ((c : ℝ) + 1) ≤
        (blockerTripleCount (A n) (B n) (C n) : ℝ) / (n : ℝ) ^ 2 := by
      filter_upwards [hc, hindex] with n hn hnp
      have hreal : (n : ℝ) ^ 2 ≤ (c : ℝ) * (blockerTripleCount (A n) (B n) (C n) : ℝ) :=
        by exact_mod_cast hn
      have hbound : (n : ℝ) ^ 2 ≤ (blockerTripleCount (A n) (B n) (C n) : ℝ) * ((c : ℝ) + 1) := by
        rw [mul_comm]
        exact hreal.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      have hnp' : 0 < (n : ℝ) ^ 2 := pow_pos (by exact_mod_cast hnp) 2
      exact (div_le_div_iff₀ hcp hnp').mpr (by simpa only [one_mul] using hbound)
    exact (one_div_pos.mpr hcp).trans_le (ge_of_tendsto (triMass_tendsto ht) hlo)

theorem triMass_pairs {U : Ultrafilter ℕ} {l : ℕ} {A B C : Clouds}
    (ht : Triad U l A B C) :
    triMass U A B C ≤ l * mass U A * mass U B ∧
      triMass U A B C ≤ l * mass U A * mass U C ∧
      triMass U A B C ≤ l * mass U B * mass U C := by
  have hT := triMass_tendsto ht
  have hA := mass_tendsto ht.ha
  have hB := mass_tendsto ht.hb
  have hC := mass_tendsto ht.hc
  have h := tri_mass_eventual_pairs ht
  exact ⟨le_of_tendsto_of_tendsto hT ((hA.const_mul (l : ℝ)).mul hB) (h.mono (fun _ h => h.1)),
    le_of_tendsto_of_tendsto hT ((hA.const_mul (l : ℝ)).mul hC) (h.mono (fun _ h => h.2.1)),
    le_of_tendsto_of_tendsto hT ((hB.const_mul (l : ℝ)).mul hC) (h.mono (fun _ h => h.2.2))⟩

end BLBC


