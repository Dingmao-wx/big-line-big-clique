import BLBC.Bulk
import BLBC.Squash

noncomputable section

open Filter Finset

namespace BLBC

private theorem large_image {U : Ultrafilter ℕ} {A P : Clouds} {e : ℕ → Point → Point}
    (ha : Large U A) (hs : Subcloud U A P)
    (he : ∀ᶠ n in (U : Filter ℕ), Set.InjOn (e n) (P n : Set Point)) :
    Large U (fun n => (A n).image (e n)) := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, ?_⟩
  filter_upwards [hc, hs, he] with n hn hs' he'
  rwa [card_image_of_injOn (he'.mono hs')]

/-- A divergent positive tail produces a cluster at 1 under the projective
squash. Bounded large subclouds inherit a cluster in the original coordinate. -/
theorem mixed_squash {k l : ℕ} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hm : MixedFree k l) {P A D : Clouds} {f : Heights} (hp : BoundedSize U P)
    (hb : ∀ᶠ n in (U : Filter ℕ), Bad (P n) k l)
    (hf : ∀ᶠ n in (U : Filter ℕ), AffCoord (f n))
    (ha : Large U A) (hs : Subcloud U A P) (hd : Large U D) (ht : Subcloud U D P)
    (hdiv : ∀ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ A n, M ≤ f n p)
    (hpos : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ P n, 0 < f n p)
    (hbd : ∃ M : ℝ, ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ D n, f n p ≤ M) :
    HasCluster U D f := by
  classical
  have hex (n : ℕ) : ∃ (e : Point → Point) (g : Point → ℝ),
      (Bad (P n) k l ∧ AffCoord (f n) ∧ (∀ p ∈ P n, 0 < f n p)) →
      Set.InjOn e (P n : Set Point) ∧ Bad ((P n).image e) k l ∧ AffCoord g ∧
        ∀ p, g (e p) = f n p / (1 + f n p) := by
    by_cases hn : Bad (P n) k l ∧ AffCoord (f n) ∧ (∀ p ∈ P n, 0 < f n p)
    · obtain ⟨e, g, hg⟩ := squash_bad_map hn.1 hn.2.1 hn.2.2 zero_lt_one
      exact ⟨e, g, fun _ => hg⟩
    · exact ⟨id, fun _ => 0, fun h => (hn h).elim⟩
  choose e g heg using hex
  have hmap : ∀ᶠ n in (U : Filter ℕ),
      Set.InjOn (e n) (P n : Set Point) ∧ Bad ((P n).image (e n)) k l ∧ AffCoord (g n) ∧
        ∀ p, g n (e n p) = f n p / (1 + f n p) := by
    filter_upwards [hb, hf, hpos] with n hnb hnf hnp
    exact heg n ⟨hnb, hnf, hnp⟩
  let Q : Clouds := fun n => (P n).image (e n)
  let A' : Clouds := fun n => (A n).image (e n)
  let D' : Clouds := fun n => (D n).image (e n)
  have hinj := hmap.mono (fun _ h => h.1)
  have hQbd : BoundedSize U Q := by
    obtain ⟨c, hc⟩ := hp
    exact ⟨c, hc.mono fun _ hn => card_image_le.trans hn⟩
  have hQbad : ∀ᶠ n in (U : Filter ℕ), Bad (Q n) k l := hmap.mono fun _ h => h.2.1
  have hg : ∀ᶠ n in (U : Filter ℕ), AffCoord (g n) := hmap.mono fun _ h => h.2.2.1
  have hgpos : ∀ᶠ n in (U : Filter ℕ), ∀ q ∈ Q n, 0 < g n q ∧ g n q < 1 := by
    filter_upwards [hmap, hpos] with n h hn
    intro q hq
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hq
    have hfp := hn p hp'
    have hden : 0 < 1 + f n p := add_pos zero_lt_one hfp
    rw [h.2.2.2 p]
    exact ⟨div_pos hfp hden, (div_lt_iff₀ hden).mpr (by linarith)⟩
  have hAcluster : HasCluster U Q g := by
    refine ⟨A', large_image ha hs hinj, hs.mono (fun _ h => image_subset_image h), 1, ?_⟩
    intro ε hε
    filter_upwards [hmap, hs, hpos, hdiv (1 / ε)] with n h hsub hnp hnd
    intro q hq
    obtain ⟨p, hp', rfl⟩ := mem_image.mp hq
    have hfp := hnp p (hsub hp')
    have hden : 0 < 1 + f n p := add_pos zero_lt_one hfp
    have heq : f n p / (1 + f n p) - 1 = -(1 / (1 + f n p)) := by
      field_simp [hden.ne']
    rw [h.2.2.2 p, heq, abs_neg, abs_of_pos (one_div_pos.mpr hden)]
    have hmul := (div_le_iff₀ hε).mp (hnd p hp')
    exact (div_le_iff₀ hden).mpr (by nlinarith only [hε, hmul])
  have hD'sub : Subcloud U D' Q := ht.mono fun _ h => image_subset_image h
  obtain ⟨Y, hYL, hYS, x, hx⟩ :=
    hm U hU Q hQbd hQbad g hg hgpos hAcluster D' (large_image hd ht hinj) hD'sub
  let C : Clouds := fun n => (D n).filter (fun p => e n p ∈ Y n)
  have hCL : Large U C := by
    obtain ⟨c, hc⟩ := hYL
    refine ⟨c, ?_⟩
    filter_upwards [hc, hYS] with n hn hsub
    have hcovered : Y n ⊆ (C n).image (e n) := by
      intro y hy
      obtain ⟨p, hp', he'⟩ := mem_image.mp (hsub hy)
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp', he' ▸ hy⟩, he'⟩
    exact hn.trans (Nat.mul_le_mul_left _ ((card_le_card hcovered).trans card_image_le))
  have hCne : ∀ᶠ n in (U : Filter ℕ), (C n).Nonempty := by
    obtain ⟨c, hc⟩ := hCL
    filter_upwards [hc, (eventually_ge_atTop (1 : ℕ)).filter_mono hU] with n hn hn'
    apply card_pos.mp (Nat.pos_of_ne_zero ?_)
    intro h
    rw [h, mul_zero] at hn
    omega
  obtain ⟨M₀, hM₀⟩ := hbd
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hvalue : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ C n,
      0 < f n p ∧ f n p ≤ M ∧ g n (e n p) = f n p / (1 + f n p) := by
    filter_upwards [hmap, hpos, ht, hM₀] with n h hnp hsub hnM
    intro p hp'
    have hd' := (mem_filter.mp hp').1
    exact ⟨hnp p (hsub hd'), (hnM p hd').trans (le_max_left _ _), h.2.2.2 p⟩
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in (U : Filter ℕ),
      ∀ p ∈ C n, |g n (e n p) - x| ≤ ε :=
    (hx ε hε).mono fun _ hn p hp' => hn (e _ p) (mem_filter.mp hp').2
  have hcap : ∀ᶠ n in (U : Filter ℕ), ∀ p ∈ C n, g n (e n p) ≤ M / (1 + M) := by
    filter_upwards [hvalue] with n hn
    intro p hp'
    obtain ⟨hfp, hle, heq⟩ := hn p hp'
    rw [heq]
    exact (div_le_div_iff₀ (add_pos zero_lt_one hfp) (add_pos zero_lt_one hM)).mpr
      (by nlinarith only [hle])
  have hxcap : x ≤ M / (1 + M) := by
    apply le_of_not_gt
    intro hgt
    let r := (x - M / (1 + M)) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hgt)
    obtain ⟨n, hn, hncap, hnnear⟩ := (hCne.and (hcap.and (hnear r hr))).exists
    obtain ⟨p, hp'⟩ := hn
    have hl := (abs_le.mp (hnnear p hp')).1
    dsimp only [r] at hl
    linarith only [hl, hncap p hp', hgt]
  have hxone : x < 1 := hxcap.trans_lt ((div_lt_iff₀ (add_pos zero_lt_one hM)).mpr (by linarith))
  let L := (1 + M) / (1 - x)
  have hL : 0 < L := div_pos (add_pos zero_lt_one hM) (sub_pos.mpr hxone)
  refine ⟨C, hCL, Eventually.of_forall (fun _ => filter_subset _ _), x / (1 - x), ?_⟩
  intro ε hε
  filter_upwards [hvalue, hnear (ε / L) (div_pos hε hL)] with n hv hn
  intro p hp'
  obtain ⟨hfp, hle, heq⟩ := hv p hp'
  have haDen : 0 < 1 + f n p := add_pos zero_lt_one hfp
  have hxDen : 0 < 1 - x := sub_pos.mpr hxone
  have hratio : 0 < (1 + f n p) / (1 - x) := div_pos haDen hxDen
  have hratio_le : (1 + f n p) / (1 - x) ≤ L :=
    div_le_div_of_nonneg_right (add_le_add_left hle 1) hxDen.le
  have hback : f n p - x / (1 - x) = (g n (e n p) - x) * ((1 + f n p) / (1 - x)) := by
    rw [heq]
    field_simp [haDen.ne', hxDen.ne']
    ring
  rw [hback, abs_mul, abs_of_pos hratio]
  exact (mul_le_mul (hn p hp') hratio_le hratio.le (div_pos hε hL).le).trans_eq
    (div_mul_cancel₀ ε hL.ne')

end BLBC
