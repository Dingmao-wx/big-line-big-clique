import BLBC.SampleEdges
import BLBC.OuterConstants
import BLBC.RelativeFlat

open Filter Finset
namespace BLBC

theorem ScaleSparse.mono {P : Cloud} {X : Point → ℝ} {C D : ℝ} {L K : ℕ}
    (h : ScaleSparse P X C L) (hd : D ≤ C) (hk : L ≤ K) : ScaleSparse P X D K := by
  intro d hp
  apply le_trans _ ((h d hp).trans hk)
  apply card_le_card
  intro p hpn
  obtain ⟨a,b,c⟩ := mem_filter.mp hpn
  exact mem_filter.mpr ⟨a,b,c.trans (mul_le_mul_of_nonneg_right hd hp.le)⟩

theorem Colorful.mono {P : Cloud} {X Y : Point → ℝ} {F m t : ℕ}
    (h : Colorful P X Y F m) (ht : m ≤ t) : Colorful P X Y F t :=
  fun i j hij hj => h i j ((Nat.add_le_add_left ht i).trans hij) hj

theorem sparse_size {U : Ultrafilter ℕ} {P : Clouds} {X : Heights}
    (h : Dispersed U P X) (hl : Large U P) {T : ℝ} (ht : 0 < T) (K : ℕ) (hk : 1 ≤ K) :
    ∀ᶠ n in (U : Filter ℕ), ScaleSparse (P n) (X n) T ((P n).card/K) := by
  obtain ⟨c,hc⟩ := hl
  have hK : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have hden : 0 < ((c:ℝ)+1)*K := by positivity
  filter_upwards [hc,h T (1/(((c:ℝ)+1)*K)) ht (by positivity)] with n hn hs d hd
  have hcnt := hs d hd
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hden] at hcnt
  let W := (P n).filter fun p => d ≤ X n p ∧ X n p ≤ T*d
  have hnat : W.card*((c+1)*K) ≤ n := by exact_mod_cast hcnt
  apply (Nat.le_div_iff_mul_le hk).mpr
  apply le_of_mul_le_mul_left _ (Nat.succ_pos c)
  calc
    _ = W.card*((c+1)*K) := by change (c+1)*(W.card*K) = _; ring
    _ ≤ n := hnat
    _ ≤ c*(P n).card := hn
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem no_stretch {U : Ultrafilter ℕ} {P : Clouds} {X Y : Heights} {k l F : ℕ} {M : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop) (hl : 1 ≤ l) (ih : Threshold k l)
    (h : Striped U (k+1) l P X Y F M) (hst : Stretch U P X) : False := by
  obtain ⟨n₀,hn₀⟩ := ih
  let N := n₀+1
  have hn : 1 ≤ N := Nat.succ_pos _
  have ih' : ∀ S : Cloud, N ≤ S.card → BigLine S l ∨ BigClique S k :=
    fun S hh => hn₀ S ((Nat.le_succ _).trans hh)
  obtain ⟨s,R,K,hs,hr,hk,hquota⟩ := outer_constants hl hn h.hF
  let D := 8*(R*s)
  have hD : 1 ≤ D := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hs)
  have hDK : 1 ≤ D*K := Nat.mul_pos hD (by omega)
  have hM := h.hM
  have hpow : 1 ≤ (16*M)^2 := by nlinarith
  have hH : 1 ≤ 8*s^2 := Nat.mul_pos (by decide) (pow_pos hs _)
  have hlarge := h.large.card_ge hU ((2*F*N+1)*D)
  have hsp := sparse_size h.spread h.large (by linarith : 0 < 16*M) (D*K) hDK
  have hh := hst _ hpow _ hH
  suffices goal : ∀ᶠ _n in (U : Filter ℕ), False from goal.exists.choose_spec
  filter_upwards [h.bad,h.aff,h.inj,h.affY,h.color D hD,h.pos,h.boundY,hsp,hh,hlarge]
    with n hb hx hi hy hc hp hbd hnsp hsn hbig
  let m := (P n).card
  let u := m / D
  let w := R*s*u
  let L := m/(D*K)
  have hmin : 2*F*N+1 ≤ u := (Nat.le_div_iff_mul_le hD).mpr hbig
  have hu : 1 ≤ u := by omega
  have hLu : K*L ≤ u := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K)).mp (by rw [Nat.div_div_eq_div_mul])
  have hlu : L ≤ u := le_trans (by simpa using Nat.mul_le_mul_right L (by omega : 1 ≤ K)) hLu
  have hw : 8*s*u ≤ w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)
  have heq : 8*w = D*u := by unfold w D; ring
  have hlow : 8*w ≤ m := heq.le.trans (Nat.mul_div_le _ _)
  have hhigh : m ≤ 16*w := by
    have hm : m < (u+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self u)
    have he := Nat.mul_le_mul_right D (show u+1 ≤ 2*u by omega)
    rw [show 2*u*D = 16*w by rw [mul_assoc, mul_comm u D, ← heq]; ring] at he
    omega
  apply sample_edges ih' hb hx hi hy hc hp hM hbd hnsp hu hs hw hlow hlu
  · intro a b e
    exact hquota m w u L a b e hu rfl hhigh hLu (by omega)
  · exact hsn w hlow hhigh

end BLBC
