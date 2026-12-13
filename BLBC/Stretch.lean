import BLBC.Stripes

namespace BLBC
open Filter Finset

def Stretch (U : Ultrafilter ℕ) (P : Clouds) (X : Heights) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ H : ℕ, 1 ≤ H →
    ∀ᶠ n in (U : Filter ℕ), ∀ w : ℕ, 8*w ≤ (P n).card → (P n).card ≤ 16*w →
      ∀ x ∈ P n, ∀ y ∈ P n, posRank (P n) (X n) x = 2*w → posRank (P n) (X n) y = 3*w →
      ∀ d : ℝ, 0 < d → H * ((rankWindow (P n) (X n) 0 (2*w)).filter
        fun p => d ≤ X n p ∧ X n p ≤ K * (X n y / X n x)^2 * d).card ≤ (P n).card

def ScaleSparse (P : Cloud) (X : Point → ℝ) (K : ℝ) (L : ℕ) : Prop :=
  ∀ d : ℝ, 0 < d → (P.filter fun p => d ≤ X p ∧ X p ≤ K*d).card ≤ L

theorem pos_le {P : Cloud} {X : Point → ℝ} {p q : Point} (h : X p ≤ X q) :
    posRank P X p ≤ posRank P X q :=
  card_le_card fun _ hg => mem_filter.mpr ⟨(mem_filter.mp hg).1,(mem_filter.mp hg).2.trans h⟩

theorem pos_lt_ev {P : Cloud} {X : Point → ℝ} {p q : Point}
    (h : posRank P X p < posRank P X q) : X p < X q :=
  lt_of_not_ge fun he => (not_le.mpr h) (pos_le he)

theorem pos_bounds {P : Cloud} {X : Point → ℝ} {p : Point} (h : p ∈ P) :
    0 < posRank P X p ∧ posRank P X p ≤ P.card :=
  ⟨card_pos.mpr ⟨p,mem_filter.mpr ⟨h,le_rfl⟩⟩, card_filter_le _ _⟩

theorem pos_at {P : Cloud} {X : Point → ℝ} (hi : Set.InjOn X (P : Set Point))
    (i : ℕ) (h : 1 ≤ i) (hh : i ≤ P.card) : ∃ p ∈ P, posRank P X p = i := by
  have hs := rankWindow_card hi (show i-1 ≤ i by omega) hh
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (rankWindow P X (i-1) i).card by omega)
  obtain ⟨a,b,c⟩ := mem_rankWindow.mp hp
  exact ⟨p,a,by omega⟩

end BLBC
