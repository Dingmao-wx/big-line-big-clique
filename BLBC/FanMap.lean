import BLBC.Projective
import BLBC.Small

noncomputable section

open Finset

namespace BLBC

/-- Send the pencil through p to vertical lines using the affine height u. -/
def fanMap (u : Form) (p z : Point) : Point :=
  ((z.2 - p.2) / (u.ev z - u.ev p), 1 / (u.ev z - u.ev p))

private def fanFrame (u : Form) (p : Point) (ha : u.a ≠ 0) : Frame where
  f := ⟨0, 1, -p.2⟩
  g := ⟨0, 0, 1⟩
  w := ⟨u.a, u.b, u.c - u.ev p⟩
  independent := by
    intro r s t h
    by_contra! hzero
    have ht : t = 0 := (mul_eq_zero.mp (show t * u.a = 0 by simpa using hzero.1)).resolve_right ha
    have hr : r = 0 := by simpa [ht] using hzero.2.1
    have hs : s = 0 := by simpa [ht, hr] using hzero.2.2
    exact h.elim (fun hn => hn hr) (fun hn => hn hs)

private theorem fanFrame_weight (u : Form) (p : Point) (ha : u.a ≠ 0) (z : Point) :
    (fanFrame u p ha).w.ev z = u.ev z - u.ev p := by
  simp only [fanFrame, Form.ev]
  ring

private theorem fanFrame_map (u : Form) (p : Point) (ha : u.a ≠ 0) :
    (fanFrame u p ha).map = fanMap u p := by
  funext z
  rw [Frame.map, fanFrame_weight]
  simp [fanFrame, fanMap, Form.ev, sub_eq_add_neg]

private theorem fan_height_eq {u : Form} {p x y : Point}
    (h : (fanMap u p x).2 = (fanMap u p y).2) : u.ev x = u.ev y := by
  change 1 / (u.ev x - u.ev p) = 1 / (u.ev y - u.ev p) at h
  simpa only [one_div, inv_inj, sub_left_inj] using h

theorem fan_bad {P : Cloud} {k l : ℕ} {u : Form} {p : Point}
    (hl : 0 < l) (ha : u.a ≠ 0) (hp : ∀ z ∈ P, u.ev p < u.ev z) (hb : Bad P k l) :
    Bad (P.image (fanMap u p)) k l := by
  rw [← fanFrame_map u p ha]
  refine Frame.bad_image hl (fun z hz => by rw [fanFrame_weight]; exact sub_pos.mpr (hp z hz)) ?_ hb
  rw [fanFrame_map]
  intro x hx y hy h
  have hu : u.ev x = u.ev y := fan_height_eq (congrArg Prod.snd h)
  have hdiv : (x.2 - p.2) / (u.ev x - u.ev p) = (y.2 - p.2) / (u.ev y - u.ev p) :=
    congrArg Prod.fst h
  rw [hu] at hdiv
  have h₂ : x.2 = y.2 := sub_left_inj.mp ((div_left_inj' (sub_pos.mpr (hp y hy)).ne').mp hdiv)
  have h₁ : u.a * (x.1 - y.1) = 0 := by
    simp only [Form.ev, h₂] at hu
    linarith
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left ha)) h₂

/-- A positive height gap along a fan ray gives at least that much separation
of the reciprocal heights when both original heights are at most one. -/
theorem fan_pair {u : Form} {p z q : Point} {d : ℝ} (hd : 0 < d)
    (hp : d ≤ u.ev z - u.ev p) (hq : d ≤ u.ev q - u.ev z) (hb : u.ev q - u.ev p ≤ 1)
    (hz : z ∈ openSegment ℝ p q) :
    (fanMap u p z).1 = (fanMap u p q).1 ∧ d ≤ (fanMap u p z).2 - (fanMap u p q).2 := by
  let Z : Point := (u.ev z - u.ev p, z.2 - p.2)
  let Q : Point := (u.ev q - u.ev p, q.2 - p.2)
  have hgap : d ≤ Q.1 - Z.1 := by dsimp [Q, Z]; linarith
  have hcol : Z.2 * Q.1 = Q.2 * Z.1 := by
    dsimp [Q, Z]
    obtain ⟨s, t, _, _, hst, rfl⟩ := hz
    rw [u.aff p q s t hst, show s = 1 - t by linarith]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  simpa only [pencil_map, Z, Q, fanMap] using pencil_pair (hd.trans_le hp) hb hd hgap hcol

/-- Distinct affine heights yield distinct second coordinates in the fan image. -/
theorem fan_second_inj {P : Cloud} {u : Form} {p : Point}
    (hu : Set.InjOn u.ev (P : Set Point)) :
    Set.InjOn Prod.snd ((P.image (fanMap u p)) : Set Point) := by
  intro z hz w hw h
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
  exact congrArg (fanMap u p) (hu hx hy (fan_height_eq h))

end BLBC
