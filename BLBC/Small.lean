import BLBC.Geometry

noncomputable section
open Finset
namespace BLBC

def area (x y z : Point) : ℝ :=
  (x.1-z.1)*(y.2-z.2) - (x.2-z.2)*(y.1-z.1)

theorem area_cycle (x y z : Point) : area x y z = area y z x := by
  unfold area
  ring

theorem area_mix (x y z : Point) (a b : ℝ) (hab : a+b = 1) :
    area x (a • x + b • y) z = b * area x y z := by
  have h : a = 1-b := by linarith
  rw [h]
  simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem line_of_area {P S : Cloud} (h : S ⊆ P) {x y : Point} (hxy : x ≠ y)
    (hall : ∀ z ∈ S, area x y z = 0) : BigLine P S.card := by
  refine ⟨x.2-y.2,y.1-x.1,(x.2-y.2)*x.1+(y.1-x.1)*x.2,S,?_,h,le_rfl,?_⟩
  · by_contra! h0
    exact hxy (Prod.ext (sub_eq_zero.mp h0.2).symm (sub_eq_zero.mp h0.1))
  · intro z hz
    have hh := hall z hz
    unfold area at hh
    linarith

theorem BigLine.mono {P : Cloud} {l n : ℕ} (h : BigLine P n) (hl : l ≤ n) :
    BigLine P l := by
  obtain ⟨a,b,c,S,hn,hs,hc,he⟩ := h
  exact ⟨a,b,c,S,hn,hs,hl.trans hc,he⟩

theorem ambient_blocker_line {P : Cloud} {x y z : Point}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hxy : x ≠ y)
    (h : z ∈ openSegment ℝ x y) : BigLine P 3 := by
  obtain ⟨u,hu,hj⟩ := generic P
  have hne : u x ≠ u y := fun he => hxy (hj hx hy he)
  have hz' : z ≠ x ∧ z ≠ y := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · obtain ⟨hl,hr⟩ := coord_strict hu h hlt
      exact ⟨fun e => hl.ne (congrArg u e.symm),fun e => hr.ne (congrArg u e)⟩
    · rw [openSegment_symm] at h
      obtain ⟨hl,hr⟩ := coord_strict hu h hlt
      exact ⟨fun e => hr.ne (congrArg u e),fun e => hl.ne (congrArg u e.symm)⟩
  have hsub : ({z,x,y} : Cloud) ⊆ P := insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hy))
  refine (line_of_area hsub hxy ?_).mono (by simp [hz'.1,hz'.2,hxy])
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl
  · obtain ⟨a,b,_,_,hab,rfl⟩ := h
    have ha : a = 1-b := by linarith
    rw [ha]
    simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · simp [area]
  · simp [area]

theorem threshold_small_line (k l : ℕ) (hl : l ≤ 3) : Threshold k l := by
  refine ⟨k, fun P hk => ?_⟩
  by_cases hb : BigLine P l
  · exact Or.inl hb
  · right
    refine ⟨P,⟨Subset.rfl,?_⟩,hk⟩
    intro x hx y hy hxy z hz h
    exact hb ((ambient_blocker_line hx hy hz hxy h).mono hl)

theorem minimal_triangle_side {P : Cloud} {x y z : Point} {d : ℝ}
    (hx : x ∈ P) (hz : z ∈ P) (hd : 0 < d) (he : |area x y z| = d)
    (hm : ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, 0 < |area i j k| → d ≤ |area i j k|) :
    Sees P x y := by
  intro w hw h
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
  have hw' : |area x (a • x + b • y) z| = b*d := by
    rw [area_mix x y z a b hab,abs_mul,abs_of_pos hb,he]
  have hle := hm _ hx _ hw _ hz (by rw [hw']; exact mul_pos hb hd)
  rw [hw'] at hle
  exact (not_lt_of_ge hle) (by nlinarith [mul_pos ha hd,congrArg (· * d) hab])

theorem threshold_three (l : ℕ) : Threshold 3 l := by
  refine ⟨max 3 l,fun P h => ?_⟩
  by_cases hb : BigLine P l
  · exact Or.inl hb
  right
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < P.card by omega)
  have hex : ∃ z ∈ P, area x y z ≠ 0 := by
    by_contra! hall
    exact hb ((line_of_area (Subset.rfl : P ⊆ P) hxy hall).mono (by omega))
  obtain ⟨z,hz,hne⟩ := hex
  let f : Point × Point × Point → ℝ := fun t => |area t.1 t.2.1 t.2.2|
  let T := (P ×ˢ (P ×ˢ P)).filter (fun t => 0 < f t)
  have ht : T.Nonempty := ⟨(x,y,z),mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,abs_pos.mpr hne⟩⟩
  obtain ⟨⟨i,j,k⟩,hm,hmin⟩ := exists_min_image T f ht
  obtain ⟨hijk,hd⟩ := mem_filter.mp hm
  obtain ⟨hi,hjk⟩ := mem_product.mp hijk
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  change i ∈ P at hi
  change j ∈ P at hj
  change k ∈ P at hk
  change 0 < |area i j k| at hd
  have hmin' : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      0 < |area a b c| → |area i j k| ≤ |area a b c| := by
    intro a ha b hbb c hc hv
    exact hmin (a,b,c) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hbb,hc⟩⟩,hv⟩)
  have hij := minimal_triangle_side hi hk hd (show |area i j k| = _ from rfl) hmin'
  have hjk' := minimal_triangle_side hj hi hd
    (congrArg abs (area_cycle i j k).symm) hmin'
  have hki := minimal_triangle_side hk hj hd
    (congrArg abs (area_cycle k i j)) hmin'
  have ij : i ≠ j := by rintro rfl; simp [area,mul_comm] at hd
  have ik : i ≠ k := by rintro rfl; simp [area] at hd
  have jk : j ≠ k := by rintro rfl; simp [area] at hd
  have ck : Clique P {k} := ⟨singleton_subset_iff.mpr hk,by simp⟩
  have cjk := clique_insert ck hj (by simpa using hjk')
  have cijk := clique_insert cjk hi (by simp [hij,sees_symm hki])
  exact ⟨_,cijk,by simp [ij,ik,jk]⟩

end BLBC

