import BLBC.LimitTails
import BLBC.RankLimit
import BLBC.Extract
import BLBC.SeqTails
import BLBC.SeqUpper
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

open Filter Topology Metric
namespace BLBC

theorem AffCoord.continuous {f : Point → ℝ} (hf : AffCoord f) : Continuous f := by
  have h (x : Point) : f x = x.1 * f (1,0) + x.2 * f (0,1) + (1-x.1-x.2)* f 0 := by
    have h₁ := hf (1,0) 0 (2*x.1) (1-2*x.1) (by ring)
    have h₂ := hf (0,1) 0 (2*x.2) (1-2*x.2) (by ring)
    have h₃ := hf ((2*x.1) • ((1,0) : Point) + (1-2*x.1) • (0:Point))
      ((2*x.2) • ((0,1) : Point) + (1-2*x.2) • (0:Point)) (1/2) (1/2) (by norm_num)
    rw [h₁,h₂] at h₃
    convert h₃ using 1
    · congr 1
      ext <;> simp
    · ring
  rw [funext h]
  exact ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).add
    (((continuous_const.sub continuous_fst).sub continuous_snd).mul continuous_const)

variable {m M : ℕ} {K : ℝ} {N : ℕ → ℕ} {X : ℕ → Sites} {Y : Sites}

theorem Sample.growing (h : Sample m K M N X) : Tendsto N atTop atTop := by
  refine tendsto_atTop_mono ?_ (h.tails 0)
  intro n
  simpa using (Finset.card_filter_le (Finset.range (N n))
    (fun i => 1 < Cone.dot (X n i) (Cone.axis 0 0) ∧
    |Cone.dot (X n i) (Cone.normal (Cone.axis 0 0))| ≤ 1))

theorem Sample.limit_finite (h : Sample m K M N X) (hu : LocalUpper N X)
    (hy : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (Y i))) : LocFin Y := by
  intro R
  obtain ⟨B,hB⟩ := h.cutoff hu (R+1)
  refine (Finset.range B).finite_toSet.subset ?_
  intro i hi
  have he : ∀ᶠ n in atTop, rad (X n i) < R+1 := by
    have ht : Tendsto (fun n => rad (X n i)) atTop (𝓝 (rad (Y i))) :=
      (((continuous_fst.abs.max continuous_snd.abs).tendsto (Y i)).comp (hy i))
    exact ht.eventually (gt_mem_nhds ((max_le hi.1 hi.2).trans_lt (lt_add_one R)))
  obtain ⟨n,hn,hiN,hr⟩ := (hB.and ((h.growing.eventually (eventually_gt_atTop i)).and he)).exists
  exact Finset.mem_range.mpr (hn i hiN hr.le)

private theorem dist_rad (x : Point) : dist x 0 = rad x := by
  simp [dist_zero_right,Prod.norm_def,rad]

/-- Realize any finite convex window in the limiting sites by one fixed open
convex neighborhood in every sufficiently late finite sample. This includes
windows whose original boundary contains sites, and arbitrary multiplicities. -/
theorem Sample.limit_window (h : Sample m K M N X) (hu : LocalUpper N X)
    (hy : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (Y i)))
    (A : Finset ℕ) (ha : Window Y A) :
    ∃ W : Set Point, Convex ℝ W ∧ ∀ᶠ n in atTop, ∀ i, i ∈ A ↔ i < N n ∧ X n i ∈ W := by
  classical
  obtain ⟨V,hV,hA⟩ := ha
  let S := Y '' (↑A : Set ℕ)
  let C := convexHull ℝ S
  have hc : IsCompact C := (A.finite_toSet.image Y).isCompact_convexHull
  have hcv : C ⊆ V := convexHull_min (by
    rintro p ⟨i,hi,rfl⟩; exact (hA i).mp hi) hV
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : Point)
  obtain ⟨B,hB⟩ := h.cutoff hu (R+1)
  let J := (Finset.range B) \ A
  let T := Y '' (↑J : Set ℕ)
  have hsub : C ⊆ Tᶜ := by
    rintro _ hc' ⟨i,hi,rfl⟩
    exact (Finset.mem_sdiff.mp hi).2 ((hA i).mpr (hcv hc'))
  obtain ⟨δ,hd,havo⟩ := hc.exists_cthickening_subset_open
    (J.finite_toSet.image Y).isClosed.isOpen_compl hsub
  let W := ball (0 : Point) (R+1) ∩ thickening δ C
  have hopen : IsOpen W := isOpen_ball.inter isOpen_thickening
  have hpos : ∀ᶠ n in atTop, ∀ i ∈ A, i < N n ∧ X n i ∈ W := by
    refine (eventually_all_finset A).mpr ?_
    intro i hi
    have hh : Y i ∈ C := subset_convexHull ℝ S ⟨i,hi,rfl⟩
    have hh' : Y i ∈ W := ⟨mem_ball.mpr ((mem_closedBall.mp (hR hh)).trans_lt
      (lt_add_one R)), self_subset_thickening hd C hh⟩
    exact (h.growing.eventually (eventually_gt_atTop i)).and ((hy i).eventually (hopen.mem_nhds hh'))
  have hneg : ∀ᶠ n in atTop, ∀ i ∈ J, X n i ∈ (cthickening δ C)ᶜ := by
    refine (eventually_all_finset J).mpr ?_
    intro i hi
    exact (hy i).eventually (isClosed_cthickening.isOpen_compl.mem_nhds
      (show Y i ∉ cthickening δ C from fun e => havo e ⟨i,hi,rfl⟩))
  refine ⟨W,(convex_ball _ _).inter ((convex_convexHull ℝ S).thickening δ),?_⟩
  filter_upwards [hpos,hneg,hB] with n hp hn hb
  intro i
  refine ⟨hp i,?_⟩
  rintro ⟨hin,hiw⟩
  by_contra hnot
  have hiB := hb i hin (by rw [← dist_rad];exact (mem_ball.mp hiw.1).le)
  exact hn i (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hiB,hnot⟩)
    (thickening_subset_cthickening δ C hiw.2)

theorem Sample.limit_orders (h : Sample m K M N X) (hu : LocalUpper N X)
    (hy : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (Y i))) : OrderedWindows m K Y := by
  intro A hA f hf
  obtain ⟨W,hW,he⟩ := h.limit_window hu hy A hA
  apply ranked_limit (f := fun n i => f (X n i))
  · intro i _
    exact (hf.continuous.tendsto _).comp (hy i)
  · filter_upwards [he] with n hn
    exact h.order n W hW A hn f hf

theorem Sample.subseq (h : Sample m K M N X) {φ : ℕ → ℕ} (hp : StrictMono φ) :
    Sample m K M (N ∘ φ) (X ∘ φ) :=
  ⟨fun n => h.order (φ n),fun n => h.sorted (φ n),fun n => h.count (φ n),
   fun d => (h.tails d).comp hp.tendsto_atTop⟩

/-- From finite orders and four diverging tail counts through to contradiction. -/
theorem no_sample (hm : 1 ≤ m) (hk : 1 ≤ K) (h : Sample m K M N X) : False := by
  obtain ⟨Y,φ,hφ,hy⟩ := h.extract (h.localTails hm hk)
  have hs := h.subseq hφ
  have hu := hs.upper hm hk
  have ht := hs.localTails hm hk
  exact no_frame (X := Y) hm hk
    ⟨hs.limit_finite hu hy,hs.limit_tails hu ht hy,hs.limit_orders hu hy⟩

end BLBC

