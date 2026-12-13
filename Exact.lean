import Plain
import BLBC.Main

theorem plane_visibility : PlaneVisibilityStatement := by
  intro k l hk hl
  obtain ⟨N, h⟩ := BLBC.big_line_big_clique k l hk hl
  refine ⟨N+1, Nat.succ_pos _, ?_⟩
  intro P hp
  rcases h P ((Nat.le_succ N).trans hp) with hline | hclique
  · obtain ⟨a,b,c,D,hdir,hsub,hsize,hD⟩ := hline
    obtain ⟨D',hs,he⟩ := Finset.exists_subset_card_eq hsize
    exact Or.inl ⟨D',fun _ h' => hsub (hs h'),he,a,b,c,hdir,fun x hx => hD x (hs hx)⟩
  · obtain ⟨S,⟨hsub,hvis⟩,hsize⟩ := hclique
    obtain ⟨S',hs,he⟩ := Finset.exists_subset_card_eq hsize
    refine Or.inr ⟨S',fun _ h' => hsub (hs h'),he,?_⟩
    intro x hx y hy hne
    ext z
    constructor
    · rintro ⟨hz,hseg⟩
      rw [← insert_endpoints_openSegment] at hseg
      rcases hseg with rfl | rfl | hmid
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · exact (hvis x (hs hx) y (hs hy) hne z hz hmid).elim
    · rintro (rfl | rfl)
      · exact ⟨hsub (hs hx),left_mem_segment ℝ _ _⟩
      · exact ⟨hsub (hs hy),right_mem_segment ℝ _ _⟩

#print PlaneVisibilityStatement
#print axioms plane_visibility
