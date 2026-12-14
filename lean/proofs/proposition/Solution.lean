import Target
import TriangleProof.TriangleConnected

theorem wishpool_solution : wishpool_target_prop := by
  intro n G hn degree conn T P hT clique _ hP
  obtain ⟨inj,edgeImage,cubic,connected⟩ :=
    triangleContractedCubicConnected n G hn degree conn T hT clique
  refine ⟨cubic,connected,?_⟩
  intro N hN
  obtain ⟨w⟩ := triangle_choose_opposite G T hT clique P hP inj N hN
  let M := triangleExpandedMatching G T P N w
  obtain ⟨subset,disjoint,matching,cardinal,mapEquals⟩ :=
    triangle_expanded_matching_fields G T P N w inj edgeImage hN
  obtain ⟨spanConnected,edgeConnected⟩ :=
    triangle_lift_connectivity G T degree hT clique P N w edgeImage hN
  exact ⟨M,⟨subset,disjoint,matching,spanConnected,edgeConnected⟩,cardinal,mapEquals⟩
