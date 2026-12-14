import Target
import TriangleProof.CapProof

open SimpleGraph

theorem triangleOutsideNeighbor {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset V)
    (degree : ∀ v, (G.neighborSet v).ncard = 3) (hT : T.card = 3)
    (clique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)
    (x : (T : Set V)) :
    ∃! y, y ∉ T ∧ G.Adj x.val y := by
  classical
  have inside : G.neighborSet x.val ∩ ↑T = (↑T : Set V) \ {x.val} := by
    ext y
    simp only [Set.mem_inter_iff,mem_neighborSet,Set.mem_sdiff,Finset.mem_coe,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨adj,hy⟩ => ⟨hy,adj.ne.symm⟩,fun ⟨hy,ne⟩ => ⟨clique _ x.property _ hy (fun he => ne he.symm),hy⟩⟩
  have insideCard : ((↑T : Set V) \ {x.val}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem x.property,Set.ncard_coe_finset,hT]
  have outsideCard : (G.neighborSet x.val \ (↑T : Set V)).ncard = 1 := by
    rw [Set.ncard_sdiff'' (Set.toFinite _),degree,inside,insideCard]
  obtain ⟨y,hy⟩ := Set.ncard_eq_one.mp outsideCard
  have hmem : y ∈ G.neighborSet x.val \ (↑T : Set V) := by
    rw [hy]
    exact Set.mem_singleton _
  refine ⟨y,⟨hmem.2,hmem.1⟩,fun z hz => ?_⟩
  have hz' : z ∈ G.neighborSet x.val \ (↑T : Set V) := ⟨hz.2,hz.1⟩
  rwa [hy,Set.mem_singleton_iff] at hz'

theorem triangleCut_card {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset V)
    (degree : ∀ v, (G.neighborSet v).ncard = 3) (hT : T.card = 3)
    (clique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) :
    (cutEdges G (↑T : Set V)ᶜ).ncard = 3 := by
  classical
  let inside := (↑T : Set V)
  have existsUnique (x : inside) := triangleOutsideNeighbor G T degree hT clique x
  let outsideNeighbor := fun x : inside => Classical.choose (existsUnique x)
  have good (x : inside) : outsideNeighbor x ∉ T ∧ G.Adj x.val (outsideNeighbor x) :=
    (Classical.choose_spec (existsUnique x)).1
  have unique (x : inside) (y : V) (hy : y ∉ T ∧ G.Adj x.val y) :
      y = outsideNeighbor x := (Classical.choose_spec (existsUnique x)).2 y hy
  let cross := fun x : inside => s(outsideNeighbor x,x.val)
  have hinj : Function.Injective cross := by
    intro a b he
    rcases Sym2.eq_iff.mp he with hs|hs
    · exact Subtype.ext hs.2
    · exact ((good a).1 (hs.1.symm ▸ b.property)).elim
  have heq : cutEdges G insideᶜ = Set.range cross := by
    ext e
    constructor
    · rintro ⟨hedge,u,hu,v,hv,rfl⟩
      have hv' : v ∈ T := by by_contra h; exact hv h
      let x : inside := ⟨v,hv'⟩
      have hAdj : G.Adj v u := ((mem_edgeSet (G:=G)).mp hedge).symm
      have he := unique x u ⟨hu,hAdj⟩
      exact ⟨x,congrArg (fun y => s(y,v)) he.symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(mem_edgeSet (G:=G)).mpr (good x).2.symm,outsideNeighbor x,
        (good x).1,x.val,fun h => h x.property,rfl⟩
  rw [heq,Set.ncard_range_of_injective hinj]
  simpa [inside] using hT

theorem triangleContractedCubicConnected
    (n : ℕ) (G : SimpleGraph (Fin n)) (hn : 6 ≤ n)
    (degree : ∀ v, (G.neighborSet v).ncard = 3) (connected : G.IsEdgeConnected 3)
    (T : Finset (Fin n)) (hT : T.card = 3)
    (clique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) :
    Set.InjOn (Sym2.map (contractMap T)) (G.edgeSet \ insideTriangle T) ∧
    (contractedGraph G T).edgeSet = Sym2.map (contractMap T) '' (G.edgeSet \ insideTriangle T) ∧
    (∀ v, ((contractedGraph G T).neighborSet v).ncard = 3) ∧
    (contractedGraph G T).IsEdgeConnected 3 := by
  classical
  let U : Set (Fin n) := {v | v ∉ T}
  have hSize : U.ncard = n - 3 := by
    change ((↑T : Set (Fin n))ᶜ).ncard = _
    rw [Set.ncard_compl,Set.ncard_coe_finset,hT,Nat.card_fin]
  have hCompl : Uᶜ.ncard = 3 := by
    change ((↑T : Set (Fin n))ᶜᶜ).ncard = 3
    simpa only [compl_compl,Set.ncard_coe_finset] using hT
  have hCut : (cutEdges G U).ncard = 3 := triangleCut_card G T degree hT clique
  have h := capGraphConclusion n G degree connected U (by omega) (by omega) hCut
  have hSet : capRetainedEdges G U = G.edgeSet \ insideTriangle T := by
    ext e
    simp only [capRetainedEdges,insideTriangle,Set.mem_ofPred_eq,Set.mem_sdiff,U]
    aesop
  have hMap : capMap U = contractMap T := by
    funext v
    by_cases hm : v ∉ T <;> simp [capMap,contractMap,U,hm]
  have hGraph : capGraph G U = contractedGraph G T := by
    rw [capGraph,contractedGraph,hSet,hMap]
  constructor
  · simpa only [hMap,hSet] using h.1
  constructor
  · rw [← hGraph,cap_edgeSet,hSet,hMap]
  · rw [← hGraph]
    exact h.2
