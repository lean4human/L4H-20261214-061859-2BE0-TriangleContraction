import TriangleProof.TriangleLift
import TriangleProof.TriangleSubdivision

open SimpleGraph

private theorem contractMap_inside' {V : Type} (T : Finset V) {v : V} (hv : v ∈ T) :
    contractMap T v = none := by
  classical
  simp [contractMap,hv]

private theorem contractMap_outside {V : Type} (T : Finset V) {v : V} (hv : v ∉ T) :
    contractMap T v = some ⟨v,hv⟩ := by
  classical
  simp [contractMap,hv]

theorem triangle_lift_connectivity {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset V)
    (degree : ∀ v, (G.neighborSet v).ncard = 3) (hT : T.card = 3)
    (clique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)
    (P : Set (Sym2 V)) (N : Finset (Sym2 (Option {u : V // u ∉ T})))
    (w : TriangleLiftWitness G T P N)
    (hImage : (contractedGraph G T).edgeSet = Sym2.map (contractMap T) '' (G.edgeSet \ insideTriangle T))
    (hN : admissible (contractedGraph G T) (contractedProtected G T P) N) :
    let expanded := G.deleteEdges (triangleExpandedMatching G T P N w : Set (Sym2 V))
    expanded.Connected ∧ expanded.IsEdgeConnected 2 := by
  classical
  let W := Option {u : V // u ∉ T}
  let M := triangleExpandedMatching G T P N w
  let B := triangleOuterLift G T N
  let expanded := G.deleteEdges (M : Set (Sym2 V))
  let contracted := (contractedGraph G T).deleteEdges (N : Set (Sym2 W))
  let embedding : W → V := fun v => v.elim w.pivot Subtype.val
  let mapped := Sym2.map (contractMap T)

  let x := w.pivot
  let y := w.first
  let z := w.second
  have hx : x ∈ T := w.pivot_mem
  have hy : y ∈ T := w.first_mem
  have hz : z ∈ T := w.second_mem
  have hxy : x ≠ y := w.pivot_ne_first
  have hxz : x ≠ z := w.pivot_ne_second
  have hyz : y ≠ z := w.first_ne_second
  obtain ⟨outY,⟨outY_notT,adjY⟩,uniqueY⟩ :=
    triangleOutsideNeighbor G T degree hT clique ⟨y,hy⟩
  obtain ⟨outZ,⟨outZ_notT,adjZ⟩,uniqueZ⟩ :=
    triangleOutsideNeighbor G T degree hT clique ⟨z,hz⟩
  let owner : Sym2 V → Option (Sym2 W) := fun e =>
    if e = s(x,y) then some (mapped s(y,outY)) else
    if e = s(x,z) then some (mapped s(z,outZ)) else some (mapped e)
  have opposite : s(y,z) ∈ insideTriangle T :=
    fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ hy) (· ▸ hz)
  have spokeInside (v : V) (hv : v ∈ T) : s(x,v) ∈ insideTriangle T :=
    fun u hu => (Sym2.mem_iff.mp hu).elim (· ▸ hx) (· ▸ hv)
  have outerMembership (e : Sym2 V) :
      e ∈ B ↔ e ∈ G.edgeSet \ insideTriangle T ∧ mapped e ∈ N := by
    simp [B,triangleOuterLift,mapped]
  have memM (e : Sym2 V) : e ∈ M ↔ e = s(y,z) ∨ e ∈ B := Finset.mem_insert
  have outer (u v : V) (h : G.Adj u v) (hv : v ∉ T) :
      s(u,v) ∈ G.edgeSet \ insideTriangle T :=
    ⟨(mem_edgeSet (G := G)).mpr h,fun he => hv (he v (by simp))⟩
  have keepOuter {u v : V} (hadj : G.Adj u v)
      (he : s(u,v) ∈ G.edgeSet \ insideTriangle T) (hNot : mapped s(u,v) ∉ N) :
      expanded.Adj u v := by
    apply deleteEdges_adj.mpr
    refine ⟨hadj,?_⟩
    intro hm
    rcases (memM _).mp hm with heq|heB
    · exact he.2 (heq.symm ▸ opposite)
    · exact hNot ((outerMembership _).mp heB).2
  have keepSpoke (v : V) (hv : v ∈ T) (hvx : v ≠ x) : expanded.Adj x v := by
    apply deleteEdges_adj.mpr
    refine ⟨clique x hx v hv hvx.symm,?_⟩
    intro hm
    rcases (memM _).mp hm with heq|heB
    · exact (Sym2.eq_iff.mp heq).elim (fun h => hxy h.1) (fun h => hxz h.1)
    · exact ((outerMembership _).mp heB).1.2 (spokeInside v hv)
  have ownerOuter (e : Sym2 V) (hout : e ∉ insideTriangle T) : owner e = some (mapped e) := by
    have h1 : e ≠ s(x,y) := fun heq => hout (heq.symm ▸ spokeInside y hy)
    have h2 : e ≠ s(x,z) := fun heq => hout (heq.symm ▸ spokeInside z hz)
    simp [owner,h1,h2]
  have spokeDiff : s(x,z) ≠ s(x,y) := by
    intro heq
    exact (Sym2.eq_iff.mp heq).elim (fun h => hyz h.2.symm) (fun h => hxy h.1)
  have mapAtInner (v : V) (hv : v ∈ T) : embedding (contractMap T v) = x := by
    rw [contractMap_inside' T hv]
    rfl
  have mapAtOuter (v : V) (hv : v ∉ T) : embedding (contractMap T v) = v := by
    rw [contractMap_outside T hv]
    rfl
  have pathFromInward (u v : V) (hu : u ∈ T) (hv : v ∉ T)
      (hadj : G.Adj u v) (hnot : mapped s(u,v) ∉ N) :
      ∃ p : expanded.Walk x v, ∀ e ∈ p.edges, owner e = some (mapped s(u,v)) := by
    have hout := outer u v hadj hv
    have keeps := keepOuter hadj hout hnot
    rcases w.exhaustive u hu with hu'|hu'|hu'
    · change u = x at hu'
      subst u
      refine ⟨keeps.toWalk,?_⟩
      intro e he
      have heq : e = s(x,v) := by simpa [Adj.toWalk] using he
      rw [heq,ownerOuter _ hout.2]
    · change u = y at hu'
      subst u
      have heq : v = outY := uniqueY v ⟨hv,hadj⟩
      refine ⟨Walk.cons (keepSpoke y hy hxy.symm) keeps.toWalk,?_⟩
      intro e he
      rcases (show e = s(x,y) ∨ e = s(y,v) from by simpa [Adj.toWalk] using he) with rfl|rfl
      · simp [owner,heq]
      · exact ownerOuter _ hout.2
    · change u = z at hu'
      subst u
      have heq : v = outZ := uniqueZ v ⟨hv,hadj⟩
      refine ⟨Walk.cons (keepSpoke z hz hxz.symm) keeps.toWalk,?_⟩
      intro e he
      rcases (show e = s(x,z) ∨ e = s(z,v) from by simpa [Adj.toWalk] using he) with rfl|rfl
      · simp [owner,spokeDiff,heq]
      · exact ownerOuter _ hout.2
  have routeOnOriginal (u v : V) (he : s(u,v) ∈ G.edgeSet \ insideTriangle T)
      (hNot : mapped s(u,v) ∉ N) :
      ∃ p : expanded.Walk (embedding (contractMap T u)) (embedding (contractMap T v)),
        ∀ e ∈ p.edges, owner e = some (mapped s(u,v)) := by
    have hadj := (mem_edgeSet (G := G)).mp he.1
    by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
    · exact (he.2 (fun w hw => (Sym2.mem_iff.mp hw).elim (· ▸ hu) (· ▸ hv))).elim
    · rw [mapAtInner u hu,mapAtOuter v hv]
      exact pathFromInward u v hu hv hadj hNot
    · rw [mapAtOuter u hu,mapAtInner v hv]
      have hnot' : mapped s(v,u) ∉ N := Sym2.eq_swap ▸ hNot
      obtain ⟨p,hp⟩ := pathFromInward v u hv hu hadj.symm hnot'
      refine ⟨p.reverse,?_⟩
      intro e he
      rw [Walk.edges_reverse,List.mem_reverse] at he
      simpa only [Sym2.eq_swap (a := v)] using hp e he
    · rw [mapAtOuter u hu,mapAtOuter v hv]
      refine ⟨(keepOuter hadj he hNot).toWalk,?_⟩
      intro e hwalk
      have heq : e = s(u,v) := by simpa [Adj.toWalk] using hwalk
      rw [heq,ownerOuter _ he.2]

  have lifted (a b : W) (hadj : contracted.Adj a b) :
      ∃ p : expanded.Walk (embedding a) (embedding b),
        ∀ e ∈ p.edges, owner e = some s(a,b) := by
    have hkeep := deleteEdges_adj.mp hadj
    have hmem := (mem_edgeSet (G := contractedGraph G T)).mpr hkeep.1
    obtain ⟨e,he,heq⟩ := hImage ▸ hmem
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hmapped : mapped s(u,v) = s(a,b) := heq
      have hpair : s(contractMap T u,contractMap T v) = s(a,b) := hmapped
      have no : mapped s(u,v) ∉ N := hmapped.symm ▸ hkeep.2
      rcases Sym2.eq_iff.mp hpair with hs|hr
      · rw [← hs.1,← hs.2]
        obtain ⟨p,hp⟩ := routeOnOriginal u v he no
        exact ⟨p,fun e he => hp e he⟩
      · rw [← hr.2,← hr.1]
        have he' : s(v,u) ∈ G.edgeSet \ insideTriangle T := Sym2.eq_swap ▸ he
        have no' : mapped s(v,u) ∉ N := Sym2.eq_swap ▸ no
        obtain ⟨p,hp⟩ := routeOnOriginal v u he' no'
        exact ⟨p,fun e he => hp e he⟩

  have attachInner (deleted : Sym2 V) (inner outerVertex : V) (hi : inner ∈ T)
      (hipivot : inner ≠ x) (ho : outerVertex ∉ T) (hadj : G.Adj inner outerVertex) :
      ∃ v : W, (expanded.deleteEdges {deleted}).Reachable inner (embedding v) := by
    by_cases hdel : s(x,inner) = deleted
    · have hedge := outer inner outerVertex hadj ho
      have hKeep : mapped s(inner,outerVertex) ∉ N := by
        intro hbad
        have inLift := (outerMembership _).mpr ⟨hedge,hbad⟩
        exact hipivot (w.only_pivot_touched _ inLift inner hi (by simp))
      have hnot : s(inner,outerVertex) ≠ deleted := by
        rw [← hdel]
        intro heq
        exact hedge.2 (heq.symm ▸ spokeInside inner hi)
      have adj : (expanded.deleteEdges {deleted}).Adj inner outerVertex :=
        deleteEdges_adj.mpr ⟨keepOuter hadj hedge hKeep, hnot⟩
      exact ⟨some ⟨outerVertex,ho⟩,adj.reachable⟩
    · have hnot : s(inner,x) ≠ deleted := by
        intro heq
        exact hdel (Sym2.eq_swap.trans heq)
      have adj : (expanded.deleteEdges {deleted}).Adj inner x :=
        deleteEdges_adj.mpr ⟨(keepSpoke inner hi hipivot).symm, hnot⟩
      exact ⟨none,adj.reachable⟩
  have attached (deleted : Sym2 V) (vertex : V) :
      ∃ v : W, (expanded.deleteEdges {deleted}).Reachable vertex (embedding v) := by
    by_cases hi : vertex ∈ T
    · rcases w.exhaustive vertex hi with h|h|h
      · change vertex = x at h
        subst vertex
        exact ⟨none,SimpleGraph.Reachable.refl _⟩
      · change vertex = y at h
        subst vertex
        exact attachInner deleted y outY hy hxy.symm outY_notT adjY
      · change vertex = z at h
        subst vertex
        exact attachInner deleted z outZ hz hxz.symm outZ_notT adjZ
    · exact ⟨some ⟨vertex,hi⟩,SimpleGraph.Reachable.refl _⟩

  let routes (a b : W) (hadj : contracted.Adj a b) :=
    Classical.choose (lifted a b hadj)
  have coverage := triangleSubdivision_preserves_two_edge_connectivity contracted expanded
    embedding owner routes (fun a b ha => Classical.choose_spec (lifted a b ha)) attached hN.2.2.2.2
  let : Nonempty V := ⟨x⟩
  exact ⟨coverage.connected (by decide),coverage⟩
