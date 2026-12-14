import Mathlib

open SimpleGraph

theorem triangleSubdivision_preserves_two_edge_connectivity {V W : Type}
    (original : SimpleGraph V) (expanded : SimpleGraph W) (oldVertex : V → W)
    (owner : Sym2 W → Option (Sym2 V))
    (route : ∀ a b, original.Adj a b → expanded.Walk (oldVertex a) (oldVertex b))
    (routeOwner : ∀ a b (hadj : original.Adj a b), ∀ e ∈ (route a b hadj).edges,
      owner e = some s(a,b))
    (verticesStayAttached : ∀ (deleted : Sym2 W) (w : W), ∃ v : V,
      (expanded.deleteEdges {deleted}).Reachable w (oldVertex v))
    (connected : original.IsEdgeConnected 2) :
    expanded.IsEdgeConnected 2 := by
  classical
  rw [isEdgeConnected_two]
  intro deleted x y
  obtain ⟨a,hx⟩ := verticesStayAttached deleted x
  obtain ⟨b,hy⟩ := verticesStayAttached deleted y
  let cut : Set (Sym2 V) := {edge | owner deleted = some edge}
  have cardCut : cut.encard < 2 := by
    cases h : owner deleted with
    | none =>
      have hcut : cut = ∅ := by ext edge; simp [cut,h]
      simp [hcut]
    | some edge =>
      have hcut : cut = {edge} := by ext e; simp [cut,h,eq_comm]
      simp [hcut]
  obtain ⟨path⟩ := connected a b (s := cut) cardCut
  have oldReach {v w : V} (p : (original.deleteEdges cut).Walk v w) :
      (expanded.deleteEdges {deleted}).Reachable (oldVertex v) (oldVertex w) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w e p ih =>
      have he := deleteEdges_adj.mp e
      let lifted := route u v he.1
      have hedge : ∀ f ∈ lifted.edges, f ∈ (expanded.deleteEdges {deleted}).edgeSet := by
        intro f hf
        rw [edgeSet_deleteEdges]
        refine ⟨lifted.edges_subset_edgeSet hf,?_⟩
        intro hdel
        have heq : f = deleted := hdel
        have hOwner := routeOwner u v he.1 f hf
        rw [heq] at hOwner
        exact he.2 hOwner
      exact SimpleGraph.Reachable.trans ⟨lifted.transfer _ hedge⟩ ih
  exact hx.trans ((oldReach path).trans hy.symm)
