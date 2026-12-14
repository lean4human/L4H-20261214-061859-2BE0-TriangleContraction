import Mathlib

open SimpleGraph

noncomputable def capMap {V : Type} (C : Set V) (v : V) : Option C := by
  classical
  exact if h : v ∈ C then some ⟨v, h⟩ else none

def cutEdges {V : Type} (G : SimpleGraph V) (C : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ C, ∃ v ∉ C, e = s(u, v)}

def capRetainedEdges {V : Type} (G : SimpleGraph V) (C : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ v ∈ C, v ∈ e}

noncomputable def capGraph {V : Type} (G : SimpleGraph V) (C : Set V) :
    SimpleGraph (Option C) :=
  fromEdgeSet (Sym2.map (capMap C) '' capRetainedEdges G C)

def cappedGraphClaim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard = 3) → G.IsEdgeConnected 3 →
    ∀ C : Set (Fin n),
      2 ≤ C.ncard → 2 ≤ Cᶜ.ncard → (cutEdges G C).ncard = 3 →
        Set.InjOn (Sym2.map (capMap C)) (capRetainedEdges G C) ∧
        (∀ v, ((capGraph G C).neighborSet v).ncard = 3) ∧
        (capGraph G C).IsEdgeConnected 3
