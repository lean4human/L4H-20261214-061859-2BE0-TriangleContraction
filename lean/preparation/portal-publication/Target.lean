import Mathlib

open SimpleGraph

noncomputable def contractMap {V : Type} (T : Finset V) (v : V) :
    Option {u : V // u ∉ T} := by
  classical
  exact if h : v ∉ T then some ⟨v, h⟩ else none

def insideTriangle {V : Type} (T : Finset V) : Set (Sym2 V) :=
  {e | ∀ v ∈ e, v ∈ T}

noncomputable def contractedGraph {V : Type} (G : SimpleGraph V) (T : Finset V) :
    SimpleGraph (Option {u : V // u ∉ T}) :=
  fromEdgeSet (Sym2.map (contractMap T) '' (G.edgeSet \ insideTriangle T))

noncomputable def contractedProtected {V : Type} (G : SimpleGraph V)
    (T : Finset V) (P : Set (Sym2 V)) : Set (Sym2 (Option {u : V // u ∉ T})) :=
  Sym2.map (contractMap T) '' {
    e ∈ G.edgeSet \ insideTriangle T |
      e ∈ P ∨ ∃ x ∈ T, x ∈ e ∧ ∃ f ∈ P, f ∈ insideTriangle T ∧
        (∀ y ∈ T, y ∈ f ↔ y ≠ x)}

def admissible {V : Type} (G : SimpleGraph V) (P : Set (Sym2 V))
    (M : Finset (Sym2 V)) : Prop :=
  (M : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (M : Set (Sym2 V)) P ∧
    (∀ v, ∀ e ∈ M, ∀ f ∈ M, v ∈ e → v ∈ f → e = f) ∧
    (G.deleteEdges (M : Set (Sym2 V))).Connected ∧
    (G.deleteEdges (M : Set (Sym2 V))).IsEdgeConnected 2

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 6 ≤ n →
    (∀ v, (G.neighborSet v).ncard = 3) → G.IsEdgeConnected 3 →
    ∀ (T : Finset (Fin n)) (P : Set (Sym2 (Fin n))),
      T.card = 3 → (∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v) →
      P ⊆ G.edgeSet → (P ∩ insideTriangle T).ncard ≤ 2 →
      (∀ v, ((contractedGraph G T).neighborSet v).ncard = 3) ∧
      (contractedGraph G T).IsEdgeConnected 3 ∧
      ∀ N : Finset (Sym2 (Option {u : Fin n // u ∉ T})),
        admissible (contractedGraph G T) (contractedProtected G T P) N →
        ∃ M : Finset (Sym2 (Fin n)), admissible G P M ∧ M.card = N.card + 1 ∧
          Sym2.map (contractMap T) '' ((M : Set (Sym2 (Fin n))) \ insideTriangle T) =
            (N : Set (Sym2 (Option {u : Fin n // u ∉ T})))
