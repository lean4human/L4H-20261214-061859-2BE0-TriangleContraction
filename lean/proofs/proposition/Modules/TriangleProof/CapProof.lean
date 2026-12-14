import TriangleProof.CapDefinitions
import Mathlib

open SimpleGraph

private theorem cap_cut_mem {V : Type} (G : SimpleGraph V) (C : Set V) (u v : V) :
    s(u,v) ∈ cutEdges G C ↔ G.Adj u v ∧
      (u ∈ C ∧ v ∉ C ∨ v ∈ C ∧ u ∉ C) := by
  constructor
  · rintro ⟨hadj,a,ha,b,hb,hedge⟩
    refine ⟨(mem_edgeSet (G := G)).mp hadj,?_⟩
    rcases Sym2.eq_iff.mp hedge with h | h
    · exact Or.inl ⟨h.1.symm ▸ ha,h.2.symm ▸ hb⟩
    · exact Or.inr ⟨h.2.symm ▸ ha,h.1.symm ▸ hb⟩
  · rintro ⟨hadj,h|h⟩
    · exact ⟨(mem_edgeSet (G := G)).mpr hadj,u,h.1,v,h.2,rfl⟩
    · exact ⟨(mem_edgeSet (G := G)).mpr hadj,v,h.1,u,h.2,Sym2.eq_swap⟩

private theorem cap_cut_lower {V : Type} [Finite V] (G : SimpleGraph V) (C : Set V)
    (hconn : G.IsEdgeConnected 3) (a b : V) (ha : a ∈ C) (hb : b ∉ C) :
    3 ≤ (cutEdges G C).ncard := by
  classical
  by_contra! ht
  have he : (cutEdges G C).encard < 3 := by
    rw [← (Set.toFinite (cutEdges G C)).cast_ncard_eq]
    exact_mod_cast ht
  obtain ⟨p⟩ := hconn a b (s := cutEdges G C) he
  have follows {u v : V} (q : (G.deleteEdges (cutEdges G C)).Walk u v) :
      u ∈ C → v ∈ C := by
    induction q with
    | nil => exact id
    | cons h _ ih =>
      intro hv
      apply ih
      by_contra hn
      exact (deleteEdges_adj.mp h).2 ((cap_cut_mem G C _ _).mpr
        ⟨(deleteEdges_adj.mp h).1,Or.inl ⟨hv,hn⟩⟩)
  exact hb (follows p ha)

private theorem cap_cut_remove_vertex_subset {V : Type} (G : SimpleGraph V)
    (C : Set V) (u : V) (hu : u ∈ C) :
    cutEdges G (C \ {u}) ⊆
      (cutEdges G C \ G.incidenceSet u) ∪ (G.incidenceSet u \ cutEdges G C) := by
  intro e he
  obtain ⟨hadj,a,ha,b,hb,rfl⟩ := he
  have hab := (mem_edgeSet (G := G)).mp hadj
  have hane : a ≠ u := ha.2
  by_cases hub : b = u
  · subst b
    right
    exact ⟨G.mk'_mem_incidenceSet_right_iff.mpr hab,
      fun hc => ((cap_cut_mem G C _ _).mp hc).2.elim
        (fun h => h.2 hu) (fun h => h.2 ha.1)⟩
  · left
    have hbn : b ∉ C := fun h => hb ⟨h,hub⟩
    exact ⟨(cap_cut_mem G C _ _).mpr ⟨hab,Or.inl ⟨ha.1,hbn⟩⟩,
      fun hi => ((G.mk'_mem_incidenceSet_iff).mp hi).2.elim
        (fun e => hane e.symm) (fun e => hub e.symm)⟩

private theorem cap_at_most_one_cross_at_vertex {V : Type} [Finite V]
    (G : SimpleGraph V) (C : Set V) (hconn : G.IsEdgeConnected 3)
    (hdegree : ∀ v, (G.neighborSet v).ncard = 3) (hc : 2 ≤ C.ncard)
    (houtside : ∃ b, b ∉ C) (hcut : (cutEdges G C).ncard = 3)
    {u a b : V} (hu : u ∈ C) (ha : a ∉ C) (hb : b ∉ C)
    (hua : G.Adj u a) (hub : G.Adj u b) : a = b := by
  classical
  by_contra! hne
  let cross := cutEdges G C
  let incident := G.incidenceSet u
  have hsubset : ({s(u,a),s(u,b)} : Set (Sym2 V)) ⊆ cross ∩ incident := by
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact ⟨(cap_cut_mem G C _ _).mpr ⟨hua,Or.inl ⟨hu,ha⟩⟩,
        G.mk'_mem_incidenceSet_left_iff.mpr hua⟩
    · obtain rfl : e = s(u,b) := he
      exact ⟨(cap_cut_mem G C _ _).mpr ⟨hub,Or.inl ⟨hu,hb⟩⟩,
        G.mk'_mem_incidenceSet_left_iff.mpr hub⟩
  have htwo : 2 ≤ (cross ∩ incident).ncard := by
    have hd : s(u,a) ≠ s(u,b) := by
      simp only [ne_eq,Sym2.eq_iff,true_and]
      exact fun h => h.elim hne (fun h => hne (h.2.trans h.1))
    have le := Set.ncard_le_ncard hsubset
    rwa [Set.ncard_pair hd] at le
  have hinc : incident.ncard = 3 := by
    let : Fintype (G.neighborSet u) := Fintype.ofFinite _
    change (G.incidenceSet u).ncard = 3
    rw [G.ncard_incidenceSet,← G.ncard_neighborSet,hdegree]
  have hcrossCard : cross.ncard = 3 := hcut
  have ca := Set.ncard_sdiff'' (t := cross) (s := incident) (Set.toFinite _)
  have cb := Set.ncard_sdiff'' (t := incident) (s := cross) (Set.toFinite _)
  rw [Set.inter_comm incident cross,hinc] at cb
  have hs := Set.ncard_le_ncard (cap_cut_remove_vertex_subset G C u hu)
  have hs' := Set.ncard_union_le (cross \ incident) (incident \ cross)
  obtain ⟨x,hx,hxu⟩ := C.exists_ne_of_one_lt_ncard (by omega) u
  obtain ⟨y,hy⟩ := houtside
  have lower := cap_cut_lower G (C \ {u}) hconn x y
    (show x ∈ C \ {u} from ⟨hx,hxu⟩) (fun h => hy h.1)
  change (cutEdges G (C \ {u})).ncard ≤ ((cross \ incident) ∪ (incident \ cross)).ncard at hs
  omega

private theorem capMap_eq_none {V : Type} (C : Set V) (v : V) :
    capMap C v = none ↔ v ∉ C := by
  classical
  by_cases h : v ∈ C <;> simp [capMap,h]

private theorem capMap_eq_some {V : Type} (C : Set V) (v : V) (x : C) :
    capMap C v = some x ↔ v = x.val := by
  classical
  by_cases h : v ∈ C
  · simp [capMap,h,Subtype.ext_iff]
  · simp [capMap,h,ne_of_mem_of_not_mem x.property h |>.symm]

private theorem capMap_surjective {V : Type} {C : Set V} (houtside : ∃ v, v ∉ C) :
    Function.Surjective (capMap C) := by
  rintro (_|x)
  · obtain ⟨v,hv⟩ := houtside
    exact ⟨v,(capMap_eq_none C v).mpr hv⟩
  · exact ⟨x.val,(capMap_eq_some C x.val x).mpr rfl⟩

private theorem capMap_edge_match {V : Type} (G : SimpleGraph V) (C : Set V)
    (hcross : ∀ ⦃x a b : V⦄, x ∈ C → a ∉ C → b ∉ C → G.Adj x a → G.Adj x b → a = b)
    {a b u v : V} (ha : a ∈ C ∨ b ∈ C) (hab : G.Adj a b) (huv : G.Adj u v)
    (hx : capMap C a = capMap C u) (hy : capMap C b = capMap C v) :
    s(a,b) = s(u,v) := by
  classical
  have same {x y : V} (h : x ∈ C) (heq : capMap C x = capMap C y) : x = y := by
    exact ((capMap_eq_some C y ⟨x,h⟩).mp
      (heq.symm.trans ((capMap_eq_some C x ⟨x,h⟩).mpr rfl))).symm
  have outside {x y : V} (h : x ∉ C) (heq : capMap C x = capMap C y) : y ∉ C :=
    (capMap_eq_none C _).mp (heq.symm.trans ((capMap_eq_none C _).mpr h))
  rcases ha with ha|hb
  · cases same ha hx
    by_cases hb : b ∈ C
    · cases same hb hy
      rfl
    · cases hcross ha hb (outside hb hy) hab huv
      rfl
  · cases same hb hy
    by_cases ha : a ∈ C
    · cases same ha hx
      rfl
    · cases hcross hb ha (outside ha hx) hab.symm huv.symm
      rfl

private theorem cap_injective {V : Type} (G : SimpleGraph V) (C : Set V)
    (hcross : ∀ ⦃x a b : V⦄, x ∈ C → a ∉ C → b ∉ C → G.Adj x a → G.Adj x b → a = b) :
    Set.InjOn (Sym2.map (capMap C)) (capRetainedEdges G C) := by
  intro e he f hf hmap
  induction e using Sym2.inductionOn with
  | hf a b =>
    induction f using Sym2.inductionOn with
    | hf u v =>
      obtain ⟨hab,z,hz,hmem⟩ := he
      have ha : a ∈ C ∨ b ∈ C := by
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact Or.inl hz
        · exact Or.inr hz
      have hadj : G.Adj a b := (mem_edgeSet (G := G)).mp hab
      have hadj' : G.Adj u v := (mem_edgeSet (G := G)).mp hf.1
      rw [Sym2.map_mk,Sym2.map_mk,Sym2.eq_iff] at hmap
      rcases hmap with hsame | hswap
      · exact capMap_edge_match G C hcross ha hadj hadj' hsame.1 hsame.2
      · exact (capMap_edge_match G C hcross ha hadj hadj'.symm hswap.1 hswap.2).trans Sym2.eq_swap

private theorem capMap_retains_distinct {V : Type} (G : SimpleGraph V) (C : Set V)
    {a b : V} (hab : G.Adj a b) (htouch : a ∈ C ∨ b ∈ C) :
    capMap C a ≠ capMap C b := by
  intro he
  rcases htouch with h | h
  · have hmap := (capMap_eq_some C a ⟨a,h⟩).mpr rfl
    exact hab.ne (((capMap_eq_some C b ⟨a,h⟩).mp (he.symm.trans hmap)).symm)
  · have hmap := (capMap_eq_some C b ⟨b,h⟩).mpr rfl
    exact hab.ne ((capMap_eq_some C a ⟨b,h⟩).mp (he.trans hmap))

private theorem cap_adj_ne {V : Type} (G : SimpleGraph V) (C : Set V)
    {a b : V} (hab : G.Adj a b) (hne : capMap C a ≠ capMap C b) :
    s(a,b) ∈ capRetainedEdges G C := by
  classical
  refine ⟨(mem_edgeSet (G := G)).mpr hab,?_⟩
  by_cases ha : a ∈ C
  · exact ⟨a,ha,by simp⟩
  · have hb : b ∈ C := by
      by_contra hb
      exact hne (((capMap_eq_none C a).mpr ha).trans ((capMap_eq_none C b).mpr hb).symm)
    exact ⟨b,hb,by simp⟩

private theorem cap_edge_connectivity {V : Type} (G : SimpleGraph V) (C : Set V)
    (houtside : ∃ v, v ∉ C) (hinj : Set.InjOn (Sym2.map (capMap C)) (capRetainedEdges G C))
    (hconn : G.IsEdgeConnected 3) : (capGraph G C).IsEdgeConnected 3 := by
  classical
  rw [isEdgeConnected_iff]
  intro deleted hsmall v w
  let mapped := Sym2.map (capMap C)
  let original := {e ∈ capRetainedEdges G C | mapped e ∈ deleted}
  have hinj' : Set.InjOn mapped original := hinj.mono (fun _ he => he.1)
  have hsize : original.encard < 3 := by
    rw [← hinj'.encard_image]
    have hsub : mapped '' original ⊆ deleted := by
      intro f hf
      obtain ⟨e,he,hf⟩ := hf
      rw [← hf]
      exact he.2
    exact (Set.encard_mono hsub).trans_lt hsmall
  obtain ⟨a,rfl⟩ := capMap_surjective houtside v
  obtain ⟨b,rfl⟩ := capMap_surjective houtside w
  obtain ⟨p⟩ := hconn a b (s := original) hsize
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z e p ih =>
    by_cases he : capMap C x = capMap C y
    · rwa [he]
    · apply SimpleGraph.Reachable.trans _ ih
      apply SimpleGraph.Adj.reachable
      rw [deleteEdges_adj,capGraph,fromEdgeSet_adj]
      have orig := (deleteEdges_adj.mp e)
      have hkeep := cap_adj_ne G C orig.1 he
      exact ⟨⟨⟨s(x,y),hkeep,rfl⟩,he⟩,fun h => orig.2 ⟨hkeep,h⟩⟩

theorem cap_edgeSet {V : Type} (G : SimpleGraph V) (C : Set V) :
    (capGraph G C).edgeSet = Sym2.map (capMap C) '' capRetainedEdges G C := by
  rw [capGraph,edgeSet_fromEdgeSet]
  apply Set.Subset.antisymm Set.sdiff_subset
  intro t ht
  refine ⟨ht,?_⟩
  rcases ht with ⟨e,he,rfl⟩
  intro hd
  induction e using Sym2.inductionOn with
  | hf a b =>
    obtain ⟨hab,z,hz,hm⟩ := he
    have ha : a ∈ C ∨ b ∈ C := by
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
    have hn := capMap_retains_distinct G C ((mem_edgeSet (G := G)).mp hab) ha
    rw [Sym2.map_mk,Sym2.mem_diagSet,Sym2.mk_isDiag_iff] at hd
    exact hn hd

private theorem cap_incidence_some {V : Type} (G : SimpleGraph V) (C : Set V) (x : C) :
    (capGraph G C).incidenceSet (some x) = Sym2.map (capMap C) '' G.incidenceSet x.val := by
  ext e
  constructor
  · intro he
    obtain ⟨e',he',rfl⟩ := cap_edgeSet G C ▸ he.1
    obtain ⟨u,hu,hu'⟩ := Sym2.mem_map.mp he.2
    cases (capMap_eq_some C u x).mp hu'
    exact ⟨e',⟨he'.1,hu⟩,rfl⟩
  · rintro ⟨e',he',rfl⟩
    have hr : e' ∈ capRetainedEdges G C := ⟨he'.1,x.val,x.property,he'.2⟩
    exact ⟨(cap_edgeSet G C).symm ▸ ⟨e',hr,rfl⟩,
      Sym2.mem_map.mpr ⟨x.val,he'.2,(capMap_eq_some C x.val x).mpr rfl⟩⟩

private theorem cap_outside_cut {V : Type} (G : SimpleGraph V) (C : Set V) (e : Sym2 V)
    (h : e ∈ capRetainedEdges G C) (v : V) (hv : v ∈ e) (hvn : v ∉ C) :
    e ∈ cutEdges G C := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    obtain ⟨hadj,u,hu,hum⟩ := h
    have hcross : a ∈ C ∧ b ∉ C ∨ b ∈ C ∧ a ∉ C := by
      rcases Sym2.mem_iff.mp hv with he | he <;>
      rcases Sym2.mem_iff.mp hum with hu' | hu' <;> subst v <;> subst u
      · exact (hvn hu).elim
      · exact Or.inr ⟨hu,hvn⟩
      · exact Or.inl ⟨hu,hvn⟩
      · exact (hvn hu).elim
    exact (cap_cut_mem G C _ _).mpr ⟨(mem_edgeSet (G := G)).mp hadj,hcross⟩

private theorem cap_incidence_none {V : Type} (G : SimpleGraph V) (C : Set V) :
    (capGraph G C).incidenceSet none = Sym2.map (capMap C) '' cutEdges G C := by
  ext e
  constructor
  · intro he
    obtain ⟨e',he',rfl⟩ := cap_edgeSet G C ▸ he.1
    obtain ⟨v,hv,hmap⟩ := Sym2.mem_map.mp he.2
    exact ⟨e',cap_outside_cut G C e' he' v hv ((capMap_eq_none C v).mp hmap),rfl⟩
  · rintro ⟨e',he',rfl⟩
    obtain ⟨hadj,u,hu,v,hv,rfl⟩ := he'
    have hr : s(u,v) ∈ capRetainedEdges G C := ⟨hadj,u,hu,by simp⟩
    exact ⟨(cap_edgeSet G C).symm ▸ ⟨s(u,v),hr,rfl⟩,
      Sym2.mem_map.mpr ⟨v,by simp,(capMap_eq_none C v).mpr hv⟩⟩

private theorem cap_degree {V : Type} [Finite V] (G : SimpleGraph V) (C : Set V)
    (hinj : Set.InjOn (Sym2.map (capMap C)) (capRetainedEdges G C))
    (hdeg : ∀ v, (G.neighborSet v).ncard = 3) (hcut : (cutEdges G C).ncard = 3)
    (v : Option C) : ((capGraph G C).neighborSet v).ncard = 3 := by
  classical
  let : Fintype ((capGraph G C).neighborSet v) := Fintype.ofFinite _
  rw [(capGraph G C).ncard_neighborSet,← (capGraph G C).ncard_incidenceSet]
  cases v with
  | none =>
    rw [cap_incidence_none]
    have hinj' := hinj.mono (show cutEdges G C ⊆ capRetainedEdges G C from by
      rintro _ ⟨ha,u,hu,w,_,rfl⟩
      exact ⟨ha,u,hu,by simp⟩)
    rw [hinj'.ncard_image,hcut]
  | some x =>
    rw [cap_incidence_some]
    have hinj' := hinj.mono (show G.incidenceSet x.val ⊆ capRetainedEdges G C from
      fun _ he => ⟨he.1,x.val,x.property,he.2⟩)
    let : Fintype (G.neighborSet x.val) := Fintype.ofFinite _
    rw [hinj'.ncard_image,G.ncard_incidenceSet,← G.ncard_neighborSet,hdeg]

theorem capGraphConclusion : cappedGraphClaim := by
  classical
  intro n G degree conn C hC hOther hcut
  obtain ⟨other,hOther'⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Cᶜ.ncard ≠ 0)
  have houtside : ∃ v, v ∉ C := ⟨other,hOther'⟩
  have hinj := cap_injective G C (fun {_ _ _} =>
    cap_at_most_one_cross_at_vertex G C conn degree hC houtside hcut)
  exact ⟨hinj,cap_degree G C hinj degree hcut,cap_edge_connectivity G C houtside hinj conn⟩
