import TriangleProof.TriangleCut

open SimpleGraph

private theorem contractMap_inside {V : Type} (T : Finset V) {v : V} (hv : v ∈ T) :
    contractMap T v = none := by
  classical
  simp [contractMap,hv]

private theorem triangle_two_others {V : Type} (T : Finset V) (hT : T.card = 3)
    (x : V) (hx : x ∈ T) :
    ∃ y z : V, y ∈ T ∧ z ∈ T ∧ y ≠ z ∧ x ≠ y ∧ x ≠ z ∧
      ∀ v ∈ T, v = x ∨ v = y ∨ v = z := by
  classical
  have htwo : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx,hT]
  obtain ⟨y,z,hyz,heq⟩ := Finset.card_eq_two.mp htwo
  have hy := Finset.mem_erase.mp (heq.symm ▸ (by simp : y ∈ ({y,z} : Finset V)))
  have hz := Finset.mem_erase.mp (heq.symm ▸ (by simp : z ∈ ({y,z} : Finset V)))
  refine ⟨y,z,hy.2,hz.2,hyz,hy.1.symm,hz.1.symm,?_⟩
  intro v hv
  by_cases he : v = x
  · exact Or.inl he
  · right
    have h := heq ▸ (Finset.mem_erase.mpr ⟨he,hv⟩ : v ∈ T.erase x)
    simpa using h

private theorem small_inner_protection {V : Type} [Finite V] (T : Finset V)
    (hT : T.card = 3) (P : Set (Sym2 V)) (hP : (P ∩ insideTriangle T).ncard ≤ 2) :
    ∃ x y z : V, x ∈ T ∧ y ∈ T ∧ z ∈ T ∧ y ≠ z ∧ x ≠ y ∧ x ≠ z ∧
      (∀ v ∈ T, v = x ∨ v = y ∨ v = z) ∧ s(y,z) ∉ P := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hset⟩ := Finset.card_eq_three.mp hT
  have ha : a ∈ T := by simp [hset]
  have hb : b ∈ T := by simp [hset]
  have hc : c ∈ T := by simp [hset]
  have triangle (v : V) (hv : v ∈ T) : v = a ∨ v = b ∨ v = c := by
    simpa [hset] using hv
  by_cases h1 : s(b,c) ∈ P
  · by_cases h2 : s(a,c) ∈ P
    · by_cases h3 : s(a,b) ∈ P
      · have hsub : ({s(b,c),s(a,c),s(a,b)} : Set (Sym2 V)) ⊆ P ∩ insideTriangle T := by
          intro e he
          rcases (show e = s(b,c) ∨ e = s(a,c) ∨ e = s(a,b) from by simpa using he)
            with rfl|rfl|rfl
          · exact ⟨h1,fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ hb) (· ▸ hc)⟩
          · exact ⟨h2,fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hc)⟩
          · exact ⟨h3,fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩
        have h12 : s(b,c) ≠ s(a,c) := fun h =>
          (Sym2.eq_iff.mp h).elim (fun h => hab h.1.symm) (fun h => hbc h.1)
        have h13 : s(b,c) ≠ s(a,b) := fun h =>
          (Sym2.eq_iff.mp h).elim (fun h => hab h.1.symm) (fun h => hac h.2.symm)
        have h23 : s(a,c) ≠ s(a,b) := fun h =>
          (Sym2.eq_iff.mp h).elim (fun h => hbc h.2.symm) (fun h => hab h.1)
        have habc : ({s(b,c),s(a,c),s(a,b)} : Set (Sym2 V)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [h12,h13]),Set.ncard_pair h23]
        have hlarge := Set.ncard_le_ncard hsub
        omega
      · exact ⟨c,a,b,hc,ha,hb,hab,hac.symm,hbc.symm,
          fun v hv => (triangle v hv).elim (fun h => Or.inr (Or.inl h))
            (fun h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl),h3⟩
    · exact ⟨b,a,c,hb,ha,hc,hac,hab.symm,hbc,
        fun v hv => (triangle v hv).elim (fun h => Or.inr (Or.inl h))
          (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h))),h2⟩
  · exact ⟨a,b,c,ha,hb,hc,hbc,hab,hac,triangle,h1⟩

private theorem lifted_triangle_vertex_unique {V : Type} (G : SimpleGraph V) (T : Finset V)
    (hInj : Set.InjOn (Sym2.map (contractMap T)) (G.edgeSet \ insideTriangle T))
    (N : Finset (Sym2 (Option {u : V // u ∉ T})))
    (hN : ∀ v, ∀ e ∈ N, ∀ f ∈ N, v ∈ e → v ∈ f → e = f)
    {e f : Sym2 V} (he : e ∈ G.edgeSet \ insideTriangle T)
    (hf : f ∈ G.edgeSet \ insideTriangle T)
    (heN : Sym2.map (contractMap T) e ∈ N) (hfN : Sym2.map (contractMap T) f ∈ N)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxe : x ∈ e) (hyf : y ∈ f) : x = y := by
  have hneq := hN none _ heN _ hfN
    (Sym2.mem_map.mpr ⟨x,hxe,contractMap_inside T hx⟩)
    (Sym2.mem_map.mpr ⟨y,hyf,contractMap_inside T hy⟩)
  cases hInj he hf hneq
  by_contra hxy
  have heq : e = s(x,y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hxe,hyf⟩
  apply he.2
  rw [heq]
  exact fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ hx) (· ▸ hy)


noncomputable def triangleOuterLift {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset V)
    (N : Finset (Sym2 (Option {u : V // u ∉ T}))) : Finset (Sym2 V) := by
  classical
  exact (Set.toFinite (G.edgeSet \ insideTriangle T)).toFinset.filter
    (fun e => Sym2.map (contractMap T) e ∈ N)

private theorem mem_triangleOuterLift {V : Type} [Finite V]
    (G : SimpleGraph V) (T : Finset V) (N : Finset (Sym2 (Option {u : V // u ∉ T})))
    (e : Sym2 V) :
    e ∈ triangleOuterLift G T N ↔
      e ∈ G.edgeSet \ insideTriangle T ∧ Sym2.map (contractMap T) e ∈ N := by
  classical
  simp [triangleOuterLift]

structure TriangleLiftWitness {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset V)
    (P : Set (Sym2 V)) (N : Finset (Sym2 (Option {u : V // u ∉ T}))) where
  pivot : V
  first : V
  second : V
  pivot_mem : pivot ∈ T
  first_mem : first ∈ T
  second_mem : second ∈ T
  first_ne_second : first ≠ second
  pivot_ne_first : pivot ≠ first
  pivot_ne_second : pivot ≠ second
  exhaustive : ∀ v ∈ T, v = pivot ∨ v = first ∨ v = second
  opposite_edge : s(first,second) ∈ G.edgeSet
  avoids_protection : s(first,second) ∉ P
  only_pivot_touched : ∀ e ∈ triangleOuterLift G T N, ∀ x ∈ T, x ∈ e → x = pivot

theorem triangle_choose_opposite {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset V)
    (hT : T.card = 3) (clique : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)
    (P : Set (Sym2 V)) (hP : (P ∩ insideTriangle T).ncard ≤ 2)
    (hInj : Set.InjOn (Sym2.map (contractMap T)) (G.edgeSet \ insideTriangle T))
    (N : Finset (Sym2 (Option {u : V // u ∉ T})))
    (hN : admissible (contractedGraph G T) (contractedProtected G T P) N) :
    Nonempty (TriangleLiftWitness G T P N) := by
  classical
  let B := triangleOuterLift G T N
  by_cases hTouch : ∃ e ∈ B, ∃ x ∈ T, x ∈ e
  · obtain ⟨e,he,x,hx,hxe⟩ := hTouch
    obtain ⟨y,z,hy,hz,hyz,hxy,hxz,hevery⟩ := triangle_two_others T hT x hx
    have heEdges := (mem_triangleOuterLift G T N e).mp he
    have hopposite : s(y,z) ∉ P := by
      intro hp
      have hetarget : Sym2.map (contractMap T) e ∈ contractedProtected G T P := by
        refine ⟨e,⟨heEdges.1,Or.inr ⟨x,hx,hxe,s(y,z),hp,?_,?_⟩⟩,rfl⟩
        · exact fun v hv => (Sym2.mem_iff.mp hv).elim (· ▸ hy) (· ▸ hz)
        · intro v hv
          rw [Sym2.mem_iff]
          rcases hevery v hv with rfl|rfl|rfl
          · simp [hxy,hxz]
          · simp [hxy.symm]
          · simp [hxz.symm]
      exact Set.disjoint_left.mp hN.2.1 heEdges.2 hetarget
    refine ⟨⟨x,y,z,hx,hy,hz,hyz,hxy,hxz,hevery,
      (mem_edgeSet (G := G)).mpr (clique y hy z hz hyz),hopposite,?_⟩⟩
    intro f hf v hv hvf
    have hfEdges := (mem_triangleOuterLift G T N f).mp hf
    exact lifted_triangle_vertex_unique G T hInj N hN.2.2.1
      hfEdges.1 heEdges.1 hfEdges.2 heEdges.2 hv hx hvf hxe
  · obtain ⟨x,y,z,hx,hy,hz,hyz,hxy,hxz,hevery,hopposite⟩ := small_inner_protection T hT P hP
    exact ⟨⟨x,y,z,hx,hy,hz,hyz,hxy,hxz,hevery,
      (mem_edgeSet (G := G)).mpr (clique y hy z hz hyz),hopposite,
      fun e he v hv hve => (hTouch ⟨e,he,v,hv,hve⟩).elim⟩⟩

noncomputable def triangleExpandedMatching {V : Type} [Finite V] (G : SimpleGraph V)
    (T : Finset V) (P : Set (Sym2 V)) (N : Finset (Sym2 (Option {u : V // u ∉ T})))
    (w : TriangleLiftWitness G T P N) : Finset (Sym2 V) := by
  classical
  exact insert s(w.first,w.second) (triangleOuterLift G T N)

private theorem triangle_opposite_inside {V : Type} [Finite V] {G : SimpleGraph V}
    {T : Finset V} {P : Set (Sym2 V)} {N} (w : TriangleLiftWitness G T P N) :
    s(w.first,w.second) ∈ insideTriangle T :=
  fun _ hv => (Sym2.mem_iff.mp hv).elim (· ▸ w.first_mem) (· ▸ w.second_mem)

theorem triangle_expanded_matching_fields {V : Type} [Finite V]
    (G : SimpleGraph V) (T : Finset V) (P : Set (Sym2 V))
    (N : Finset (Sym2 (Option {u : V // u ∉ T}))) (w : TriangleLiftWitness G T P N)
    (hInj : Set.InjOn (Sym2.map (contractMap T)) (G.edgeSet \ insideTriangle T))
    (hImage : (contractedGraph G T).edgeSet = Sym2.map (contractMap T) '' (G.edgeSet \ insideTriangle T))
    (hN : admissible (contractedGraph G T) (contractedProtected G T P) N) :
    let M := triangleExpandedMatching G T P N w
    ↑M ⊆ G.edgeSet ∧ Disjoint (↑M : Set (Sym2 V)) P ∧
    (∀ v, ∀ e ∈ M, ∀ f ∈ M, v ∈ e → v ∈ f → e = f) ∧ M.card = N.card + 1 ∧
    Sym2.map (contractMap T) '' ((↑M : Set (Sym2 V)) \ insideTriangle T) = ↑N := by
  classical
  let B := triangleOuterLift G T N
  let M := triangleExpandedMatching G T P N w
  let added := s(w.first,w.second)
  have added_inside : added ∈ insideTriangle T := triangle_opposite_inside w
  have added_not : added ∉ B := fun he =>
    ((mem_triangleOuterLift G T N _).mp he).1.2 added_inside
  have hmem (e : Sym2 V) : e ∈ M ↔ e = added ∨ e ∈ B := Finset.mem_insert
  have proj (e : Sym2 V) (he : e ∈ B) :=
    (mem_triangleOuterLift G T N e).mp he
  change (M : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (↑M : Set (Sym2 V)) P ∧
    (∀ v, ∀ e ∈ M, ∀ f ∈ M, v ∈ e → v ∈ f → e = f) ∧ M.card = N.card + 1 ∧
    Sym2.map (contractMap T) '' ((↑M : Set (Sym2 V)) \ insideTriangle T) = ↑N
  have disjVertex (v : V) (hv : v ∈ added) (e : Sym2 V) (he : e ∈ B) (hve : v ∈ e) : False := by
    have same := w.only_pivot_touched e he v (added_inside v hv) hve
    rcases Sym2.mem_iff.mp hv with h|h
    · exact w.pivot_ne_first (same ▸ h)
    · exact w.pivot_ne_second (same ▸ h)
  have imageB : B.image (Sym2.map (contractMap T)) = N := by
    ext d
    constructor
    · intro hm
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
      exact (proj e he).2
    · intro hd
      obtain ⟨e,he,heq⟩ := hImage ▸ hN.1 hd
      exact Finset.mem_image.mpr ⟨e,(mem_triangleOuterLift G T N e).mpr ⟨he,heq.symm ▸ hd⟩,heq⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro e he
    rcases (hmem e).mp he with rfl|heB
    · exact w.opposite_edge
    · exact (proj e heB).1.1
  · apply Set.disjoint_left.mpr
    intro e he hp
    rcases (hmem e).mp he with rfl|heB
    · exact w.avoids_protection hp
    · have hprot : Sym2.map (contractMap T) e ∈ contractedProtected G T P :=
        ⟨e,⟨(proj e heB).1,Or.inl hp⟩,rfl⟩
      exact Set.disjoint_left.mp hN.2.1 (proj e heB).2 hprot
  · intro v e he f hf hve hvf
    rcases (hmem e).mp he with rfl|heB <;> rcases (hmem f).mp hf with rfl|hfB
    · rfl
    · exact (disjVertex v hve f hfB hvf).elim
    · exact (disjVertex v hvf e heB hve).elim
    · apply hInj (proj e heB).1 (proj f hfB).1
      exact hN.2.2.1 (contractMap T v) _ (proj e heB).2 _ (proj f hfB).2
        (Sym2.mem_map.mpr ⟨v,hve,rfl⟩) (Sym2.mem_map.mpr ⟨v,hvf,rfl⟩)
  · change (insert added B).card = N.card + 1
    rw [Finset.card_insert_of_notMem added_not,← imageB,Finset.card_image_of_injOn]
    exact hInj.mono (fun e he => (proj e he).1)
  · have eqB : (↑M : Set (Sym2 V)) \ insideTriangle T = ↑B := by
      ext e
      constructor
      · rintro ⟨he,hout⟩
        rcases (hmem e).mp he with rfl|heB
        · exact (hout added_inside).elim
        · exact heB
      · exact fun he => ⟨(hmem e).mpr (Or.inr he),(proj e he).1.2⟩
    rw [eqB,← imageB,Finset.coe_image]
