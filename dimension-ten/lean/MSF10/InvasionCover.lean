import MSF10.Invasion

/-! The labelled tree cover for critical weighted cluster occupation. -/

noncomputable section

namespace MSF10

open List (Perm)
open MeasureTheory Set SimpleGraph OneSided
open WP2 (Site)
open MSF.Highdim (SpreadBond SpreadWgt spreadLaw spreadOpened spreadGraph spreadCluster)
open scoped Classical ENNReal

open private treeWitness treeLeafWeight occupation_moment_eq measurable_invasion_cluster
  from MSF10.Invasion
open private nearestLabels nearestLabels_preserving nearestCluster_eq sourceWitness
  from MSF10.FiniteSource
open private apart certified from MSF.Highdim.ProofTwoSoftSets
open private spreadOpened_symm spreadWeight_eq_label from MSF.Highdim.ProofForestLower

/-- The terminal list in the left-to-right order of the plane tree. -/
private def treeTerminals : (T : BinaryTree Unit) → InvasionTreeSites T → List (Site dd)
  | .nil, y => [y]
  | .node _ l r, (_, u, v) => treeTerminals l u ++ treeTerminals r v

private theorem treeTerminals_length (T : BinaryTree Unit) (z : InvasionTreeSites T) :
    (treeTerminals T z).length = T.numNodes + 1 := by
  induction T with
  | nil => rfl
  | node _ l r hl hr =>
    obtain ⟨_, u, v⟩ := z
    simp only [treeTerminals, List.length_append, hl u, hr v, BinaryTree.numNodes]
    omega

private theorem treeTerminals_weight (w : Site dd → ℝ) (T : BinaryTree Unit)
    (z : InvasionTreeSites T) :
    ((treeTerminals T z).map (fun x => ENNReal.ofReal (w x))).prod = treeLeafWeight w T z := by
  induction T with
  | nil => simp [treeTerminals, treeLeafWeight]
  | node _ l r hl hr =>
    obtain ⟨_, u, v⟩ := z
    simp [treeTerminals, treeLeafWeight, hl u, hr v]

/-- A plane binary tree of walks with a stem from the root to its first junction. -/
private inductive WalkDiagram {V : Type*} (G : SimpleGraph V) : V → Type _
  | terminal {o y : V} (stem : G.Walk o y) : WalkDiagram G o
  | junction {o a : V} (stem : G.Walk o a) (left right : WalkDiagram G a) : WalkDiagram G o

namespace WalkDiagram

variable {V : Type*} {G : SimpleGraph V} {o x y : V}

private def terminals : {a : V} → WalkDiagram G a → List V
  | _, @terminal _ _ _ y _ => [y]
  | _, .junction _ l r => terminals l ++ terminals r

private def vertices : {a : V} → WalkDiagram G a → List V
  | _, .terminal p => p.support
  | _, .junction p l r => p.support ++ (vertices l ++ vertices r)

private def edges : {a : V} → WalkDiagram G a → List (Sym2 V)
  | _, .terminal p => p.edges
  | _, .junction p l r => p.edges ++ (edges l ++ edges r)

private theorem root_mem_vertices (D : WalkDiagram G o) : o ∈ D.vertices := by
  cases D <;> simp [vertices]

private theorem mem_vertices_of_mem_edge (D : WalkDiagram G o) {e : Sym2 V}
    (he : e ∈ D.edges) (hx : x ∈ e) : x ∈ D.vertices := by
  induction D with
  | terminal p => exact Walk.mem_support_of_mem_edges he hx
  | junction p l r hl hr =>
    simp only [edges, List.mem_append] at he
    rcases he with he | he | he
    · exact List.mem_append_left _ (Walk.mem_support_of_mem_edges he hx)
    · exact List.mem_append_right _ (List.mem_append_left _ (hl he))
    · exact List.mem_append_right _ (List.mem_append_right _ (hr he))

/-- Attach a branch at the stem containing its starting vertex. Splitting that stem
preserves the multiset of old edges and adds one terminal, even for an empty branch. -/
private theorem attach (D : WalkDiagram G o) (q : G.Walk x y) (hx : x ∈ D.vertices) :
    ∃ E : WalkDiagram G o, E.terminals.Perm (y :: D.terminals) ∧
      E.edges.Perm (q.edges ++ D.edges) := by
  induction D with
  | terminal p =>
    change x ∈ p.support at hx
    let a := p.takeUntil x hx
    let b := p.dropUntil x hx
    have hs : a.edges ++ b.edges = p.edges := by rw [← Walk.edges_append, Walk.take_spec]
    refine ⟨.junction a (.terminal q) (.terminal b), List.Perm.refl _, ?_⟩
    change (a.edges ++ (q.edges ++ b.edges)).Perm (q.edges ++ p.edges)
    rw [← hs]
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := a.edges) (l₂ := q.edges)).append_right b.edges
  | junction p l r hl hr =>
    simp only [vertices, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · let a := p.takeUntil x hx
      let b := p.dropUntil x hx
      have hs : a.edges ++ b.edges = p.edges := by rw [← Walk.edges_append, Walk.take_spec]
      refine ⟨.junction a (.terminal q) (.junction b l r), List.Perm.refl _, ?_⟩
      change (a.edges ++ (q.edges ++ (b.edges ++ (l.edges ++ r.edges)))).Perm
        (q.edges ++ (p.edges ++ (l.edges ++ r.edges)))
      rw [← hs]
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := a.edges) (l₂ := q.edges)).append_right
          (b.edges ++ (l.edges ++ r.edges))
    · obtain ⟨l', hTerm, hEdge⟩ := hl hx
      refine ⟨.junction p l' r, hTerm.append_right _, ?_⟩
      change (p.edges ++ (l'.edges ++ r.edges)).Perm (q.edges ++ (p.edges ++ (l.edges ++ r.edges)))
      refine ((hEdge.append_right _).append_left _).trans ?_
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := p.edges) (l₂ := q.edges)).append_right (l.edges ++ r.edges)
    · obtain ⟨r', hTerm, hEdge⟩ := hr hx
      refine ⟨.junction p l r', ((hTerm.append_left _).trans ?_), ?_⟩
      · exact List.perm_middle
      · change (p.edges ++ (l.edges ++ r'.edges)).Perm (q.edges ++ (p.edges ++ (l.edges ++ r.edges)))
        refine ((hEdge.append_left _).append_left _).trans ?_
        simpa only [List.append_assoc] using
          (List.perm_append_comm (l₁ := p.edges ++ l.edges) (l₂ := q.edges)).append_right r.edges

/-- Follow a walk towards a set until it first reaches the set. Every edge in
this prefix has an endpoint outside the set. -/
private theorem firstHit (S : Set V) (p : G.Walk y o) (ho : o ∈ S) :
    ∃ x ∈ S, ∃ q : G.Walk y x, ∀ e ∈ q.edges, ∃ v ∈ e, v ∉ S := by
  induction p with
  | nil => exact ⟨_, ho, .nil, by simp⟩
  | @cons u v _ huv p ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, .nil, by simp⟩
    · obtain ⟨a, ha, q, hq⟩ := ih ho
      refine ⟨a, ha, .cons huv q, fun e he => ?_⟩
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨u, by simp, hu⟩
      · exact hq _ he

private theorem of_terminals (o y : V) (s : List V) (hy : G.Reachable o y)
    (hs : ∀ z ∈ s, G.Reachable o z) :
    ∃ D : WalkDiagram G o, D.terminals.Perm (s ++ [y]) ∧ D.edges.Nodup := by
  induction s with
  | nil =>
    obtain ⟨p, hp⟩ := hy.exists_isPath
    exact ⟨.terminal p, List.Perm.refl _, hp.isTrail.edges_nodup⟩
  | cons z s ih =>
    obtain ⟨D, hTerm, hEdge⟩ := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    obtain ⟨p⟩ := (hs z (List.mem_cons_self ..)).symm
    obtain ⟨x, hx, q, hq⟩ := firstHit {v | v ∈ D.vertices} p D.root_mem_vertices
    let b := q.reverse.bypass
    have hb : b.edges.Disjoint D.edges := by
      apply List.disjoint_left.mpr
      intro e he hD
      have hqr : e ∈ q.reverse.edges := q.reverse.edges_bypass_subset_edges he
      rw [Walk.edges_reverse, List.mem_reverse] at hqr
      obtain ⟨v, hv, hnv⟩ := hq e hqr
      exact hnv (D.mem_vertices_of_mem_edge hD hv)
    obtain ⟨E, hET, hEE⟩ := D.attach b hx
    exact ⟨E, hET.trans (hTerm.cons _), hEE.nodup_iff.mpr
      (q.reverse.bypass_isPath.isTrail.edges_nodup.append hEdge hb)⟩

end WalkDiagram

private def criticalOpenGraph (ω : SpreadWgt dd 1) : SimpleGraph (Site dd) where
  Adj := spreadOpened ω pc
  symm := ⟨fun _ _ => spreadOpened_symm⟩
  loopless := ⟨fun _ h => (spreadGraph dd 1).loopless.irrefl _ h.1⟩

private def diagramBonds (es : List (Sym2 (Site dd))) : Finset (SpreadBond dd 1) :=
  es.toFinset.preimage Subtype.val Subtype.val_injective.injOn

private theorem mem_diagramBonds {es : List (Sym2 (Site dd))} {e : SpreadBond dd 1} :
    e ∈ diagramBonds es ↔ e.val ∈ es := by simp [diagramBonds]

private theorem diagramBonds_append (es fs : List (Sym2 (Site dd))) :
    diagramBonds (es ++ fs) = diagramBonds es ∪ diagramBonds fs := by
  ext e
  simp [mem_diagramBonds]

private theorem diagramBonds_disjoint {es fs : List (Sym2 (Site dd))} (h : es.Disjoint fs) :
    Disjoint (diagramBonds es) (diagramBonds fs) :=
  Finset.disjoint_left.mpr fun _ he hf =>
    List.disjoint_left.mp h (mem_diagramBonds.mp he) (mem_diagramBonds.mp hf)

private theorem certified_walk {ω : SpreadWgt dd 1} {x y : Site dd}
    (p : (criticalOpenGraph ω).Walk x y) : certified univ x y (diagramBonds p.edges) := by
  induction p with
  | nil => exact ⟨mem_univ _, mem_univ _, .refl⟩
  | @cons u v _ huv p ih =>
    have ha : (spreadGraph dd 1).Adj u v := huv.1
    let e : SpreadBond dd 1 := ⟨s(u, v), ha⟩
    have he : e ∈ diagramBonds (Walk.cons huv p).edges := mem_diagramBonds.mpr (by simp [e])
    refine ⟨mem_univ _, mem_univ _, ?_⟩
    apply Relation.ReflTransGen.head (b := v) ⟨mem_univ _, mem_univ _, e, he, rfl⟩
    refine ih.2.2.mono ?_ _ _
    rintro a b ⟨ha, hb, f, hf, heq⟩
    exact ⟨ha, hb, f, mem_diagramBonds.mpr (List.mem_cons_of_mem _ (mem_diagramBonds.mp hf)), heq⟩

namespace WalkDiagram

private def shape {G : SimpleGraph (Site dd)} :
    {a : Site dd} → WalkDiagram G a → BinaryTree Unit
  | _, .terminal _ => .nil
  | _, .junction _ l r => .node () (shape l) (shape r)

private def sites {G : SimpleGraph (Site dd)} :
    {a : Site dd} → (D : WalkDiagram G a) → InvasionTreeSites D.shape
  | _, @terminal _ _ _ y _ => y
  | _, @junction _ _ _ a _ l r => (a, sites l, sites r)

private theorem shape_terminals {G : SimpleGraph (Site dd)} {o : Site dd} (D : WalkDiagram G o) :
    treeTerminals D.shape D.sites = D.terminals := by
  induction D with
  | terminal => rfl
  | junction p l r hl hr => simp [shape, sites, treeTerminals, terminals, hl, hr]

private theorem witness {ω : SpreadWgt dd 1} {o : Site dd} (D : WalkDiagram (criticalOpenGraph ω) o)
    (hD : D.edges.Nodup) : treeWitness o D.shape D.sites (diagramBonds D.edges) := by
  induction D with
  | terminal p => exact certified_walk p
  | @junction _ a p l r hl hr =>
    change (p.edges ++ (l.edges ++ r.edges)).Nodup at hD
    let P := diagramBonds p.edges
    let L := diagramBonds l.edges
    let R := diagramBonds r.edges
    change apart (certified univ _ a) (apart (treeWitness a l.shape l.sites)
      (treeWitness a r.shape r.sites)) (diagramBonds (p.edges ++ (l.edges ++ r.edges)))
    rw [diagramBonds_append p.edges, diagramBonds_append l.edges]
    refine ⟨P, L ∪ R, Finset.subset_union_left, Finset.subset_union_right, ?_, certified_walk p,
      L, R, Finset.subset_union_left, Finset.subset_union_right, ?_, ?_, ?_⟩
    · rw [← diagramBonds_append]
      exact diagramBonds_disjoint hD.disjoint
    · exact diagramBonds_disjoint hD.of_append_right.disjoint
    · exact hl hD.of_append_right.of_append_left
    · exact hr hD.of_append_right.of_append_right

private theorem has_open_edges {ω : SpreadWgt dd 1} {o : Site dd}
    (D : WalkDiagram (criticalOpenGraph ω) o) : ∀ e ∈ diagramBonds D.edges, (ω e : ℝ) ≤ pc := by
  have hEdge : ∀ b ∈ D.edges, b ∈ (criticalOpenGraph ω).edgeSet := by
    induction D with
    | terminal p => exact fun _ hb => p.edges_subset_edgeSet hb
    | junction p l r hl hr =>
      intro b hb
      simp only [edges, List.mem_append] at hb
      exact hb.elim (fun h => p.edges_subset_edgeSet h) (fun h => h.elim (hl b) (hr b))
  intro e he
  have hb := hEdge e.val (mem_diagramBonds.mp he)
  obtain ⟨x, y, hxy⟩ := Sym2.ind (f := fun b => ∃ x y, b = s(x, y))
    (fun x y => ⟨x, y, rfl⟩) e.val
  have hxyEdge : s(x, y) ∈ (criticalOpenGraph ω).edgeSet := hxy ▸ hb
  have hOpen : spreadOpened ω pc x y := hxyEdge
  have hlabel : e = ⟨s(x, y), hOpen.1⟩ := Subtype.ext hxy
  rw [hlabel, ← spreadWeight_eq_label ω hOpen.1]
  exact hOpen.2

end WalkDiagram

/-- [PROVED] An ordered nonempty tuple in a critical cluster is covered by a binary
tree of disjoint open witnesses. The leaf list has the same multiplicities as the tuple. -/
theorem invasion_labelled_tree_cover {ω : SpreadWgt dd 1} {o : Site dd} {n : ℕ}
    (u : Fin (n + 1) → Site dd)
    (hu : ∀ i, u i ∈ spreadCluster ω pc o) :
    ∃ T ∈ BinaryTree.treesOfNumNodesEq n, ∃ z : InvasionTreeSites T,
      (List.ofFn u).Perm (treeTerminals T z) ∧
      ω ∈ sourceWitness (fun _ => pc) (treeWitness o T z) := by
  let s := (List.ofFn u).drop 1
  have hReach (x : Site dd) (hx : x ∈ List.ofFn u) : (criticalOpenGraph ω).Reachable o x := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (reachable_iff_reflTransGen _ _).mpr (hu i)
  obtain ⟨D, ht, he⟩ := WalkDiagram.of_terminals o (u 0) s
    (hReach _ (List.mem_ofFn.mpr ⟨0, rfl⟩))
    (fun x hx => hReach x (List.mem_of_mem_drop hx))
  have hList : (List.ofFn u).Perm (treeTerminals D.shape D.sites) := by
    have hCons : List.ofFn u = u 0 :: s := by simp [s]
    rw [D.shape_terminals, hCons]
    exact (List.perm_append_comm (l₁ := [u 0]) (l₂ := s)).trans ht.symm
  have hnum := hList.length_eq
  rw [List.length_ofFn, treeTerminals_length, Nat.add_right_cancel_iff] at hnum
  exact ⟨D.shape, BinaryTree.mem_treesOfNumNodesEq.mpr hnum.symm, D.sites, hList,
    diagramBonds D.edges, D.has_open_edges, D.witness he⟩

private theorem terminals_prod_eq (w : Site dd → ℝ) {j : ℕ} {u : Fin j → Site dd}
    {T : BinaryTree Unit} {z : InvasionTreeSites T} (h : (List.ofFn u).Perm (treeTerminals T z)) :
    (∏ i, ENNReal.ofReal (w (u i))) = treeLeafWeight w T z := by
  rw [← treeTerminals_weight, ← List.prod_ofFn]
  change (List.ofFn ((fun x => ENNReal.ofReal (w x)) ∘ u)).prod = _
  rw [← List.map_ofFn]
  exact (h.map _).prod_eq

private theorem tsum_terminal_assignments {n : ℕ} (T : BinaryTree Unit) (hT : T.numNodes = n)
    (z : InvasionTreeSites T) (a : ℝ≥0∞) :
    (∑' u : Fin (n + 1) → Site dd, if (List.ofFn u).Perm (treeTerminals T z) then a else 0) ≤
      ((n + 1).factorial : ℝ≥0∞) * a := by
  let P := (treeTerminals T z).permutations
  let A := P.toFinset.preimage (List.ofFn : (Fin (n + 1) → Site dd) → List (Site dd))
    List.ofFn_injective.injOn
  have hA (u : Fin (n + 1) → Site dd) : u ∈ A ↔ (List.ofFn u).Perm (treeTerminals T z) := by
    simp [A, P, List.mem_permutations]
  have hcard : A.card ≤ (n + 1).factorial := calc
    _ ≤ P.toFinset.card := Finset.card_le_card_of_injOn List.ofFn
      (fun _ hu => Finset.mem_preimage.mp hu) List.ofFn_injective.injOn
    _ ≤ P.length := List.toFinset_card_le _
    _ = _ := by dsimp only [P]; rw [List.length_permutations, treeTerminals_length, hT]
  calc
    _ = ∑' u, (A : Set (Fin (n + 1) → Site dd)).indicator (fun _ => a) u := by
      apply tsum_congr
      intro u
      simp [Set.indicator, hA u]
    _ = ∑ _u ∈ A, a := (sum_eq_tsum_indicator (fun _ => a) A).symm
    _ = (A.card : ℝ≥0∞) * a := by simp
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hcard) le_rfl

private theorem critical_tuple_sum_le (o : Site dd) (w : Site dd → ℝ) (n : ℕ) :
    (∑' u : Fin (n + 1) → Site dd, (∏ i, ENNReal.ofReal (w (u i))) * spreadLaw dd 1
      {ω | ∀ i, u i ∈ spreadCluster ω pc o}) ≤
      ∑ T ∈ BinaryTree.treesOfNumNodesEq n, ((n + 1).factorial : ℝ≥0∞) *
        ∑' z : InvasionTreeSites T, spreadLaw dd 1 (sourceWitness (fun _ => pc) (treeWitness o T z)) *
          treeLeafWeight w T z := by
  let S := BinaryTree.treesOfNumNodesEq n
  let D := Σ T : (S : Set (BinaryTree Unit)), InvasionTreeSites T.val
  let B (d : D) := sourceWitness (fun _ => pc) (treeWitness o d.1.val d.2)
  let M (d : D) := spreadLaw dd 1 (B d) * treeLeafWeight w d.1.val d.2
  let F (u : Fin (n + 1) → Site dd) (d : D) :=
    if (List.ofFn u).Perm (treeTerminals d.1.val d.2) then B d else ∅
  let I (u : Fin (n + 1) → Site dd) (d : D) :=
    if (List.ofFn u).Perm (treeTerminals d.1.val d.2) then M d else 0
  have hCover (u : Fin (n + 1) → Site dd) : {ω | ∀ i, u i ∈ spreadCluster ω pc o} ⊆ ⋃ d, F u d := by
    intro ω hω
    obtain ⟨T, hT, z, hLabel, hω⟩ := invasion_labelled_tree_cover u hω
    refine mem_iUnion.mpr ⟨⟨⟨T, hT⟩, z⟩, ?_⟩
    simpa only [F, B, ite_eq_left hLabel] using hω
  calc
    _ ≤ ∑' u, ∑' d, I u d := by
      apply ENNReal.tsum_le_tsum
      intro u
      calc
        _ ≤ (∏ i, ENNReal.ofReal (w (u i))) * ∑' d, spreadLaw dd 1 (F u d) :=
          mul_le_mul' le_rfl ((measure_mono (hCover u)).trans (measure_iUnion_le _))
        _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro d
          by_cases h : (List.ofFn u).Perm (treeTerminals d.1.val d.2)
          · simp only [F, I, M, ite_eq_left h, terminals_prod_eq w h, mul_comm]
          · simp only [F, I, ite_eq_right h, measure_empty, mul_zero]
    _ = ∑' d, ∑' u, I u d := ENNReal.tsum_comm
    _ ≤ ∑' d, ((n + 1).factorial : ℝ≥0∞) * M d := by
      exact ENNReal.tsum_le_tsum fun d => tsum_terminal_assignments _
        (BinaryTree.mem_treesOfNumNodesEq.mp d.1.property) d.2 (M d)
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      simp only [M, B]
      rw [← Finset.tsum_subtype S]
      exact tsum_congr fun _ => ENNReal.tsum_mul_left

/-- [PROVED] Critical summability gives the weighted occupation moments required
for the intrinsic thinning argument. -/
theorem invasion_critical_occupation {q : ℝ} (hq : CriticalSummability q) :
    InvasionCriticalOccupation := by
  obtain ⟨C, hC, hSum⟩ := invasion_bk_labelled_tree_sum hq
  refine ⟨C, hC, fun o y w j hw => ?_⟩
  cases j with
  | zero =>
    let : IsProbabilityMeasure (WP2.law dd) := by unfold WP2.law; infer_instance
    simp
  | succ n =>
    rw [occupation_moment_eq _ w (measurable_invasion_cluster pc o)]
    have hLaw (u : Fin (n + 1) → Site dd) :
        WP2.law dd {ω | ∀ i, u i ∈ WP2.cluster ω pc univ o} =
          spreadLaw dd 1 {ω | ∀ i, u i ∈ spreadCluster ω pc o} := by
      rw [← nearestLabels_preserving.map_eq, MeasurableEquiv.map_apply]
      congr 1
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, nearestCluster_eq]
    simp_rw [hLaw]
    exact (critical_tuple_sum_le o w n).trans (hSum o y w n hw)

end MSF10
