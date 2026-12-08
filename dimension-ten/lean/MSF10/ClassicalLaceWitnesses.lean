import MSF10.ClassicalLaceIdentity
import MSF10.EdgeDisjointPaths

/-! Finite edge-disjoint witnesses for the classical pivotal recursion. -/

noncomputable section

namespace MSF10.ClassicalLace

open SimpleGraph Set
open MSF.Highdim (spreadGraph SpreadBond SpreadWgt)
open WP2 (Site)
open scoped Classical

open private BlancRenaudieHutchcroft.bond BlancRenaudieHutchcroft.clusterOff
  BlancRenaudieHutchcroft.noCuttingBond BlancRenaudieHutchcroft.opened from MSF10.InputDefinitions
open private viaVertices opened_eq from MSF10.ClassicalLacePivotal
open private avoids cluster_crosses cluster_subset noCut_iff open_symm reach_within
  via_iff within Pivot Pivot.head_outside from MSF10.ClassicalLaceIdentity
open private armsOn volumeGraph volumeOpen_univ walk_connectionWitness walk_first_hit
  from MSF10.PivotalIdentity

private abbrev Sites := Site dd
private abbrev Bonds := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)
private abbrev Labels := SpreadWgt dd 1
private abbrev Open (p : unitInterval) (ω : Labels) :=
  BlancRenaudieHutchcroft.opened (fun _ => p) ω
private abbrev NoCut (p : unitInterval) (ω : Labels) (A : Set Sites) :=
  BlancRenaudieHutchcroft.noCuttingBond (fun _ => p) ω (viaVertices A)
private abbrev Cluster (p : unitInterval) (ω : Labels) :=
  BlancRenaudieHutchcroft.clusterOff (fun _ => p) ω

private def openGraph (p : unitInterval) (ω : Labels) : SimpleGraph Sites where
  Adj := Open p ω
  symm := ⟨fun _ _ h => open_symm p ω h⟩
  loopless := ⟨fun _ h => (spreadGraph dd 1).irrefl h.1⟩

private theorem mem_cluster_iff_reachable (p : unitInterval) (ω : Labels) (e : Bonds) (a b : Sites) :
    b ∈ Cluster p ω e a ↔
      ((openGraph p ω).deleteEdges {(BlancRenaudieHutchcroft.bond e).val}).Reachable a b := by
  rw [reachable_iff_reflTransGen]
  change Relation.ReflTransGen _ a b ↔ Relation.ReflTransGen _ a b
  refine ⟨fun h => h.mono (fun _ _ h' => ?_) a b, fun h => h.mono (fun _ _ h' => ?_) a b⟩
  · exact deleteEdges_adj.mpr h'
  · exact deleteEdges_adj.mp h'

private theorem splitAtTwoReachable {V : Type*} {G : SimpleGraph V} {a u : V}
    (w : G.Walk a u) :
    G.IsEdgeReachable 2 a u ∨
      ∃ (b t : V) (r : G.Walk a b) (h : G.Adj b t) (q : G.Walk t u),
        w = r.append (.cons h q) ∧ G.IsEdgeReachable 2 t u ∧ ¬ G.IsEdgeReachable 2 b u := by
  induction w with
  | nil => exact Or.inl .rfl
  | @cons a v u ha q ih =>
    by_cases hTwo : G.IsEdgeReachable 2 a u
    · exact Or.inl hTwo
    · right
      rcases ih with hv | ⟨b, t, r, h, q', hq, ht, hb⟩
      · exact ⟨a, v, .nil, ha, q, rfl, hv, hTwo⟩
      · exact ⟨b, t, .cons ha r, h, q', congrArg (Walk.cons ha) hq, ht, hb⟩

private theorem reach_to_supported_path {p : unitInterval} {ω : Labels} {S : Set Sites} {a b : Sites}
    (h : Relation.ReflTransGen (within (Open p ω) S) a b) (ha : a ∈ S) :
    ∃ r : (openGraph p ω).Walk a b, r.IsPath ∧ ∀ z ∈ r.support, z ∈ S := by
  have hr : ∃ w : (openGraph p ω).Walk a b, ∀ z ∈ w.support, z ∈ S := by
    induction h with
    | refl => exact ⟨.nil, by simpa⟩
    | @tail x y _ he ih =>
      obtain ⟨w, hw⟩ := ih
      change Open p ω x y ∧ x ∈ S ∧ y ∈ S at he
      let hxy : (openGraph p ω).Adj x y := he.1
      refine ⟨w.concat hxy, ?_⟩
      intro z hz
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hw _ hz
      · exact he.2.2
  obtain ⟨w, hw⟩ := hr
  exact ⟨w.bypass, w.bypass_isPath, fun _ hz => hw _ (w.support_bypass_subset_support hz)⟩

private theorem avoids_of_walk {p : unitInterval} {ω : Labels} {A : Set Sites} {a b : Sites}
    (w : (openGraph p ω).Walk a b) (h : ∀ z ∈ w.support, z ∉ A) :
    avoids (Open p ω) A a b := by
  refine ⟨h a w.start_mem_support, h b w.end_mem_support, ?_⟩
  induction w with
  | nil => exact .refl
  | @cons x y _ he q ih =>
    have hq : ∀ z ∈ q.support, z ∉ A := fun _ hz => h _ (List.mem_cons_of_mem _ hz)
    exact (ih hq).head ⟨he, h x (List.mem_cons_self), hq y q.start_mem_support⟩

private theorem hit_after_prefix {p : unitInterval} {ω : Labels} {A : Set Sites} {a t u : Sites}
    (h : NoCut p ω A a u) (r : (openGraph p ω).Walk a t)
    (hr : ∀ z ∈ r.support, z ≠ t → z ∉ A) (q : (openGraph p ω).Walk t u) :
    ∃ z ∈ q.support, z ∈ A := by
  by_contra! hq
  apply ((via_iff p ω A a u).mp h.1).2
  apply avoids_of_walk (r.append q)
  intro z hz
  rcases (r.mem_support_append_iff q).mp hz with hz | hz
  · by_cases hzt : z = t
    · exact hq z (hzt ▸ q.start_mem_support)
    · exact hr z hz hzt
  · exact hq z hz

private structure LastBlock (p : unitInterval) (ω : Labels) (A : Set Sites) (a u : Sites) where
  t : Sites
  stem : (openGraph p ω).Walk a t
  left : (openGraph p ω).Walk t u
  right : (openGraph p ω).Walk t u
  stemPath : stem.IsPath
  leftPath : left.IsPath
  rightPath : right.IsPath
  stemLeft : stem.edges.Disjoint left.edges
  stemRight : stem.edges.Disjoint right.edges
  leftRight : left.edges.Disjoint right.edges
  hits : ∀ q : (openGraph p ω).Walk t u, ∃ z ∈ q.support, z ∈ A
  startInSet : a ∈ A → t = a

private theorem lastBlock {p : unitInterval} {ω : Labels} {A : Set Sites} {a u : Sites}
    (h : NoCut p ω A a u) : Nonempty (LastBlock p ω A a u) := by
  have hconn := ((via_iff p ω A a u).mp h.1).1
  obtain ⟨path, hpath⟩ := ((reachable_iff_reflTransGen (G := openGraph p ω) a u).mpr hconn).exists_isPath
  rcases splitAtTwoReachable path with htwo | ⟨b, t, pre, hbt, post, hsplit, ht, hb⟩
  · obtain ⟨q, r, hq, hr, hqr⟩ := edgeDisjointPaths_of_twoReachable htwo
    refine ⟨⟨a, .nil, q, r, Walk.IsPath.nil, hq, hr, by simp, by simp, hqr,
      hit_after_prefix h .nil ?_, fun _ => rfl⟩⟩
    simp
  have hdel : ¬ ((openGraph p ω).deleteEdges {s(b, t)}).Reachable b u := by
    rw [isEdgeReachable_two] at hb
    obtain ⟨f, hf⟩ := not_forall.mp hb
    by_cases he : s(b, t) = f
    · exact he ▸ hf
    · exact False.elim (hf ((deleteEdges_adj.mpr ⟨hbt, he⟩).reachable.trans
        (isEdgeReachable_two.mp ht f)))
  let e : Bonds := ⟨(b, t), hbt.1⟩
  let S := Cluster p ω e a
  have hprefix : s(b, t) ∉ pre.edges := by
    have hn := hpath.isTrail.edges_nodup
    rw [hsplit, Walk.edges_append, Walk.edges_cons] at hn
    exact fun he => List.disjoint_of_nodup_append hn he (List.mem_cons_self)
  have hbc : b ∈ S := (mem_cluster_iff_reachable p ω e a b).mpr
    (pre.toDeleteEdge _ hprefix).reachable
  have huc : u ∉ S := fun hu => hdel (((mem_cluster_iff_reachable p ω e a b).mp hbc).symm.trans
    ((mem_cluster_iff_reachable p ω e a u).mp hu))
  have hpivot : Pivot p ω a u e := ⟨hbt, hbc,
    (mem_cluster_iff_reachable p ω e t u).mpr (isEdgeReachable_two.mp ht _), huc⟩
  have htc : t ∉ S := Pivot.head_outside hpivot
  have hab : avoids (Open p ω) A a b := by
    by_contra havoid
    exact ((noCut_iff p ω A a u).mp h).2 ⟨e, hpivot, (via_iff p ω A a b).mpr
      ⟨cluster_subset p ω e a hbc, havoid⟩⟩
  have hin := reach_within (open_symm p ω) (cluster_crosses p ω e a htc)
    (fun _ _ he => he.1) Relation.ReflTransGen.refl hbc hab.2.2
  have hin' : Relation.ReflTransGen (within (Open p ω) (S ∩ Aᶜ)) a b :=
    hin.mono (fun _ _ he => ⟨he.1.1, ⟨he.2.1, he.1.2.1⟩, ⟨he.2.2, he.1.2.2⟩⟩) a b
  obtain ⟨r, hr, hrIn⟩ := reach_to_supported_path hin' ⟨Relation.ReflTransGen.refl, hab.1⟩
  let stem := r.concat hbt
  have hstem : stem.IsPath := hr.concat (fun hz => htc (hrIn t hz).1) hbt
  have hstemEdge (f : Sym2 Sites) (hf : f ∈ stem.edges) : ∃ z ∈ f, z ∈ S := by
    rw [show stem.edges = r.edges ++ [s(b, t)] by simp [stem, Walk.edges_concat, List.concat_eq_append],
      List.mem_append, List.mem_singleton] at hf
    rcases hf with he | rfl
    · induction f using Sym2.inductionOn with
      | _ x y =>
        have hx : x ∈ s(x, y) := by simp
        exact ⟨x, hx, (hrIn x (Walk.mem_support_of_mem_edges he hx)).1⟩
    · exact ⟨b, by simp, hbc⟩
  have hstemDisjoint (q : (openGraph p ω).Walk t u) (hq : q.IsPath) :
      stem.edges.Disjoint q.edges := by
    refine List.disjoint_left.mpr fun f hf hqf => ?_
    obtain ⟨z, hzf, hzS⟩ := hstemEdge f hf
    have htz := hq.isTrail.isEdgeReachable_two_of_isEdgeReachable_two ht q.start_mem_support
      (Walk.mem_support_of_mem_edges hqf hzf)
    exact htc ((mem_cluster_iff_reachable p ω e a t).mpr
      (((mem_cluster_iff_reachable p ω e a z).mp hzS).trans (isEdgeReachable_two.mp htz _).symm))
  obtain ⟨q, q', hq, hq', hd⟩ := edgeDisjointPaths_of_twoReachable ht
  refine ⟨⟨t, stem, q, q', hstem, hq, hq', hstemDisjoint q hq, hstemDisjoint q' hq', hd,
    hit_after_prefix h stem ?_, fun ha => (hab.1 ha).elim⟩⟩
  intro z hz hne
  rw [show stem.support = r.support ++ [t] by simp [stem],
    List.mem_append, List.mem_singleton] at hz
  exact (hrIn z (hz.resolve_right hne)).2

private abbrev OpenWalk (p : unitInterval) (ω : Labels) := (openGraph p ω).Walk

private abbrev Segment (p : unitInterval) (ω : Labels) :=
  Σ ab : Sites × Sites, OpenWalk p ω ab.1 ab.2

private def pack {p : unitInterval} {ω : Labels} {a b : Sites}
    (w : OpenWalk p ω a b) : Segment p ω := ⟨(a, b), w⟩

private abbrev witness (p : unitInterval) (ω : Labels) :=
  armsOn (univ : Set (SpreadBond dd 1)) (p : ℝ) ω

private theorem arms_of_pairwise {p : unitInterval} {ω : Labels} (L : List (Segment p ω))
    (hd : L.Pairwise (fun r q => r.2.edges.Disjoint q.2.edges)) :
    witness p ω (L.map Sigma.fst) := by
  suffices ∀ S : Set (SpreadBond dd 1),
      (∀ r ∈ L, ∀ i : SpreadBond dd 1, i.val ∈ r.2.edges → i ∈ S) →
      armsOn S (p : ℝ) ω (L.map Sigma.fst) from this univ (by simp)
  induction L with
  | nil => exact fun _ _ => trivial
  | cons q L ih =>
    intro S hS
    have hle : openGraph p ω ≤ volumeGraph univ (p : ℝ) ω :=
      fun a b h => volumeOpen_univ.mpr ((opened_eq p ω a b).mp h)
    obtain ⟨K, _, hconn, hKw⟩ := walk_connectionWitness (q.2.mapLe hle)
    have hK (i : SpreadBond dd 1) (hi : i ∈ K) : i.val ∈ q.2.edges := by simpa using hKw i hi
    rw [List.pairwise_cons] at hd
    refine ⟨K, fun i hi => hS q (List.mem_cons_self) i (hK i hi), hconn, ih hd.2 _ ?_⟩
    intro r hr i hi
    exact ⟨hS r (List.mem_cons_of_mem _ hr) i hi, fun hik => hd.1 r hr (hK i hik) hi⟩

private theorem disjoint_subsets {α : Type*} {L L' M M' : List α}
    (h : L.Disjoint M) (hL : L' ⊆ L) (hM : M' ⊆ M) : L'.Disjoint M' :=
  fun _ hl hm => h (hL hl) (hM hm)

private theorem pairwise_empty {α : Type*} {R : α → α → Prop} : ([] : List α).Pairwise R := .nil

private theorem attachTo {V : Type*} {G : SimpleGraph V} {x a : V} (S : Set V)
    (v : G.Walk x a) (ha : a ∈ S) :
    ∃ w ∈ S, ∃ r : G.Walk w x, ∀ {b c : V} (q : G.Walk b c),
      (∀ z ∈ q.support, z ∈ S) → q.edges.Disjoint r.edges := by
  obtain ⟨w, hw, r, hr⟩ := walk_first_hit S v ha
  refine ⟨w, hw, r.reverse, fun q hq => List.disjoint_left.mpr ?_⟩
  intro e he hf
  obtain ⟨y, hy, hn⟩ := hr e (by simpa using hf)
  exact hn (hq y (Walk.mem_support_of_mem_edges he hy))

private theorem walk_to_cluster {p : unitInterval} {ω : Labels} {e : Bonds} {a x : Sites}
    (hx : x ∈ Cluster p ω e a) : Nonempty (OpenWalk p ω x a) :=
  ((reachable_iff_reflTransGen (G := openGraph p ω) a x).mpr (cluster_subset p ω e a hx)).symm

private theorem middleFirst {p : unitInterval} {ω : Labels} {a t u z w x : Sites}
    (r : OpenWalk p ω a t) (q v : OpenWalk p ω t u) (b : OpenWalk p ω w x)
    (hq : q.IsPath) (hv : v.IsPath) (hz : z ∈ q.support) (hw : w ∈ v.support)
    (hrq : r.edges.Disjoint q.edges) (hrv : r.edges.Disjoint v.edges)
    (hqv : q.edges.Disjoint v.edges) (hrb : r.edges.Disjoint b.edges)
    (hqb : q.edges.Disjoint b.edges) (hvb : v.edges.Disjoint b.edges) :
    witness p ω [(a,t), (t,z), (t,w), (z,u), (w,u), (w,x)] := by
  let q₁ := q.takeUntil z hz
  let q₂ := q.dropUntil z hz
  let v₁ := v.takeUntil w hw
  let v₂ := v.dropUntil w hw
  have hq₁ : q₁.edges ⊆ q.edges := q.edges_takeUntil_subset_edges hz
  have hq₂ : q₂.edges ⊆ q.edges := q.edges_dropUntil_subset_edges hz
  have hv₁ : v₁.edges ⊆ v.edges := v.edges_takeUntil_subset_edges hw
  have hv₂ : v₂.edges ⊆ v.edges := v.edges_dropUntil_subset_edges hw
  apply arms_of_pairwise [pack r, pack q₁, pack v₁, pack q₂, pack v₂, pack b]
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, pairwise_empty, pack]
  exact ⟨⟨disjoint_subsets hrq Subset.rfl hq₁, disjoint_subsets hrv Subset.rfl hv₁,
      disjoint_subsets hrq Subset.rfl hq₂, disjoint_subsets hrv Subset.rfl hv₂, hrb⟩,
    ⟨disjoint_subsets hqv hq₁ hv₁, hq.isTrail.disjoint_edges_takeUntil_dropUntil hz,
      disjoint_subsets hqv hq₁ hv₂, disjoint_subsets hqb hq₁ Subset.rfl⟩,
    ⟨disjoint_subsets hqv.symm hv₁ hq₂, hv.isTrail.disjoint_edges_takeUntil_dropUntil hw,
      disjoint_subsets hvb hv₁ Subset.rfl⟩,
    ⟨disjoint_subsets hqv hq₂ hv₂, disjoint_subsets hqb hq₂ Subset.rfl⟩,
    disjoint_subsets hvb hv₂ Subset.rfl⟩

private theorem middleSecond {p : unitInterval} {ω : Labels} {a t u z w x : Sites}
    (r : OpenWalk p ω a t) (q v : OpenWalk p ω t u) (b : OpenWalk p ω w x)
    (hr : r.IsPath) (hq : q.IsPath) (hz : z ∈ q.support) (hw : w ∈ r.support)
    (hrq : r.edges.Disjoint q.edges) (hrv : r.edges.Disjoint v.edges)
    (hqv : q.edges.Disjoint v.edges) (hrb : r.edges.Disjoint b.edges)
    (hqb : q.edges.Disjoint b.edges) (hvb : v.edges.Disjoint b.edges) :
    witness p ω [(a,w), (w,t), (t,z), (t,u), (z,u), (w,x)] := by
  let r₁ := r.takeUntil w hw
  let r₂ := r.dropUntil w hw
  let q₁ := q.takeUntil z hz
  let q₂ := q.dropUntil z hz
  have hr₁ : r₁.edges ⊆ r.edges := r.edges_takeUntil_subset_edges hw
  have hr₂ : r₂.edges ⊆ r.edges := r.edges_dropUntil_subset_edges hw
  have hq₁ : q₁.edges ⊆ q.edges := q.edges_takeUntil_subset_edges hz
  have hq₂ : q₂.edges ⊆ q.edges := q.edges_dropUntil_subset_edges hz
  apply arms_of_pairwise [pack r₁, pack r₂, pack q₁, pack v, pack q₂, pack b]
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, pairwise_empty, pack]
  exact ⟨⟨hr.isTrail.disjoint_edges_takeUntil_dropUntil hw, disjoint_subsets hrq hr₁ hq₁,
      disjoint_subsets hrv hr₁ Subset.rfl, disjoint_subsets hrq hr₁ hq₂,
      disjoint_subsets hrb hr₁ Subset.rfl⟩,
    ⟨disjoint_subsets hrq hr₂ hq₁, disjoint_subsets hrv hr₂ Subset.rfl,
      disjoint_subsets hrq hr₂ hq₂, disjoint_subsets hrb hr₂ Subset.rfl⟩,
    ⟨disjoint_subsets hqv hq₁ Subset.rfl, hq.isTrail.disjoint_edges_takeUntil_dropUntil hz,
      disjoint_subsets hqb hq₁ Subset.rfl⟩,
    ⟨disjoint_subsets hqv.symm Subset.rfl hq₂, hvb⟩,
    disjoint_subsets hqb hq₂ Subset.rfl⟩

/-- [PROVED] The middle no-cutting event gives one of the two six-connection witnesses
in BCHSS v1, (4.9). For an attachment to either of the two paths from the head of the
last pivotal, the other path supplies the visit to `A`. An attachment to the prefix
splits the prefix instead. -/
theorem middle_witness {p : unitInterval} {ω : Labels} {A : Set Sites} {a u x : Sites}
    {e : Bonds} (h : NoCut p ω A a u) (hx : x ∈ Cluster p ω e a) :
    ∃ z ∈ A, ∃ t w : Sites,
      witness p ω [(a,t), (t,z), (t,w), (z,u), (w,u), (w,x)] ∨
      witness p ω [(a,w), (w,t), (t,z), (t,u), (z,u), (w,x)] := by
  obtain ⟨L⟩ := lastBlock h
  obtain ⟨v⟩ := walk_to_cluster hx
  let S : Set Sites := {y | y ∈ L.stem.support ∨ y ∈ L.left.support ∨ y ∈ L.right.support}
  obtain ⟨w, hw, b, hb⟩ := attachTo S v (Or.inl L.stem.start_mem_support)
  have hrb := hb L.stem (fun _ hz => Or.inl hz)
  have hqb := hb L.left (fun _ hz => Or.inr (Or.inl hz))
  have hvb := hb L.right (fun _ hz => Or.inr (Or.inr hz))
  rcases hw with hw | hw | hw
  · obtain ⟨z, hz, hzA⟩ := L.hits L.left
    exact ⟨z, hzA, L.t, w, Or.inr (middleSecond L.stem L.left L.right b L.stemPath
      L.leftPath hz hw L.stemLeft L.stemRight L.leftRight hrb hqb hvb)⟩
  · obtain ⟨z, hz, hzA⟩ := L.hits L.right
    exact ⟨z, hzA, L.t, w, Or.inl (middleFirst L.stem L.right L.left b L.rightPath
      L.leftPath hz hw L.stemRight L.stemLeft L.leftRight.symm hrb hvb hqb)⟩
  · obtain ⟨z, hz, hzA⟩ := L.hits L.left
    exact ⟨z, hzA, L.t, w, Or.inl (middleFirst L.stem L.left L.right b L.leftPath
      L.rightPath hz hw L.stemLeft L.stemRight L.leftRight hrb hqb hvb)⟩

/-- [PROVED] The terminal no-cutting event supplies the four connections in BCHSS v1,
(4.8). Split the path that visits `A` at a vertex of that set. -/
theorem terminal_witness {p : unitInterval} {ω : Labels} {A : Set Sites} {a u : Sites}
    (h : NoCut p ω A a u) :
    ∃ z ∈ A, ∃ t : Sites, witness p ω [(a,t), (t,z), (t,u), (z,u)] := by
  obtain ⟨L⟩ := lastBlock h
  obtain ⟨z, hz, hzA⟩ := L.hits L.left
  refine ⟨z, hzA, L.t, ?_⟩
  let q₁ := L.left.takeUntil z hz
  let q₂ := L.left.dropUntil z hz
  have h₁ : q₁.edges ⊆ L.left.edges := L.left.edges_takeUntil_subset_edges hz
  have h₂ : q₂.edges ⊆ L.left.edges := L.left.edges_dropUntil_subset_edges hz
  apply arms_of_pairwise [pack L.stem, pack q₁, pack L.right, pack q₂]
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, pairwise_empty, pack]
  exact ⟨⟨disjoint_subsets L.stemLeft Subset.rfl h₁, L.stemRight,
      disjoint_subsets L.stemLeft Subset.rfl h₂⟩,
    ⟨disjoint_subsets L.leftRight h₁ Subset.rfl, L.leftPath.isTrail.disjoint_edges_takeUntil_dropUntil hz⟩,
    disjoint_subsets L.leftRight.symm Subset.rfl h₂⟩

private theorem initial_split {p : unitInterval} {ω : Labels} {a u w x : Sites}
    (q r : OpenWalk p ω a u) (b : OpenWalk p ω w x) (hr : r.IsPath) (hw : w ∈ r.support)
    (hqr : q.edges.Disjoint r.edges) (hqb : q.edges.Disjoint b.edges) (hrb : r.edges.Disjoint b.edges) :
    witness p ω [(a,u), (a,w), (w,u), (w,x)] := by
  let r₁ := r.takeUntil w hw
  let r₂ := r.dropUntil w hw
  have h₁ : r₁.edges ⊆ r.edges := r.edges_takeUntil_subset_edges hw
  have h₂ : r₂.edges ⊆ r.edges := r.edges_dropUntil_subset_edges hw
  apply arms_of_pairwise [pack q, pack r₁, pack r₂, pack b]
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, pairwise_empty, pack]
  exact ⟨⟨disjoint_subsets hqr Subset.rfl h₁, disjoint_subsets hqr Subset.rfl h₂, hqb⟩,
    ⟨hr.isTrail.disjoint_edges_takeUntil_dropUntil hw, disjoint_subsets hrb h₁ Subset.rfl⟩,
    disjoint_subsets hrb h₂ Subset.rfl⟩

/-- [PROVED] The initial no-cutting event and deleted-cluster membership give the
four connections of BCHSS v1, (4.2) and (4.10). -/
theorem initial_witness {p : unitInterval} {ω : Labels} {a u x : Sites} {e : Bonds}
    (h : NoCut p ω univ a u) (hx : x ∈ Cluster p ω e a) :
    ∃ w : Sites, witness p ω [(a,u), (a,w), (w,u), (w,x)] := by
  obtain ⟨L⟩ := lastBlock h
  have he := L.startInSet (mem_univ a)
  let q := L.left.copy he rfl
  let r := L.right.copy he rfl
  obtain ⟨v⟩ := walk_to_cluster hx
  let S : Set Sites := {y | y ∈ q.support ∨ y ∈ r.support}
  obtain ⟨w, hw, b, hb⟩ := attachTo S v (Or.inl q.start_mem_support)
  have hqb := hb q (fun _ hz => Or.inl hz)
  have hrb := hb r (fun _ hz => Or.inr hz)
  have hqr : q.edges.Disjoint r.edges := by simpa [q, r] using L.leftRight
  rcases hw with hw | hw
  · exact ⟨w, initial_split r q b ((Walk.isPath_copy _ he rfl).mpr L.leftPath) hw hqr.symm hrb hqb⟩
  · exact ⟨w, initial_split q r b ((Walk.isPath_copy _ he rfl).mpr L.rightPath) hw hqr hqb hrb⟩

/-- [PROVED] Two disjoint connections witness the unrestricted no-cutting event,
as used at order zero in BCHSS v1, (4.34). -/
theorem zeroth_witness {p : unitInterval} {ω : Labels} {a u : Sites}
    (h : NoCut p ω univ a u) : witness p ω [(a,u), (a,u)] := by
  obtain ⟨L⟩ := lastBlock h
  have he := L.startInSet (mem_univ a)
  apply arms_of_pairwise [pack (L.left.copy he rfl), pack (L.right.copy he rfl)]
  simpa [pack] using L.leftRight

end MSF10.ClassicalLace
