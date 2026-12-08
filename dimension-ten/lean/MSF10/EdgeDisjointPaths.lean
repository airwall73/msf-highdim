import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic

/-! The two-path case of edge Menger for a simple graph. -/

noncomputable section

namespace MSF10

open SimpleGraph
open scoped BigOperators Classical

variable {V : Type*} {G : SimpleGraph V} {a b : V}

private abbrev arcs (p : G.Walk a b) : Finset G.Dart := p.darts.toFinset

private def flux (F : Finset G.Dart) (f : V → ℤ) : ℤ :=
  ∑ d ∈ F, (f d.fst - f d.snd)

private theorem flux_path (p : G.Walk a b) (hp : p.IsPath) (f : V → ℤ) :
    flux (arcs p) f = f a - f b := by
  induction p with
  | nil => simp [flux, arcs]
  | @cons x y z h q ih =>
    have hn : (⟨(x, y), h⟩ : G.Dart) ∉ arcs q := by
      intro hd
      exact (Walk.cons_isPath_iff _ _).mp hp |>.2
        (q.dart_fst_mem_support_of_mem_darts (List.mem_toFinset.mp hd))
    rw [show arcs (.cons h q) = insert ⟨(x, y), h⟩ (arcs q) by simp [arcs],
      flux, Finset.sum_insert hn, ← flux, ih hp.of_cons]
    change (f x - f y) + (f y - f z) = f x - f z
    omega

private theorem arcs_asymm (p : G.Walk a b) (hp : p.IsPath) {d : G.Dart}
    (hd : d ∈ arcs p) : d.symm ∉ arcs p := by
  intro hs
  have hn := hp.isTrail.edges_nodup
  rw [p.edges_eq_map_darts] at hn
  exact d.symm_ne (List.inj_on_of_nodup_map hn
    (List.mem_toFinset.mp hs) (List.mem_toFinset.mp hd) d.edge_symm)

private theorem walk_of_directed_reach (ok : G.Dart → Prop)
    (h : Relation.ReflTransGen (fun x y => ∃ d : G.Dart, d.fst = x ∧ d.snd = y ∧ ok d) a b) :
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ d ∈ arcs p, ok d := by
  have hw : ∃ p : G.Walk a b, ∀ d ∈ p.darts, ok d := by
    induction h with
    | refl => exact ⟨.nil, by simp⟩
    | tail _ he ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨⟨⟨x, y⟩, hxy⟩, rfl, rfl, he⟩ := he
      refine ⟨p.concat hxy, ?_⟩
      simpa [Walk.darts_concat, List.mem_append, or_imp, forall_and] using And.intro hp he
  obtain ⟨p, hp⟩ := hw
  exact ⟨p.bypass, p.bypass_isPath, fun _ hd => hp _ (p.darts_bypass_subset_darts
    (List.mem_toFinset.mp hd))⟩

private def reverseArcs (F : Finset G.Dart) : Finset G.Dart :=
  F.map ⟨Dart.symm, Dart.symm_involutive.injective⟩

private theorem mem_reverseArcs {F : Finset G.Dart} {d : G.Dart} :
    d ∈ reverseArcs F ↔ d.symm ∈ F := by
  simp only [reverseArcs, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨e, he, hed⟩ => by simpa [← hed] using he,
    fun h => ⟨d.symm, h, d.symm_symm⟩⟩

private theorem flux_reverse (F : Finset G.Dart) (f : V → ℤ) :
    flux (reverseArcs F) f = -flux F f := by
  simp only [flux, reverseArcs, Finset.sum_map, Function.Embedding.coeFn_mk,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ => by
    change f d.snd - f d.fst = -(f d.fst - f d.snd)
    omega

private theorem flux_sdiff {F H : Finset G.Dart} (h : H ⊆ F) (f : V → ℤ) :
    flux (F \ H) f + flux H f = flux F f :=
  Finset.sum_sdiff h

private theorem flux_cancel (F H : Finset G.Dart) (hd : Disjoint F H) (f : V → ℤ) :
    flux ((F \ reverseArcs H) ∪ (H \ reverseArcs F)) f = flux F f + flux H f := by
  have hrev : reverseArcs (F ∩ reverseArcs H) = H ∩ reverseArcs F := by
    ext d
    simp [mem_reverseArcs, and_comm]
  have hf := flux_sdiff (F := F) (H := F ∩ reverseArcs H) Finset.inter_subset_left f
  have hh := flux_sdiff (F := H) (H := H ∩ reverseArcs F) Finset.inter_subset_left f
  rw [Finset.sdiff_inter_self_left] at hf hh
  have hone := flux_reverse (F ∩ reverseArcs H) f
  rw [hrev] at hone
  have hdis : Disjoint (F \ reverseArcs H) (H \ reverseArcs F) := by
    exact hd.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [flux, Finset.sum_union hdis, ← flux, ← flux]
  omega

private def cutIndicator (S : Set V) (x : V) : ℤ := if x ∈ S then 1 else 0

private theorem path_of_positive_flux (F : Finset G.Dart) (k : ℤ) (hk : 0 < k)
    (hF : ∀ f, flux F f = k * (f a - f b)) :
    ∃ p : G.Walk a b, p.IsPath ∧ arcs p ⊆ F := by
  let R (x y : V) := ∃ d : G.Dart, d.fst = x ∧ d.snd = y ∧ d ∈ F
  suffices h : Relation.ReflTransGen R a b from walk_of_directed_reach (· ∈ F) h
  by_contra hb
  let S : Set V := {x | Relation.ReflTransGen R a x}
  have ha : a ∈ S := .refl
  have hstep (d : G.Dart) (hd : d ∈ F) (hx : d.fst ∈ S) : d.snd ∈ S :=
    hx.tail ⟨d, rfl, rfl, hd⟩
  have hnonpos : flux F (cutIndicator S) ≤ 0 := by
    apply Finset.sum_nonpos
    intro d hd
    by_cases hx : d.fst ∈ S
    · simp [cutIndicator, hx, hstep d hd hx]
    · by_cases hy : d.snd ∈ S <;> simp [cutIndicator, hx, hy]
  rw [hF] at hnonpos
  have hb' : b ∉ S := hb
  simp [cutIndicator, ha, hb', hk.not_ge] at hnonpos

private theorem residual_reachable (p : G.Walk a b) (hp : p.IsPath)
    (h : G.IsEdgeReachable 2 a b) :
    Relation.ReflTransGen
      (fun x y => ∃ d : G.Dart, d.fst = x ∧ d.snd = y ∧ d ∉ arcs p) a b := by
  let R (x y : V) := ∃ d : G.Dart, d.fst = x ∧ d.snd = y ∧ d ∉ arcs p
  by_contra hb
  let S : Set V := {x | Relation.ReflTransGen R a x}
  have ha : a ∈ S := .refl
  have hb' : b ∉ S := hb
  have hcross (d : G.Dart) (hx : d.fst ∈ S) (hy : d.snd ∉ S) : d ∈ arcs p := by
    by_contra hd
    exact hy (hx.tail ⟨d, rfl, rfl, hd⟩)
  have hnoback (d : G.Dart) (hd : d ∈ arcs p) (hy : d.snd ∈ S) : d.fst ∈ S := by
    by_contra hx
    exact arcs_asymm p hp hd (hcross d.symm hy hx)
  let C := (arcs p).filter (fun d => d.fst ∈ S ∧ d.snd ∉ S)
  have hcard : (C.card : ℤ) = 1 := by
    calc
      (C.card : ℤ) = ∑ _ ∈ C, (1 : ℤ) := by simp
      _ = flux (arcs p) (cutIndicator S) := by
        rw [Finset.sum_filter, flux]
        refine Finset.sum_congr rfl fun d hd => ?_
        by_cases hy : d.snd ∈ S
        · simp [cutIndicator, hy, hnoback d hd hy]
        · by_cases hx : d.fst ∈ S <;> simp [cutIndicator, hx, hy]
      _ = 1 := by simp [flux_path p hp, cutIndicator, ha, hb']
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (by exact_mod_cast hcard : C.card = 1)
  have hstay {x y : V} (hxy : (G.deleteEdges {d.edge}).Adj x y) (hx : x ∈ S) : y ∈ S := by
    by_contra hy
    let e : G.Dart := ⟨(x, y), (deleteEdges_adj.mp hxy).1⟩
    have he : e ∈ C := Finset.mem_filter.mpr ⟨hcross e hx hy, hx, hy⟩
    have hed : e = d := Finset.mem_singleton.mp (hd ▸ he)
    exact (deleteEdges_adj.mp hxy).2 (hed ▸ Set.mem_singleton d.edge)
  have hReach := (reachable_iff_reflTransGen _ _).mp (isEdgeReachable_two.mp h d.edge)
  have hpreserve {x y : V} (hr : Relation.ReflTransGen (G.deleteEdges {d.edge}).Adj x y)
      (hx : x ∈ S) : y ∈ S := by
    induction hr with
    | refl => exact hx
    | tail _ he ih => exact hstay he ih
  exact hb' (hpreserve hReach ha)

/-- [PROVED] If deletion of each single edge preserves the connection, the two vertices
admit two finite paths with disjoint edge sets. Reverse the used directions of one path
to obtain an augmenting path and cancel traversals of an edge in opposite directions.
The resulting finite set of directed edges decomposes into two paths and unused edges. -/
theorem edgeDisjointPaths_of_twoReachable (h : G.IsEdgeReachable 2 a b) :
    ∃ p q : G.Walk a b, p.IsPath ∧ q.IsPath ∧ p.edges.Disjoint q.edges := by
  obtain ⟨r, hr⟩ := (h.reachable (by decide)).exists_isPath
  obtain ⟨s, hs, havoid⟩ := walk_of_directed_reach (· ∉ arcs r) (residual_reachable r hr h)
  let F := (arcs r \ reverseArcs (arcs s)) ∪ (arcs s \ reverseArcs (arcs r))
  have hd : Disjoint (arcs r) (arcs s) := Finset.disjoint_left.mpr fun _ h₁ h₂ => havoid _ h₂ h₁
  have hF (f : V → ℤ) : flux F f = 2 * (f a - f b) := by
    dsimp [F]
    rw [flux_cancel _ _ hd, flux_path r hr, flux_path s hs]
    omega
  have hanti (d : G.Dart) (hd : d ∈ F) : d.symm ∉ F := by
    intro he
    simp only [F, Finset.mem_union, Finset.mem_sdiff, mem_reverseArcs, Dart.symm_symm] at hd he
    rcases hd with hd | hd <;> rcases he with he | he
    · exact arcs_asymm r hr hd.1 he.1
    · exact hd.2 he.1
    · exact hd.2 he.1
    · exact arcs_asymm s hs hd.1 he.1
  obtain ⟨p, hp, hP⟩ := path_of_positive_flux F 2 (by decide) hF
  have hRest (f : V → ℤ) : flux (F \ arcs p) f = 1 * (f a - f b) := by
    have hsplit := flux_sdiff hP f
    rw [flux_path p hp, hF] at hsplit
    omega
  obtain ⟨q, hq, hQ⟩ := path_of_positive_flux (F \ arcs p) 1 (by decide) hRest
  refine ⟨p, q, hp, hq, List.disjoint_left.mpr ?_⟩
  simp only [Walk.edges_eq_map_darts, List.mem_map]
  rintro _ ⟨e, he, rfl⟩ ⟨d, hd, heq⟩
  have hd' := Finset.mem_sdiff.mp (hQ (List.mem_toFinset.mpr hd))
  rcases (dart_edge_eq_iff d e).mp heq with rfl | rfl
  · exact hd'.2 (List.mem_toFinset.mpr he)
  · exact hanti e (hP (List.mem_toFinset.mpr he)) hd'.1

end MSF10
