module

public import C710.Proofs.Orbit

@[expose] public section


/-! Short nearest-neighbour trails in §4.4 and Appendix C. -/

namespace C710.ShortPaths

open SimpleGraph Percolation Numeric

variable {u v : Site 10} {G : SimpleGraph (Site 10)}

theorem adjacent_length (ha : (graph nnSteps).Adj u v) : l1 (v - u) = 1 := by
  have h := Geometry.ball_admissible 10 1 (by decide)
  obtain ⟨h1, h2⟩ := (graph_adj h.nonzero h.symmetric u v).mp ha
  omega

/-- C03 and P06, lines 795–799 and 1068. A nearest-neighbour walk has
length congruent to its taxicab displacement modulo two. -/
theorem length_parity (hg : G ≤ graph nnSteps) (w : G.Walk u v) :
    w.length % 2 = l1 (v - u) % 2 := by
  induction w with
  | nil => simp [l1]
  | @cons x y z he w ih =>
    have h := Orbit.parity (z - y) (y - x)
    rw [sub_add_sub_cancel, adjacent_length (hg he)] at h
    rw [SimpleGraph.Walk.length_cons, h, Nat.add_mod, ih, ← Nat.add_mod]

/-- C03, line 1068. A connection to the opposite endpoint after deleting
the direct edge has a simple witness of length at least three. -/
theorem deleted_witness (ha : (graph nnSteps).Adj u v) {ω : Configuration 10}
    (hω : ω ⊆ (graph nnSteps).edgeSet) (hc : ω \ {s(u,v)} ∈ connection u v) :
    ∃ w : (openGraph ω).Walk u v, w.IsPath ∧ 3 ≤ w.length ∧ s(u,v) ∉ w.edges := by
  let F := ω \ {s(u,v)}
  obtain ⟨w, hw⟩ := (show (openGraph F).Reachable u v from hc).exists_isPath
  have hg : openGraph F ≤ graph nnSteps := by
    intro x y h
    exact (graph nnSteps).mem_edgeSet.mp (hω ((openGraph_adj _ _ _).mp h).1.1)
  have hp := length_parity hg w
  rw [adjacent_length ha] at hp
  have he : ¬(openGraph F).Adj u v := fun h =>
    ((openGraph_adj _ _ _).mp h).1.2 (Set.mem_singleton _)
  have hn : w.length ≠ 1 := fun h => he (SimpleGraph.Walk.adj_of_length_eq_one h)
  have hs (e) (hm : e ∈ w.edges) : e ∈ (openGraph ω).edgeSet := by
    have hi := w.edges_subset_edgeSet hm
    rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet] at hi ⊢
    exact ⟨hi.1.1, hi.2⟩
  refine ⟨w.transfer _ hs, ?_⟩
  rw [SimpleGraph.Walk.isPath_transfer, SimpleGraph.Walk.length_transfer,
    SimpleGraph.Walk.edges_transfer]
  refine ⟨hw, by omega, fun hm => ?_⟩
  exact he ((openGraph F).mem_edgeSet.mp (w.edges_subset_edgeSet hm))

/-- P06, lines 795–797. A four-edge trail that repeats a vertex is closed
and is itself a four-cycle. -/
theorem four_cycle (hg : G ≤ graph nnSteps) {w : G.Walk u v} (ht : w.IsTrail)
    (hl : w.length = 4) (hr : ¬w.IsPath) :
    ∃ h : u = v, (h ▸ w : G.Walk v v).IsCycle := by
  rw [ht.isPath_iff_isSubwalk_imp_not_isCycle] at hr
  push Not at hr
  obtain ⟨z, c, ⟨a, b, rfl⟩, hc⟩ := hr
  have hp := length_parity hg c
  simp [l1] at hp
  have h3 := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  simp only [SimpleGraph.Walk.length_append] at hl
  have h0 : a.length = 0 := by omega
  have h1 : b.length = 0 := by omega
  have hu := SimpleGraph.Walk.eq_of_length_eq_zero h0
  have hv := SimpleGraph.Walk.eq_of_length_eq_zero h1
  subst u
  subst v
  have ha := (SimpleGraph.Walk.length_eq_zero_iff.mp h0).eq_nil
  have hb := (SimpleGraph.Walk.length_eq_zero_iff.mp h1).eq_nil
  subst a
  subst b
  exact ⟨rfl, by simpa using hc⟩

/-- P06, lines 795–797. In particular every four-edge trail with nonzero
displacement is simple, including the class of taxicab length two. -/
theorem four_simple (hg : G ≤ graph nnSteps) {w : G.Walk u v} (ht : w.IsTrail)
    (hl : w.length = 4) (hne : u ≠ v) : w.IsPath := by
  by_contra hr
  exact hne (four_cycle hg ht hl hr).choose

/-- P06, lines 797–799. The same forbidden-edge test excludes each
six-step simple witness from the allowed trails. -/
theorem forbidden_six (bad : Configuration 10) :
    {w : G.Walk u v | w.length = 6 ∧ w.IsPath ∧ ∃ e ∈ w.edges, e ∈ bad} ⊆
    {w : G.Walk u v | w.length = 6 ∧ w.IsTrail ∧ ∃ e ∈ w.edges, e ∈ bad} :=
  fun _ h => ⟨h.1, h.2.1.isTrail, h.2.2⟩

end C710.ShortPaths
