module

/-
Copyright 2026 Anthropic, PBC. Apache-2.0. See LICENSE and NOTICE in this directory.
Selected and modified for C710 from tomhutchcroft/near-critical-diffusivity
c820fea91a7482c1755de0ec94ecb9f59ccfcacc, Percolation/Literature/
Basic.lean, PercolationProofs.lean and BernoulliPercolation.lean.
Upstream anthropics/formal-math, percolation, 795efb86f191735c5481675763537cfb4ff37e55.
Only the bond model, its event measurability and finite cylinders are retained.
Imports reduced, files combined, namespace isolated and measurability stated directly.
-/
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Logic.Equiv.List
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.SetBernoulli

@[expose] public section


namespace C710.Percolation

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

variable {V : Type*}

/-- A configuration of unoriented open edges. -/
abbrev BondConfig (V : Type*) : Type _ := Set (Sym2 V)

/-- Bernoulli bond percolation on `G` with edge density `p`: the product measure `P_p` on
`BondConfig V` under which each edge of `G` is open independently with probability `p` and
non-edges are closed; Mathlib's `setBer(G.edgeSet, p)`. (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
noncomputable def bondPercolation (G : SimpleGraph V) (p : unitInterval) :
    Measure (BondConfig V) :=
  setBer(G.edgeSet, p)

/-- `bondPercolation G p` is a probability measure (Mathlib's instance for `setBernoulli`).
(Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
instance instIsProbabilityMeasureBondPercolation (G : SimpleGraph V) (p : unitInterval) :
    IsProbabilityMeasure (bondPercolation G p) := by
  unfold bondPercolation; infer_instance

/-- The open subgraph of a bond configuration `ω`: `x ∼ y` iff `x ≠ y` and `s(x, y) ∈ ω`
(Mathlib's `SimpleGraph.fromEdgeSet`). (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
def openGraph (ω : BondConfig V) : SimpleGraph V := SimpleGraph.fromEdgeSet ω

/-- Adjacency in the open graph. (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
@[simp] theorem openGraph_adj (ω : BondConfig V) (x y : V) :
    (openGraph ω).Adj x y ↔ s(x, y) ∈ ω ∧ x ≠ y :=
  SimpleGraph.fromEdgeSet_adj ω

/-- The open cluster `C(x)` of `x` in the configuration `ω`: the vertices joined to `x` by an
open path. (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
def openCluster (ω : BondConfig V) (x : V) : Set V := {y | (openGraph ω).Reachable x y}

/-- `x ∈ C(x)`. (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
@[simp] theorem mem_openCluster_self (ω : BondConfig V) (x : V) : x ∈ openCluster ω x :=
  SimpleGraph.Reachable.refl x

/-- The event `{x ↔ y}` that `x` and `y` are joined by an open path. (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
def openConn (x y : V) : Set (BondConfig V) := {ω | (openGraph ω).Reachable x y}

/-- The event `{|C(x)| = ∞}` that the open cluster of `x` is infinite ("percolation occurs at
`x`"). (Grimmett 1999, §1.4.) [cite: GrimmettPercolation1999, §1.4] -/
def percolatesAt (x : V) : Set (BondConfig V) := {ω | (openCluster ω x).Infinite}

/-- The percolation probability `θ_x(p) = P_p(|C(x)| = ∞)`. (Grimmett 1999, §1.4, (1.6), p. 13.)
[cite: GrimmettPercolation1999, §1.4 (1.6) p. 13] -/
noncomputable def theta (G : SimpleGraph V) (x : V) (p : unitInterval) : ℝ :=
  (bondPercolation G p).real (percolatesAt x)

/-- The critical probability `p_c = sup {p | θ_x(p) = 0} = inf {p | θ_x(p) > 0}`
(Grimmett 1999, §1.4, (1.8), p. 13). Convention: the infimum is taken over `{p | 0 < θ_x(p)} ∪ {1}`,
so that `p_c = 1` when `θ_x ≡ 0` (e.g. `x` in a finite component); without the `∪ {1}` the real
`sInf ∅ = 0` would give the wrong value. [cite: GrimmettPercolation1999, §1.4 (1.8) p. 13] -/
noncomputable def criticalProb (G : SimpleGraph V) (x : V) : ℝ :=
  sInf ({p : ℝ | ∃ h : p ∈ unitInterval, 0 < theta G x ⟨p, h⟩} ∪ {1})

/-- `0 ≤ p_c ≤ 1`. (Grimmett 1999, §1.4.) [cite: GrimmettPercolation1999, §1.4]
This proof is an opaque definition boundary for the comparator: its type fixes the
membership theorem, and proof irrelevance makes the implementation immaterial. -/
def criticalProb_mem_Icc (G : SimpleGraph V) (x : V) : criticalProb G x ∈ Set.Icc 0 1 := by
  have h0 : ∀ p ∈ ({p : ℝ | ∃ h : p ∈ unitInterval, 0 < theta G x ⟨p, h⟩} ∪ {1}), 0 ≤ p := by
    rintro p (⟨h, -⟩ | h)
    · exact h.1
    · rw [Set.mem_singleton_iff] at h
      rw [h]; exact zero_le_one
  exact ⟨le_csInf ⟨1, Or.inr rfl⟩ h0, csInf_le ⟨0, h0⟩ (Or.inr rfl)⟩

/-- For a fixed list of vertices `a, l₀, l₁, …`, the event "consecutive vertices are joined by
open edges (and are distinct)", i.e. `a :: l` is a walk of the open graph, is measurable: by
induction on `l` it is a finite intersection of one-edge cylinders. (Grimmett 1999, §1.3, p. 10,
finite-dimensional cylinders.) [cite: GrimmettPercolation1999, §1.3 p. 10] -/
theorem measurableSet_isChain_openGraph (a : V) (l : List V) :
    MeasurableSet {ω : BondConfig V | List.IsChain (openGraph ω).Adj (a :: l)} := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have hset : {ω : BondConfig V | List.IsChain (openGraph ω).Adj (a :: b :: l)} =
        ({ω : BondConfig V | s(a, b) ∈ ω} ∩ {_ω | a ≠ b}) ∩
          {ω | List.IsChain (openGraph ω).Adj (b :: l)} := by
      ext ω
      simp only [List.isChain_cons_cons, openGraph_adj, ne_eq, Set.mem_ofPred_eq,
        Set.mem_inter_iff, and_assoc]
    rw [hset]
    exact ((measurableSet_mem _).inter (MeasurableSet.const _)).inter (ih b)

/-- `{x ↔ y}` as a countable union: `x` and `y` are joined by an open path iff for some list `l`
of vertices, `x :: l` is an open walk ending at `y` (reachability is the reflexive–transitive
closure of adjacency, Mathlib's `SimpleGraph.reachable_iff_reflTransGen`, and the latter is
witnessed by chains). (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3 p. 10] -/
theorem openConn_eq_iUnion (x y : V) :
    openConn x y = ⋃ l : List V, {ω : BondConfig V | List.IsChain (openGraph ω).Adj (x :: l) ∧
      (x :: l).getLast (List.cons_ne_nil _ _) = y} := by
  ext ω
  simp only [openConn, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · exact List.exists_isChain_cons_of_relationReflTransGen
  · rintro ⟨l, hl, hy⟩
    exact List.relationReflTransGen_of_exists_isChain_cons l hl hy

/-- Measurability of finite connection on a countable vertex set. -/
theorem measurableSet_openConn [Countable V] (x y : V) :
    MeasurableSet (openConn x y : Set (BondConfig V)) := by
  rw [openConn_eq_iUnion]
  refine MeasurableSet.iUnion fun l => ?_
  have hset : {ω : BondConfig V | List.IsChain (openGraph ω).Adj (x :: l) ∧
      (x :: l).getLast (List.cons_ne_nil _ _) = y} =
        {ω : BondConfig V | List.IsChain (openGraph ω).Adj (x :: l)} ∩
          {_ω | (x :: l).getLast (List.cons_ne_nil _ _) = y} := by
    ext ω; simp
  rw [hset]
  exact (measurableSet_isChain_openGraph x l).inter (MeasurableSet.const _)

/-! ### The percolation event -/

/-- `{|C(x)| = ∞}` as a countable intersection of countable unions: the open cluster of `x` is
infinite iff for every finite set `F` of vertices there is `y ∉ F` with `x ↔ y`.
(Grimmett 1999, §1.4, `θ(p) = P_p(|C| = ∞) = lim P_p(|C| ≥ n)`-type exhaustion.) [cite: GrimmettPercolation1999, §1.4 (1.9)] -/
theorem percolatesAt_eq_iInter (x : V) :
    percolatesAt x = ⋂ F : Finset V, ⋃ y ∈ (↑F : Set V)ᶜ, (openConn x y : Set (BondConfig V)) := by
  ext ω
  simp only [percolatesAt, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff,
    Finset.mem_coe, exists_prop, openConn]
  constructor
  · intro hinf F
    obtain ⟨y, hy, hyF⟩ := hinf.exists_notMem_finset F
    exact ⟨y, hyF, hy⟩
  · intro h hfin
    obtain ⟨y, hyF, hy⟩ := h hfin.toFinset
    exact hyF (hfin.mem_toFinset.2 hy)

/-- Measurability of an infinite open cluster at a given vertex. -/
theorem measurableSet_percolatesAt [Countable V] (x : V) :
    MeasurableSet (percolatesAt x : Set (BondConfig V)) := by
  rw [percolatesAt_eq_iInter]
  exact MeasurableSet.iInter fun F =>
    MeasurableSet.biUnion (Set.to_countable _) fun y _ => measurableSet_openConn x y

/-- **Finite-dimensional cylinder probabilities of `P_p`** (Grimmett,
*Percolation* (1999), §1.3; Broadbent–Hammersley, *Proc. Camb. Phil. Soc.* 53 (1957)). For a
finite set `F` of edges of `G`, the probability that all edges of `F` are open is `p ^ |F|`. [folklore] -/
theorem bondPercolation_real_setOf_subset (G : SimpleGraph V) (p : unitInterval)
    (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    (bondPercolation G p).real {ω | (F : Set (Sym2 V)) ⊆ ω} = (p : ℝ) ^ F.card := by
  classical
  have hpre : (fun q : Sym2 V → Prop => {i | q i}) ⁻¹' {ω : BondConfig V | (F : Set (Sym2 V)) ⊆ ω}
      = Set.pi (F : Set (Sym2 V)) (fun _ => {True}) := by
    ext q
    simp [Set.subset_def, Set.mem_pi]
  rw [measureReal_def, bondPercolation, setBernoulli_apply', hpre,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete)]
  have h1 : ∀ e ∈ F, (unitInterval.toNNReal p • Measure.dirac (e ∈ G.edgeSet) +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False : Measure Prop) {True}
      = unitInterval.toNNReal p := by
    intro e he
    have heT : (e ∈ G.edgeSet) = True := propext ⟨fun _ => trivial, fun _ => hF he⟩
    simp [heT]
  simp only [bernoulliMeasure_def]
  rw [Finset.prod_congr rfl h1, Finset.prod_const, ENNReal.toReal_pow, ENNReal.coe_toReal]
  rfl

/-- **One-edge marginals of Bernoulli bond percolation** (Grimmett, *Percolation* (1999), §1.3). Every edge `e` of `G` is open with probability exactly `p` under `P_p`. [folklore] -/
theorem bondPercolation_cylinder (G : SimpleGraph V) (p : unitInterval)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (bondPercolation G p).real {ω | e ∈ ω} = p := by
  have h := bondPercolation_real_setOf_subset G p {e} (by simpa using he)
  simpa using h

end C710.Percolation
