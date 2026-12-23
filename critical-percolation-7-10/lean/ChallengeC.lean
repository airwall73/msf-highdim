module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Logic.Equiv.List
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Palomar challenge for manuscript C

This file restates, using only Mathlib, the definitions and named results of
*Critical two-point functions on `ℤ^10` and on spread-out lattices above dimension six*.
The statements use deliberate `sorry` holes; `Solution.lean` imports the proof development.
The selected declarations are Theorem 1.1, Proposition 1.2, Lemma 2.3 and Proposition 4.1,
with all citation inputs stated explicitly as hypotheses.
-/

-- Definitions from C710.Vendor.Percolation.Bond (Mathlib-only).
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

-- Definitions from C710.Defs.
/-! The lattice and Bernoulli bond model of §§1–2, paper.tex 49–55 and 108. -/

noncomputable section

namespace C710

open MeasureTheory

/-- The lattice ℤᵈ. Its default Pi norm is the sup norm. -/
abbrev Site (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- Euclidean distance to the origin, denoted by |x| in the paper. -/
def euclidean (x : Site d) : ℝ := Real.sqrt (∑ i, (x i : ℝ) ^ 2)

/-- The weight ⟨x⟩ in §2.1, also called r in §2.4. -/
def bracket (x : Site d) : ℝ := 1 + ‖x‖

def l1 (x : Site d) : ℕ := ∑ i, (x i).natAbs

/-- The punctured closed ℓ¹ ball S^(1)_{d,R}. -/
def ballSteps (d R : ℕ) : Set (Site d) := {x | 0 < l1 x ∧ l1 x ≤ R}

/-- S^(∞)_d includes steps with some coordinates zero. -/
def cubeSteps (d : ℕ) : Set (Site d) := {x | x ≠ 0 ∧ ∀ i, (x i).natAbs ≤ 1}

/-- An arbitrary permutation and independent changes of coordinate signs. -/
def signedPerm (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d) : Site d :=
  fun i => if ε i then -x (σ i) else x (σ i)

/-- All step-set hypotheses in the spatial criterion, including the standing ones in §1. -/
structure Admissible (S : Set (Site d)) : Prop where
  finite : S.Finite
  nonzero : 0 ∉ S
  symmetric : ∀ x ∈ S, -x ∈ S
  generates : AddSubgroup.closure S = ⊤
  invariant : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d),
    signedPerm σ ε x ∈ S ↔ x ∈ S

/-- The undirected simple graph with jumps in S. -/
def graph (S : Set (Site d)) : SimpleGraph (Site d) := SimpleGraph.circulantGraph S

theorem graph_adj {S : Set (Site d)} (h0 : 0 ∉ S) (hs : ∀ x ∈ S, -x ∈ S)
    (u v : Site d) : (graph S).Adj u v ↔ v - u ∈ S := by
  rw [graph, SimpleGraph.circulantGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · simpa only [neg_sub] using hs _ h
    · exact h
  · intro h
    refine ⟨?_, Or.inr h⟩
    rintro rfl
    exact h0 (by simpa only [sub_self] using h)

/-- One coordinate per unordered pair. Nonedges are almost surely closed. -/
abbrev Configuration (d : ℕ) := Percolation.BondConfig (Site d)

/-- The independent Bernoulli(p) law on the bonds of the step graph. -/
def bondLaw (S : Set (Site d)) (p : unitInterval) : Measure (Configuration d) :=
  Percolation.bondPercolation (graph S) p

instance (S : Set (Site d)) (p : unitInterval) : IsProbabilityMeasure (bondLaw S p) := by
  unfold bondLaw
  infer_instance

/-- Open-path connectivity, including the trivial path. -/
def connection (u v : Site d) : Set (Configuration d) := Percolation.openConn u v

theorem measurableSet_connection (u v : Site d) : MeasurableSet (connection u v) :=
  Percolation.measurableSet_openConn u v

/-- τ_p(x) = P_p(0 ↔ x). -/
def tau (S : Set (Site d)) (p : unitInterval) (x : Site d) : ℝ :=
  (bondLaw S p).real (connection 0 x)

/-- The threshold for positive probability of an infinite open cluster at the origin.
The infimum includes 1, giving threshold 1 even for a finite component. -/
def pc (S : Set (Site d)) : unitInterval :=
  ⟨Percolation.criticalProb (graph S) 0, Percolation.criticalProb_mem_Icc _ _⟩

/-- The degree m = |S| for finite symmetric punctured S. -/
def degree (S : Set (Site d)) : ℕ := S.ncard

/-- Normalized step distribution D, called J in §4. -/
def stepKernel (S : Set (Site d)) : Site d → ℝ :=
  S.indicator (fun _x => (degree S : ℝ)⁻¹)

/-- Rescaled parameter z = mp. We index T_z by the corresponding p. -/
def z (S : Set (Site d)) (p : unitInterval) : ℝ := degree S * (p : ℝ)

def zc (S : Set (Site d)) : ℝ := z S (pc S)

end C710

-- Definitions from C710.Statements.
/-!
The four named propositions of paper.tex, identified by TeX labels.
The PDF numbers them consecutively, from 1 through 4.
-/

noncomputable section

namespace C710

open Filter MeasureTheory
open scoped ENNReal Topology

variable {d : ℕ}

/-- The filter |x|₂ → ∞, without any restriction on direction. -/
def atInfinity (d : ℕ) : Filter (Site d) := comap euclidean atTop

/-- Equation (1). The same positive real amplitude works along every escaping sequence. -/
def criticalAsymptotic (S : Set (Site d)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ x : ℕ → Site d, Tendsto (fun n => euclidean (x n)) atTop atTop →
    Tendsto (fun n => tau S (pc S) (x n) / (A * euclidean (x n) ^ (2 - (d : ℝ))))
      atTop (𝓝 1)

/-- Theorem 1.1 (th, lines 57–77), including every unit cube in d ≥ 7. -/
def claim_main : Prop :=
  criticalAsymptotic (ballSteps 7 4) ∧
  criticalAsymptotic (ballSteps 8 3) ∧
  criticalAsymptotic (ballSteps 9 3) ∧
  criticalAsymptotic (ballSteps 10 1) ∧
  ∀ d : ℕ, 7 ≤ d → criticalAsymptotic (cubeSteps d)

/-! ## Fourier conventions and the two uniform estimates -/

abbrev Frequency (d : ℕ) := Fin d → ℝ

def torusBox (d : ℕ) : Set (Frequency d) :=
  Set.Icc (fun _i => -Real.pi) (fun _i => Real.pi)

def torusMeasure (d : ℕ) : Measure (Frequency d) :=
  (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ • volume.restrict (torusBox d)

def frequencyNorm (k : Frequency d) : ℝ := Real.sqrt (∑ i, k i ^ 2)

def character (k : Frequency d) (x : Site d) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, k i * (x i : ℝ) : ℝ) : ℂ))

/-- Fourier series for summable spatial kernels. Used for subcritical τ, D and
the moment-controlled N,F. Critical T is specified by inverse coefficients below. -/
def fourier (f : Site d → ℝ) (k : Frequency d) : ℂ :=
  ∑' x : Site d, (f x : ℂ) * character k x

def inverseCoeff (u : Frequency d → ℂ) (x : Site d) : ℂ :=
  ∫ k, u k * character (-k) x ∂torusMeasure d

def stepSymbol (S : Set (Site d)) (k : Frequency d) : ℝ :=
  (fourier (stepKernel S) k).re

/-- Equation (2), with existence of the two pure derivatives along the full
periodic extension, also at faces of the centred box. -/
def fourierBound (S : Set (Site d)) (p : unitInterval) (C : ℝ) : Prop :=
  ∀ k ∈ torusBox d, k ≠ 0 → ∀ i : Fin d,
    let line := fun t : ℝ => fourier (tau S p) (k + Pi.single i t)
    DifferentiableAt ℝ line 0 ∧ DifferentiableAt ℝ (deriv line) 0 ∧
    ∀ j : ℕ, j ≤ 2 → ‖iteratedDeriv j line 0‖ ≤ C / frequencyNorm k ^ (2 + j)

/-- Extended nonnegative sums keep divergence visible in the diagram estimates. -/
abbrev PositiveKernel (d : ℕ) := Site d → ℝ≥0∞

def conv (f g : PositiveKernel d) (x : Site d) : ℝ≥0∞ :=
  ∑' y : Site d, f y * g (x - y)

def convPow (f : PositiveKernel d) : ℕ → PositiveKernel d
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => conv (convPow f n) f

def positiveTau (S : Set (Site d)) (p : unitInterval) : PositiveKernel d :=
  fun x => ENNReal.ofReal (tau S p x)

def positiveStep (S : Set (Site d)) : PositiveKernel d :=
  fun x => ENNReal.ofReal (stepKernel S x)

/-- The smeared line z D * T_z, with z = mp. -/
def smeared (S : Set (Site d)) (p : unitInterval) : PositiveKernel d :=
  fun x => ENNReal.ofReal (z S p) * conv (positiveStep S) (positiveTau S p) x

/-- v_z at z = mp. -/
def vDiagram (S : Set (Site d)) (p : unitInterval) : ℝ≥0∞ :=
  ⨆ x, conv (smeared S p) (convPow (positiveTau S p) 2) x

/-- t_z at z = mp. -/
def tDiagram (S : Set (Site d)) (p : unitInterval) : ℝ≥0∞ :=
  ⨆ x, convPow (positiveTau S p) 3 x

/-- Equation (3) at one parameter. -/
def blockBound (S : Set (Site d)) (p : unitInterval) (ρ : ℝ≥0∞) : Prop :=
  2 * vDiagram S p * tDiagram S p ≤ ρ

/-- Proposition 1.2 (prop:criterion, lines 114–122). One left neighbourhood
and one pair of constants work simultaneously for (2) and (3). -/
def claim_spatialCriterion : Prop :=
  ∀ (d : ℕ) (S : Set (Site d)), 7 ≤ d → Admissible S →
    (∃ (z₀ C : ℝ) (ρ : ℝ≥0∞), z₀ < zc S ∧ 0 < C ∧ ρ < 1 ∧
      ∀ p : unitInterval, z₀ < z S p → z S p < zc S →
        fourierBound S p C ∧ blockBound S p ρ) →
    criticalAsymptotic S

/-! ## The half-step and its endpoint -/

/-- Equation (9). The inverse coefficient clause encodes the a.e. quotient
identity without summing the critical two-point function. The value of the
quotient at zero does not affect the integral. -/
def infrared (T N F : Site d → ℝ) (c₀ : ℝ) : Prop :=
  let u := fourier F
  let quotient := fun k => fourier N k / u k
  0 < c₀ ∧
  (∃ c : ℝ, 0 < c ∧ ∀ k ∈ torusBox d,
    (u k).im = 0 ∧ c * frequencyNorm k ^ 2 ≤ (u k).re) ∧
  Asymptotics.IsLittleO (𝓝 0)
    (fun k => u k - ((c₀ * frequencyNorm k ^ 2 : ℝ) : ℂ))
    (fun k : Frequency d => frequencyNorm k ^ 2) ∧
  Integrable quotient (torusMeasure d) ∧
  ∀ x : Site d, inverseCoeff quotient x = (T x : ℂ)

/-- r^s f belongs to ℓ^(5/3) for counting measure. -/
def weightedLp (f : Site d → ℝ) (s : ℝ) : Prop :=
  Summable (fun x => |bracket x ^ s * f x| ^ (5 / 3 : ℝ))

def gaussianAmplitude (N : Site d → ℝ) (c₀ : ℝ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2 - 1) / (4 * Real.pi ^ ((d : ℝ) / 2)) *
    ((fourier N 0).re / c₀)

/-- Lemma 2.3 (deconv, lines 325–333 of revision 9df3e54).
The Gaussian amplitude must be nonzero. The D-family proof allows
asymmetric N and derives evenness of F from the real symbol. -/
def claim_deconvolution : Prop :=
  ∀ (d : ℕ) (T N F : Site d → ℝ) (s c₀ : ℝ),
    7 ≤ d → 9 / 2 ≤ s → s ≤ (d : ℝ) - 2 →
    infrared T N F c₀ → (fourier N 0).re ≠ 0 →
    Summable (fun x => bracket x ^ (9 / 4 : ℝ) * (|N x| + |F x|)) →
    weightedLp N s → weightedLp F s →
    (s < (d : ℝ) - 2 →
      Asymptotics.IsBigO (atInfinity d) T (fun x => bracket x ^ (-s))) ∧
    (s = (d : ℝ) - 2 →
      Asymptotics.IsEquivalent (atInfinity d) T
        (fun x => gaussianAmplitude N c₀ * euclidean x ^ (2 - (d : ℝ))))

/-! ## Nearest neighbours in dimension ten -/

def nnSteps : Set (Site 10) := ballSteps 10 1

def alpha : ℝ := 18 / 19

/-- The normalized Fourier supremum of §4. The transform is real by symmetry. -/
def F2 (p : unitInterval) : ℝ :=
  alpha⁻¹ * sSup ((fun k => (1 - stepSymbol nnSteps k) *
    (fourier (tau nnSteps p) k).re) '' torusBox 10)

/-- W_{n,l,p} = (|·|₂² τ_p) * τ_p^{*n} * J^{*l}. -/
def W (p : unitInterval) (n l : ℕ) : PositiveKernel 10 :=
  let f := positiveTau nnSteps p
  conv (conv (fun x => ENNReal.ofReal (euclidean x ^ 2) * f x) (convPow f n))
    (convPow (positiveStep nnSteps) l)

def offOriginSup (f : PositiveKernel 10) : ℝ≥0∞ := ⨆ x : Site 10, ⨆ (_ : x ≠ 0), f x

/-- The six entries in the printed order, with only the first evaluated at zero. -/
def weights (p : unitInterval) : Fin 6 → ℝ≥0∞ :=
  ![W p 1 6 0, offOriginSup (W p 0 0), offOriginSup (W p 1 0),
    offOriginSup (W p 1 1), offOriginSup (W p 1 2), offOriginSup (W p 1 3)]

/-- A closed bootstrap box. The sign check retains the real order even for
an arbitrary proposed improved bound c' below zero. -/
def inBox (p : unitInterval) (g : ℝ) (c : Fin 6 → ℝ) : Prop :=
  F2 p ≤ g ∧ ∀ i, 0 ≤ c i ∧ weights p i ≤ ENNReal.ofReal (c i)

/-- Proposition 4.1 (firstexit, lines 536–542). The improved constants are
fixed across all subintervals. The endpoint b may exceed the critical point. -/
def claim_firstExit : Prop :=
  ∀ (a : unitInterval) (b g g' : ℝ) (c c' : Fin 6 → ℝ),
    (a : ℝ) ≤ b → a < pc nnSteps → 0 < g → (∀ i, 0 < c i) →
    F2 a < g → (∀ i, weights a i < ENNReal.ofReal (c i)) →
    g' < g → (∀ i, c' i < c i) →
    (∀ p : unitInterval, a ≤ p → (p : ℝ) ≤ b → p < pc nnSteps →
      (∀ q ∈ Set.Icc a p, inBox q g c) → inBox p g' c') →
    ∀ p : unitInterval, a ≤ p → (p : ℝ) ≤ b → p < pc nnSteps →
      inBox p g' c' ∧ ∀ k ∈ torusBox 10, k ≠ 0 →
        (fourier (tau nnSteps p) k).re ≤ alpha * g / (1 - stepSymbol nnSteps k)

end C710

namespace C710.Criterion

open Filter Topology MeasureTheory Asymptotics Finset
open scoped ENNReal

variable {d : ℕ}

/-- LAB: divergence of the susceptibility along every increasing sequence approaching criticality. -/
def Divergence (S : Set (Site d)) : Prop :=
  ∀ p : ℕ → unitInterval, StrictMono p → (∀ n, p n < pc S) →
    Tendsto p atTop (𝓝 (pc S)) → Tendsto (fun n => ∑' x, tau S (p n) x) atTop atTop

end C710.Criterion

namespace C710.Marked

open Filter Topology MeasureTheory Asymptotics Finset
open scoped ENNReal

variable {d : ℕ}

/-- LEXP: summability of the subcritical two-point function. -/
def SubcriticalSum (S : Set (Site d)) : Prop :=
  ∀ p : unitInterval, z S p < zc S → Summable (tau S p)

end C710.Marked

namespace C710.Tails

open Filter Topology MeasureTheory Asymptotics Finset
open scoped ENNReal

variable {d : ℕ}

/-- LBK: two finite open-bond witnesses for the two connection events. -/
def separated (x y u v : Site d) : Set (Configuration d) :=
  {ω | ∃ A B : Finset (Sym2 (Site d)), Disjoint A B ∧ (A : Set _) ⊆ ω ∧ (B : Set _) ⊆ ω ∧
    (A : Set _) ∈ connection x y ∧ (B : Set _) ∈ connection u v}

/-- LBK: the finite-witness version of the van den Berg–Kesten inequality. -/
def ConnectionBK (S : Set (Site d)) (p : unitInterval) : Prop :=
  ∀ x y u v, (bondLaw S p).real (separated x y u v) ≤
    (bondLaw S p).real (connection x y) * (bondLaw S p).real (connection u v)

end C710.Tails

namespace C710.Criterion

open Filter Topology MeasureTheory Asymptotics Finset
open scoped ENNReal

variable {d : ℕ}

/-- Per-coordinate isotropic variance of the random walk with step kernel of `S`. -/
def variance (S : Set (Site d)) : ℝ :=
  (∑' x, euclidean x ^ 2 * stepKernel S x) / d

/-- The ordinary random-walk Green potential on the lattice. -/
def green (S : Set (Site d)) (x : Site d) : ℝ≥0∞ :=
  ∑' n, convPow (positiveStep S) n x

/-- LHARA: asymptotic of the reference random walk Green potential. -/
def Hara (S : Set (Site d)) : Prop :=
  IsLittleO (atInfinity d)
    (fun x => (green S x).toReal - Real.Gamma ((d : ℝ)/2 - 1) /
      (2 * Real.pi ^ ((d : ℝ)/2) * variance S) * euclidean x ^ (2 - (d : ℝ)))
    (fun x => euclidean x ^ (2 - (d : ℝ)))

/-- CRIT: the four cited inputs (LAB, LEXP, LBK and LHARA). -/
structure Literature (S : Set (Site d)) : Prop where
  sharp : Divergence S
  decay : C710.Marked.SubcriticalSum S
  bk : ∀ q : unitInterval, C710.Tails.ConnectionBK S q
  walk : Hara S

end C710.Criterion

namespace C710.Packing

variable {V E : Type} [Fintype V] [Fintype E]

/-- A finite spanning tree in a multigraph, characterized by the cut condition. -/
def Tree (u v : E → V) (t : Finset E) : Prop :=
  t.card + 1 = Fintype.card V ∧ ∀ c : V → Bool, Function.Surjective c →
    ∃ e ∈ t, c (u e) ≠ c (v e)

/-- A packing of pairwise edge-disjoint spanning trees. -/
def Packed (u v : E → V) (k : ℕ) : Prop :=
  ∃ t : Fin k → Finset E, (∀ i, Tree u v (t i)) ∧
    Pairwise fun i j => Disjoint (t i) (t j)

/-- LNW: the Nash-Williams spanning-tree packing criterion for finite multigraphs. -/
def NashWilliams : Prop :=
  ∀ (V E : Type) [Fintype V] [Nonempty V] [Fintype E] (u v : E → V) (k : ℕ),
    (∀ (h : ℕ) (c : V → Fin h), Function.Surjective c →
      k * (h - 1) ≤ ∑ e, if c (u e) ≠ c (v e) then 1 else 0) → Packed u v k

end C710.Packing

namespace C710.Lace

variable {d : ℕ}

/-- LBK/BCH: two connections witnessed by bond-disjoint finite sets of open edges. -/
def doubleEvent (x : Site d) : Set (Configuration d) :=
  {ω | ∃ A B : Finset (Sym2 (Site d)), Disjoint A B ∧ (A : Set _) ⊆ ω ∧ (B : Set _) ⊆ ω ∧
    (A : Set _) ∈ connection 0 x ∧ (B : Set _) ∈ connection 0 x}

/-- Signed order `n` of a coefficient sequence, including positive order zero. -/
def signed (a : ℕ → Site d → ℝ) (n : ℕ) (x : Site d) := (-1 : ℝ)^n * a n x

end C710.Lace

namespace C710.Blocks

/-- A pair of lattice sites indexing an endpoint pair of a diagram. -/
abbrev Pair (d : ℕ) := Site d × Site d

end C710.Blocks

namespace C710.Exhaustion

open Filter Topology MeasureTheory Percolation Lace Finset Blocks
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- Restriction of a bond configuration to the induced subgraph on `V`. -/
def inside (V : Finset (Site d)) (ω : Configuration d) : Configuration d :=
  {e | e ∈ ω ∧ ∃ u ∈ V, ∃ v ∈ V, e = s(u,v)}

/-- Finite-volume connection probability for the induced graph on `V`. -/
def prob (S : Set (Site d)) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) :=
  (bondLaw S p).real (inside V ⁻¹' connection x y)

/-- Finite-volume one-step continuation kernel. -/
def step (hs : S.Finite) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) : ℝ :=
  p * ∑ z ∈ hs.toFinset, if x ∈ V ∧ x+z ∈ V then prob S p V (x+z) y else 0

/-- Finite-volume identity plus one-step tail. -/
def tail (hs : S.Finite) (p : unitInterval) (V : Finset (Site d)) (x y : Site d) : ℝ :=
  (if y-x = 0 then 1 else 0) + step hs p V x y

/-- Induced-graph kernels of the BCHSS diagram expansion. -/
structure Net (d : ℕ) where
  V : Finset (Site d)
  T : Site d → Site d → ℝ≥0∞
  X : Site d → Site d → ℝ≥0∞

/-- The induced-graph kernel family for `S`, `p` and `V`. -/
def graphNet (hs : S.Finite) (p : unitInterval) (V : Finset (Site d)) : Net d :=
  ⟨V,fun x y => ENNReal.ofReal (prob S p V x y),fun x y => ENNReal.ofReal (step hs p V x y)⟩

namespace Net

variable (G : Net d)

/-- Rooted triangle block. -/
def tri (x : Site d) (a : Pair d) :=
  G.T x a.1 * G.T x a.2 * G.T a.1 a.2

/-- Entering pair block. -/
def bond (a b : Pair d) := G.T a.1 b.1 * G.X a.2 b.2

/-- Four-edge and identified-site bridge blocks. -/
def bridge (b c : Pair d) :=
  G.T b.1 b.2 * G.T b.1 c.2 * G.T b.2 c.1 * G.T c.1 c.2 +
    if b.2 = c.1 then
      ∑ w ∈ G.V, G.T c.1 w * G.T w b.1 * G.T w c.2 * G.T b.1 c.2
    else 0

/-- Sum over an intermediate pair. -/
def link (a c : Pair d) := ∑ b ∈ G.V ×ˢ G.V, G.bond a b * G.bridge b c

/-- Links of order `n` in the finite diagram expansion. -/
def links : ℕ → Pair d → Site d → ℝ≥0∞
  | 0, a, x => ∑ b ∈ G.V ×ˢ G.V, G.bond a b * G.tri x b
  | n+1, a, x => ∑ c ∈ G.V ×ˢ G.V, G.link a c * links n c x

/-- Finite-graph diagram of order `n` rooted at `x`. -/
def diagram (n : ℕ) (x : Site d) :=
  ∑ a ∈ G.V ×ˢ G.V, G.tri 0 a * G.links n a x

end Net

/-- The finite remainder in the BCHSS expansion, written by subtraction. -/
def residual (hs : S.Finite) (p : unitInterval) (V : Finset (Site d))
    (a : ℕ → Site d → ℝ) (m : ℕ) (x : Site d) :=
  prob S p V 0 x - (tail hs p V 0 x +
    ∑ i ∈ range (m+1), ∑ y ∈ V, signed a i y * tail hs p V y x)

/-- A common family of finite-graph coefficients extending the BCHSS inputs. -/
structure FiniteOrders (hs : S.Finite) (p : unitInterval) (V : Finset (Site d))
    (a : ℕ → Site d → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ a i x
  support : ∀ i x, x ∉ V → a i x = 0
  atZero : a 0 0 = 0
  double : ∀ x ≠ 0, a 0 x ≤ (bondLaw S p).real (inside V ⁻¹' doubleEvent x)
  positive : ∀ n x, ENNReal.ofReal (a (n+1) x) ≤ (graphNet hs p V).diagram n x
  remainder : ∀ n x, x ∈ V → ENNReal.ofReal |residual hs p V a (n+1) x| ≤
    ∑ y ∈ V, ENNReal.ofReal (a (n+1) y) * (graphNet hs p V).X y x

/-- LBCH1 and LBCH3: existence of finite-graph coefficient families. -/
def FiniteBCH (hs : S.Finite) : Prop :=
  ∀ (p : unitInterval) (V : Finset (Site d)), 0 ∈ V → ∃ a, FiniteOrders hs p V a

end C710.Exhaustion

namespace C710.Deconvolution

/-- LHARA for the nearest-neighbour lattice in every dimension `d ≥ 7`. -/
def NearestHara : Prop := ∀ d : ℕ, 7 ≤ d → C710.Criterion.Hara (ballSteps d 1)

end C710.Deconvolution

namespace C710.Criterion

/-- Theorem 1.1 conditional on the literature inputs in `Literature`, finite-BCH
expansions and the Nash-Williams packing theorem. -/
theorem main_of_literature
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams) :
    claim_main := by
  sorry

/-- Proposition 1.2: the spatial critical two-point criterion under the same
literature assumptions. -/
theorem spatial_of_literature
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams) :
    claim_spatialCriterion := by
  sorry

end C710.Criterion

namespace C710.Bootstrap

/-- Proposition 4.1: the first-exit bootstrap bound for the nearest-neighbour walk in dimension 10. -/
theorem exit : C710.claim_firstExit := by
  sorry

end C710.Bootstrap

namespace C710.Deconvolution

/-- Lemma 2.3: the deconvolution asymptotic under the nearest-neighbour LHARA input. -/
theorem of_walk (hw : NearestHara) : C710.claim_deconvolution := by
  sorry

end C710.Deconvolution
