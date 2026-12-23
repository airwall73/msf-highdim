module

public import C710.Vendor.Percolation.Bond
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Set.Card

@[expose] public section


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
