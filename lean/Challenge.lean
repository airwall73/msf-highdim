module

public import Mathlib

@[expose] public section

/-!
# Palomar challenge for manuscript A

This file restates, using only Mathlib, the two principal claims of
*The minimal spanning forest is disconnected in high dimensions*:
the critical two-point criterion and the disconnection theorem conditional on
the four cited literature inputs. The theorem bodies are deliberate `sorry`
holes; `Solution.lean` imports the proof development.
-/

noncomputable section

namespace WP2

open MeasureTheory Set Filter
open scoped BigOperators Classical

/-- The lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The `ℓ^∞` radius of a lattice site. -/
def rad {d : ℕ} (x : Site d) : ℕ := Finset.univ.sup (fun i => (x i).natAbs)

/-- The closed cube of radius `R` about `x` in the sup norm. -/
def box {d : ℕ} (x : Site d) (R : ℕ) : Set (Site d) := {y | rad (y-x) ≤ R}

/-- Two ordered pairs represent the same undirected bond. -/
def sameBond {d : ℕ} (x y u v : Site d) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- The critical kernel of order `2 - d`. -/
def k {d : ℕ} (x : Site d) : ℝ := (1 + (rad x : ℝ)) ^ (2 - (d : ℝ))

/-- Convolution of two functions on the lattice. -/
def latticeConv {d : ℕ} (u v : Site d → ℝ) (x : Site d) : ℝ :=
  ∑' y : Site d, u (x - y) * v y

end WP2

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site rad box latticeConv)
open scoped BigOperators Classical

variable {d R : ℕ}

/-- The real number two with an explicit numeral instance, so statement-level
definitions do not acquire declaration-local auxiliary proof constants. -/
abbrev palomarTwoR : ℝ :=
  @Nat.cast ℝ Real.instNatCast (@OfNat.ofNat ℕ 2 (instOfNatNat 2))

/-- The `ℓ¹` adjacency of `G_d(R)`, with nearest neighbours at `R = 1`. -/
def spreadAdj (R : ℕ) (x y : Site d) : Prop :=
  let dist := ∑ i : Fin d, (x i - y i).natAbs
  0 < dist ∧ dist ≤ R

/-- The simple graph `G_d(R)` on `ℤ^d`. -/
def spreadGraph (d R : ℕ) : SimpleGraph (Site d) where
  Adj := spreadAdj R
  symm := ⟨by
    intro x y h
    have hdist : (∑ i : Fin d, (y i - x i).natAbs) = ∑ i : Fin d, (x i - y i).natAbs := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Int.natAbs_neg (y i - x i), neg_sub]
    simpa only [spreadAdj, hdist] using h⟩
  loopless := ⟨by intro x; simp [spreadAdj]⟩

/-- One undirected bond of `G_d(R)`. -/
abbrev SpreadBond (d R : ℕ) := ↥((spreadGraph d R).edgeSet)

/-- The kernel `k_j(z) = (1 + |z|)^{j-d}`. -/
def k (j : ℝ) (z : Site d) : ℝ := (1 + (rad z : ℝ)) ^ (j - (d : ℝ))

/-- A label configuration on the bonds of `G_d(R)`. -/
abbrev SpreadWgt (d R : ℕ) := SpreadBond d R → unitInterval

/-- Independent uniform edge labels on `G_d(R)`. -/
def spreadLaw (d R : ℕ) : Measure (SpreadWgt d R) :=
  Measure.infinitePi (fun _bond : SpreadBond d R => (volume : Measure unitInterval))

/-- The label of a bond of `G_d(R)`, extended by zero off the edge set. -/
def spreadWeight (ω : SpreadWgt d R) (x y : Site d) : ℝ :=
  if h : spreadAdj R x y then (ω ⟨s(x, y), h⟩ : ℝ) else 0

/-- A bond of `G_d(R)` is open at level `p`. -/
def spreadOpened (ω : SpreadWgt d R) (p : ℝ) (x y : Site d) : Prop :=
  spreadAdj R x y ∧ spreadWeight ω x y ≤ p

/-- The cluster of `x` reached by finite paths open at level `p`. -/
def spreadCluster (ω : SpreadWgt d R) (p : ℝ) (x : Site d) : Set (Site d) :=
  {y | Relation.ReflTransGen (spreadOpened ω p) x y}

/-- The critical bond parameter for percolation on `G_d(R)`. -/
def spreadPc (d R : ℕ) : unitInterval :=
  sInf {p : unitInterval | 0 < (spreadLaw d R) {ω | (spreadCluster ω (p : ℝ) 0).Infinite}}

/-- The critical two-point function of ordinary bond percolation on `G_d(R)`. -/
def t_c (R : ℕ) (y : Site d) : ℝ :=
  (spreadLaw d R).real {ω | y ∈ spreadCluster ω (spreadPc d R : ℝ) 0}

/-- The mean-field two-point hypothesis (MF) for dimension `d` and range `R`. -/
structure MeanField (d R : ℕ) : Prop where
  dim_gt_six : 6 < d
  range_pos : 1 ≤ R
  bounds : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ y : Site d,
    c * WP2.k y ≤ t_c R y ∧ t_c R y ≤ C * WP2.k y

/-- Full-lattice Prim step; on exhaustion it returns the seed paired with itself. -/
def fullPrimNext (ω : SpreadWgt d R) (seen : Finset (Site d)) (o : Site d) :
    Site d × Site d :=
  let eligible (e : Site d × Site d) :=
    e.1 ∈ seen ∧ e.2 ∉ seen ∧ spreadAdj R e.1 e.2
  let label (e : Site d × Site d) := spreadWeight ω e.1 e.2
  if h : ∃ e, eligible e ∧ ∀ e', eligible e' → label e ≤ label e'
    then h.choose else (o, o)

/-- The set visited after `n` full-lattice Prim steps from `o`. -/
def fullPrimVisited (ω : SpreadWgt d R) (o : Site d) (n : ℕ) : Finset (Site d) :=
  Nat.rec {o} (fun (k : ℕ) (seen : Finset (Site d)) => insert (fullPrimNext ω seen o).2 seen) n

/-- The invasion cluster from `o`. -/
def invasionSites (ω : SpreadWgt d R) (o : Site d) : Set (Site d) :=
  {x | ∃ n, x ∈ fullPrimVisited ω o n}

/-- Adjacency in the free minimal spanning forest. -/
def forestAdj (ω : SpreadWgt d R) (x y : Site d) : Prop :=
  spreadAdj R x y ∧ ¬ Relation.ReflTransGen
    (fun u v => spreadOpened ω (spreadWeight ω x y) u v ∧ ¬ WP2.sameBond x y u v) x y

/-- Probability that the invasion from the origin visits `x`. -/
def invasionProb (d R : ℕ) (x : Site d) : ℝ :=
  (spreadLaw d R).real {ω | x ∈ invasionSites ω 0}

/-- Probability that the origin and `x` lie in one tree of the forest. -/
def forestProb (d R : ℕ) (x : Site d) : ℝ :=
  (spreadLaw d R).real {ω | Relation.ReflTransGen (forestAdj ω) 0 x}

/-- Almost surely the forest has infinitely many components. -/
def infinitelyManyTrees (d R : ℕ) : Prop :=
  ∀ᵐ ω ∂spreadLaw d R, ∀ m : ℕ, ∃ seeds : Fin m → Site d,
    ∀ i j, i ≠ j → ¬ Relation.ReflTransGen (forestAdj ω) (seeds i) (seeds j)

/-- The quantitative conclusion of the main theorem on `G_d(R)`. -/
def mainConclusion (d R : ℕ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : Site d,
    (c * k 4 x ≤ invasionProb d R x ∧ invasionProb d R x ≤ C * k 4 x) ∧
    (c * k 6 x ≤ forestProb d R x ∧ forestProb d R x ≤ C * k 6 x)) ∧
  infinitelyManyTrees d R

/-- Theorem 1.1: disconnection on `ℤ^d` for `d ≥ 11`, and on sufficiently
spread-out `G_d(R)` for every `d ≥ 7`, with the quantitative two-point bounds. -/
def paperThmMain : Prop :=
  (∀ d : ℕ, 11 ≤ d → mainConclusion d 1) ∧
  (∀ d : ℕ, 7 ≤ d → ∃ R₀ : ℕ, ∀ R : ℕ, 1 ≤ R → R₀ ≤ R → mainConclusion d R)

/-- Theorem 1.2: the critical two-point criterion. -/
def paperThmCriterion : Prop :=
  ∀ d R : ℕ, MeanField d R → mainConclusion d R

/-- Connectivity inside `A` using only edges satisfying `openEdge`. -/
def connectedIn (A : Set (Site d)) (openEdge : Site d → Site d → Prop)
    (z y : Site d) : Prop :=
  z ∈ A ∧ y ∈ A ∧ Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ openEdge u v) z y

/-- The two-point function restricted to a set `A`. -/
def twoPointIn (R : ℕ) (A : Set (Site d)) (p : ℝ) (z y : Site d) : ℝ :=
  (spreadLaw d R).real {ω | connectedIn A (spreadOpened ω p) z y}

/-- The internal vertex boundary of `B` in `G_d(R)`. -/
def innerBoundary (R : ℕ) (B : Set (Site d)) : Set (Site d) :=
  {u ∈ B | ∃ v ∉ B, spreadAdj R u v}

/-- Directed representation of the edges from `A` to `B`. -/
def edgesBetween (R : ℕ) (A B : Set (Site d)) : Set (Site d × Site d) :=
  {e | e.1 ∈ A ∧ e.2 ∈ B ∧ spreadAdj R e.1 e.2}

/-- The cited percolation inputs: near-critical one-arm decay, the critical
half-space two-point bound, and the finite-set boundary-flux estimate. -/
def paperLemPercolationInputs : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      (∀ (δ r : ℝ) (z : Site d), 0 ≤ δ → δ ≤ (spreadPc d R : ℝ) / palomarTwoR →
        palomarTwoR * (R : ℝ) + palomarTwoR ≤ r →
        (spreadLaw d R).real {ω | ∃ y ∈ innerBoundary R (box z ⌊r⌋₊),
          y ∈ spreadCluster ω ((spreadPc d R : ℝ) - δ) z}
        ≤ C * r ^ (-2 : ℤ) * Real.exp (-c * r * Real.sqrt δ)) ∧
      (∀ (i : Fin d) (a : ℤ) (above : Bool),
        let H : Set (Site d) := {x | if above then a ≤ x i else x i ≤ a}
        ∀ z ∈ H, ∀ y ∈ H, (z i - a).natAbs ≤ R →
          twoPointIn R H (spreadPc d R : ℝ) z y ≤ C * k 1 (y - z)) ∧
      (∀ A : Finset (Site d), ∀ (z : A),
        (spreadPc d R : ℝ) *
          (∑' e : edgesBetween R (A : Set (Site d)) (A : Set (Site d))ᶜ,
            twoPointIn R (A : Set (Site d)) (spreadPc d R : ℝ) z.val e.val.1) ≤ C)

/-- Alexander's forest-meeting criterion: forest connectivity agrees with
intersection of the two invasion clusters. -/
structure ForestMeetingInput : Prop where
  connected_iff_meeting : ∀ d R : ℕ, 1 ≤ d → 1 ≤ R →
    ∀ᵐ ω ∂spreadLaw d R, ∀ o x : Site d,
      Relation.ReflTransGen (forestAdj ω) o x ↔
        (invasionSites ω o ∩ invasionSites ω x).Nonempty

/-- Mean-field two-point estimates for nearest-neighbour percolation, supplied
by Fitzner–van der Hofstad for every dimension `d ≥ 11`. -/
structure FitznerVanderHofstadInput : Prop where
  meanField : ∀ d : ℕ, 11 ≤ d → MeanField d 1

/-- Mean-field two-point estimates for sufficiently spread-out finite-range
percolation in every dimension `d > 6`, supplied by Hara–van der Hofstad–Slade. -/
structure HaraVanderHofstadSladeInput : Prop where
  meanField : ∀ d : ℕ, 6 < d → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → MeanField d R

/-- The criterion, conditional on the percolation inputs and forest meeting. -/
theorem criterion_of_literature
    (percolation : paperLemPercolationInputs) (meeting : ForestMeetingInput) :
    paperThmCriterion := by
  sorry

/-- The main theorem, conditional on the same inputs and the two cited
mean-field estimates. -/
theorem main_of_literature
    (percolation : paperLemPercolationInputs) (meeting : ForestMeetingInput)
    (nearestNeighbor : FitznerVanderHofstadInput) (spreadOut : HaraVanderHofstadSladeInput) :
    paperThmMain := by
  sorry

end MSF.Highdim
