module

/-
Copyright 2026 Anthropic, PBC. Apache-2.0. See LICENSE and NOTICE.
Selected and modified from tomhutchcroft/near-critical-diffusivity,
c820fea91a7482c1755de0ec94ecb9f59ccfcacc, Percolation/Literature/
LatticeModels/LatticeGraph.lean,
LatticeModels/ThermodynamicLimit.lean,
Basic.lean,
PercolationProofs.lean,
BernoulliPercolation.lean,
SiteConnectionTools.lean.
C710 adaptation for E01 (paper line 543). Uses the shared bond law,
local namespaces, trimmed dependencies and Lean 4.35.0-rc2.
-/
public import C710.Defs
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Int.SuccPred
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval
public import Mathlib.Logic.Equiv.List
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section


namespace C710.Percolation.LatticeModels

open Finset

namespace Site

/-- Translation of `ℤ^d` by the vector `v`, `x ↦ x + v`, as a bijection (Mathlib's
`Equiv.addRight`). (Friedli–Velenik 2017, §3.1, translation invariance.) [cite: FriedliVelenikSMLS2017, §3.1 (translation invariance)] -/
def shift {d : ℕ} (v : Site d) : Site d ≃ Site d := Equiv.addRight v

/-- `Site.shift v x = x + v`. (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem shift_apply {d : ℕ} (v x : Site d) : shift v x = x + v := rfl

/-- The inverse of translation by `v` is translation by `-v`. (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem shift_symm_apply {d : ℕ} (v x : Site d) : (shift v).symm x = x - v := by
  simp [shift, sub_eq_add_neg]

variable {d : ℕ}

/-- In the product order on `ℤ^d`, `y` covers `x` iff `y` is obtained from `x` by adding a unit
coordinate vector. This is `Pi.covBy_iff` combined with `Order.covBy_iff_add_one_eq` for `ℤ`.
(Folklore; cf. Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
theorem covBy_iff {x y : Site d} : x ⋖ y ↔ ∃ i, y = x + Pi.single i 1 := by
  rw [Pi.covBy_iff_exists_right_eq]
  constructor
  · rintro ⟨i, a, h, rfl⟩
    rw [Order.covBy_iff_add_one_eq] at h
    subst h
    refine ⟨i, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  · rintro ⟨i, rfl⟩
    refine ⟨i, x i + 1, Order.covBy_iff_add_one_eq.2 rfl, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]

end Site

/-! ### The nearest-neighbour graph on `ℤ^d` -/

variable {d : ℕ}

/-- The nearest-neighbour graph on `ℤ^d`: `x ∼ y` iff `x` and `y` differ by a unit coordinate
vector. Defined as Mathlib's Hasse diagram of the product partial order on `Fin d → ℤ`
(see `zdGraph_adj_iff` for the equivalence). (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
noncomputable abbrev zdGraph (d : ℕ) : SimpleGraph (Site d) := SimpleGraph.hasse (Site d)

/-- Adjacency in `ℤ^d`: `x ∼ y` iff `y = x + eᵢ` or `x = y + eᵢ` for some coordinate `i`.
(Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
theorem zdGraph_adj_iff (x y : Site d) :
    (zdGraph d).Adj x y ↔ ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1 := by
  rw [SimpleGraph.hasse_adj, Site.covBy_iff, Site.covBy_iff, ← exists_or]

/-- Adjacency in `ℤ^d` is decidable (via `zdGraph_adj_iff`). (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
instance : DecidableRel (zdGraph d).Adj := fun x y =>
  decidable_of_iff _ (zdGraph_adj_iff x y).symm

/-- `ℤ^d` is locally finite: the neighbours of `x` are among the `2d` points `x ± eᵢ`.
(Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
instance : (zdGraph d).LocallyFinite := fun x =>
  Fintype.ofFinset
    (((univ : Finset (Fin d × Bool)).image fun p =>
        if p.2 then x + Pi.single p.1 1 else x - Pi.single p.1 1).filter
      fun y => (zdGraph d).Adj x y)
    (by
      intro y
      simp only [mem_filter, mem_image, mem_univ, true_and, SimpleGraph.mem_neighborSet,
        and_iff_right_iff_imp]
      intro h
      obtain ⟨i, h | h⟩ := (zdGraph_adj_iff x y).1 h
      · exact ⟨(i, true), by simp [h]⟩
      · exact ⟨(i, false), by simp [h]⟩)

/-- The nearest-neighbour graph is translation invariant. (Friedli–Velenik 2017, §3.1.)
Not a `simp` lemma: `zdGraph` is reducible, so `simp` unfolds adjacency via `SimpleGraph.hasse_adj`
first. [cite: FriedliVelenikSMLS2017, §3.1] -/
theorem zdGraph_adj_shift_iff (v x y : Site d) :
    (zdGraph d).Adj (Site.shift v x) (Site.shift v y) ↔ (zdGraph d).Adj x y := by
  simp only [zdGraph_adj_iff, Site.shift_apply, add_right_comm _ v, add_left_inj]

/-! ### Finite-volume boundaries in a locally finite graph -/

section Boundary

variable {V : Type*} (G : SimpleGraph V)

/-- The outer (exterior) vertex boundary `∂ᵉˣΛ` of a finite vertex set `Λ`: the vertices outside
`Λ` adjacent to some vertex of `Λ`. (Friedli–Velenik 2017, §3.6.3, `∂ᵉˣΔ`, after (3.26).)
[cite: FriedliVelenikSMLS2017, §3.6.3 (exterior boundary, after (3.26))] -/
def outerBoundary [DecidableEq V] [G.LocallyFinite] (Λ : Finset V) : Finset V :=
  (Λ.biUnion fun x => G.neighborFinset x) \ Λ

/-- The inner (interior) vertex boundary `∂ⁱⁿΛ`: the vertices of `Λ` adjacent to some vertex
outside `Λ`. (Friedli–Velenik 2017, §3.2.1, `∂ⁱⁿΛ`, after (3.3).) [cite: FriedliVelenikSMLS2017, §3.2.1 (interior boundary, after (3.3))] -/
def innerBoundary [DecidableEq V] [G.LocallyFinite] (Λ : Finset V) : Finset V :=
  Λ.filter fun x => ∃ y ∈ G.neighborFinset x, y ∉ Λ

/-- The edges of `G` with at least one endpoint in `Λ` (Friedli–Velenik 2017, §3.1, `ℰ_Λ^b`,
used for non-free boundary conditions). [cite: FriedliVelenikSMLS2017, §3.1 (the edge set ℰ_Λ^b)] -/
def edgesTouching [DecidableEq V] [G.LocallyFinite] (Λ : Finset V) : Finset (Sym2 V) :=
  Λ.biUnion fun x => G.incidenceFinset x

/-- The edges of `G` with both endpoints in `Λ` (Friedli–Velenik 2017, §3.1, `ℰ_Λ`, free
boundary condition), as the sub-finset of `edgesTouching G Λ` of edges lying in `Λ.sym2`
(this phrasing keeps the instance requirements at `[DecidableEq V] [G.LocallyFinite]`). [cite: FriedliVelenikSMLS2017, §3.1 (the edge set ℰ_Λ, free boundary condition)] -/
def edgesIn [DecidableEq V] [G.LocallyFinite] (Λ : Finset V) : Finset (Sym2 V) :=
  (edgesTouching G Λ).filter fun e => e ∈ Λ.sym2

/-- The edge boundary of `Λ`: edges of `G` with exactly one endpoint in `Λ`, i.e.
`edgesTouching G Λ \ edgesIn G Λ`. (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
def edgeBoundary [DecidableEq V] [G.LocallyFinite] (Λ : Finset V) :
    Finset (Sym2 V) :=
  edgesTouching G Λ \ edgesIn G Λ

variable {G}

/-- Membership in the outer boundary. (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem mem_outerBoundary_iff [DecidableEq V] [G.LocallyFinite] {Λ : Finset V} {x : V} :
    x ∈ outerBoundary G Λ ↔ x ∉ Λ ∧ ∃ y ∈ Λ, G.Adj x y := by
  simp only [outerBoundary, mem_sdiff, mem_biUnion, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨⟨y, hy, h⟩, hx⟩
    exact ⟨hx, y, hy, h.symm⟩
  · rintro ⟨hx, y, hy, h⟩
    exact ⟨⟨y, hy, h.symm⟩, hx⟩

/-- Membership in the inner boundary. (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem mem_innerBoundary_iff [DecidableEq V] [G.LocallyFinite] {Λ : Finset V} {x : V} :
    x ∈ innerBoundary G Λ ↔ x ∈ Λ ∧ ∃ y ∉ Λ, G.Adj x y := by
  simp only [innerBoundary, mem_filter, SimpleGraph.mem_neighborFinset]
  exact and_congr_right fun _ => ⟨fun ⟨y, h, hy⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, h, hy⟩⟩

/-- Membership in `edgesTouching`: an edge of `G` with some endpoint in `Λ`.
(Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem mem_edgesTouching_iff [DecidableEq V] [G.LocallyFinite] {Λ : Finset V} {e : Sym2 V} :
    e ∈ edgesTouching G Λ ↔ e ∈ G.edgeSet ∧ ∃ x ∈ Λ, x ∈ e := by
  simp only [edgesTouching, mem_biUnion, SimpleGraph.mem_incidenceFinset,
    SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, he, hxe⟩
    exact ⟨he, x, hx, hxe⟩
  · rintro ⟨he, x, hx, hxe⟩
    exact ⟨x, hx, he, hxe⟩

/-- Membership in `edgesIn`: an edge of `G` all of whose endpoints lie in `Λ`.
(Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem mem_edgesIn_iff [DecidableEq V] [G.LocallyFinite] {Λ : Finset V} {e : Sym2 V} :
    e ∈ edgesIn G Λ ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ Λ := by
  simp only [edgesIn, mem_filter, mem_edgesTouching_iff, Finset.mem_sym2_iff, and_assoc,
    and_congr_right_iff]
  intro _
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, h a (Sym2.mem_mk_left a b), Sym2.mem_mk_left a b⟩

/-- Membership in the edge boundary: an edge of `G` with an endpoint in `Λ` and an endpoint
outside `Λ`. (Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
@[simp] theorem mem_edgeBoundary_iff [DecidableEq V] [G.LocallyFinite]
    {Λ : Finset V} {e : Sym2 V} :
    e ∈ edgeBoundary G Λ ↔ e ∈ G.edgeSet ∧ (∃ x ∈ Λ, x ∈ e) ∧ ∃ x ∉ Λ, x ∈ e := by
  simp only [edgeBoundary, mem_sdiff, mem_edgesTouching_iff, mem_edgesIn_iff, not_and,
    not_forall]
  constructor
  · rintro ⟨⟨he, hx⟩, h⟩
    obtain ⟨y, hy, hyΛ⟩ := h he
    exact ⟨he, hx, y, hyΛ, hy⟩
  · rintro ⟨he, hx, y, hyΛ, hy⟩
    exact ⟨⟨he, hx⟩, fun _ => ⟨y, hy, hyΛ⟩⟩

/-- `ℰ_Λ ⊆ ℰ_Λ^b`: an edge with both endpoints in `Λ` has an endpoint in `Λ`.
(Friedli–Velenik 2017, §3.1.) [cite: FriedliVelenikSMLS2017, §3.1] -/
theorem edgesIn_subset_edgesTouching [DecidableEq V] [G.LocallyFinite]
    (Λ : Finset V) : edgesIn G Λ ⊆ edgesTouching G Λ :=
  Finset.filter_subset _ _

end Boundary

end C710.Percolation.LatticeModels

namespace C710.Percolation.LatticeModels

open Finset Filter Topology

variable {d : ℕ}

/-! ### Boxes -/

/-- The centred cube `box d L = {-L, …, L}^d ⊆ ℤ^d` of side length `2L+1`
(Friedli–Velenik 2017, §3.2.1, `B(n) = {-n,…,n}^d`, after eq. (3.3)). [cite: FriedliVelenikSMLS2017, §3.2.1 (the boxes B(n), after eq. (3.3))] -/
noncomputable def box (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(L : ℤ)) L

/-- Membership in `box d L`: every coordinate lies in `[-L, L]`. (Friedli–Velenik 2017, §3.2.) [cite: FriedliVelenikSMLS2017, §3.2] -/
@[simp] theorem mem_box {L : ℕ} {x : Site d} : x ∈ box d L ↔ ∀ i, -(L : ℤ) ≤ x i ∧ x i ≤ L := by
  simp [box, Fintype.mem_piFinset]

/-- `box d L` is Mathlib's order interval `Icc (-L) L` for the product order on `Fin d → ℤ`
(`Pi.Icc_eq`). (Friedli–Velenik 2017, §3.2.) [cite: FriedliVelenikSMLS2017, §3.2] -/
theorem box_eq_Icc (d L : ℕ) : box d L = Finset.Icc (-(L : Site d)) (L : Site d) := by
  rw [Pi.Icc_eq]; rfl

/-- `|box d L| = (2L+1)^d`. (Friedli–Velenik 2017, §3.2.) [cite: FriedliVelenikSMLS2017, §3.2] -/
theorem card_box (d L : ℕ) : #(box d L) = (2 * L + 1) ^ d := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

/-- Boxes are increasing in `L`. (Friedli–Velenik 2017, §3.2.) [cite: FriedliVelenikSMLS2017, §3.2] -/
theorem box_mono (d : ℕ) : Monotone (box d) := by
  intro L L' h x hx
  rw [mem_box] at hx ⊢
  intro i
  obtain ⟨h₁, h₂⟩ := hx i
  constructor <;> omega

/-- The origin belongs to every box. (Friedli–Velenik 2017, §3.2.) [cite: FriedliVelenikSMLS2017, §3.2] -/
theorem zero_mem_box (d L : ℕ) : (0 : Site d) ∈ box d L := by
  simp

/-- `box d L` is nonempty. (Friedli–Velenik 2017, §3.2.) [cite: FriedliVelenikSMLS2017, §3.2] -/
theorem box_nonempty (d L : ℕ) : (box d L).Nonempty := ⟨0, zero_mem_box d L⟩

end C710.Percolation.LatticeModels

namespace C710.Percolation

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

section Bond

variable {V : Type*}

/-- The event `{x ↔ y in S}` that `x` and `y` are joined by an open path using only vertices of
`S` (in particular `x, y ∈ S`). (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
def openConnIn (S : Set V) (x y : V) : Set (BondConfig V) :=
  {ω | ∃ (hx : x ∈ S) (hy : y ∈ S), ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- The one-arm event `{0 ↔ ∂B(n)}` on `ℤ^d`: the origin is joined inside the box `B(n)` by an
open path to some vertex of the inner vertex boundary of `B(n)`. (Grimmett 1999: the box `B(n)`,
§1.4 p. 13; the event `A_n = {0 ↔ ∂B(n)}`, §3.2 p. 61 and §5.2.)
[cite: GrimmettPercolation1999, §1.4 p. 13 (the box B(n)) and §3.2 p. 61 (the event A_n)] -/
def siteToBoundary (d n : ℕ) : Set (BondConfig (Site d)) :=
  {ω | ∃ y ∈ LatticeModels.innerBoundary (LatticeModels.zdGraph d) (LatticeModels.box d n), ω ∈ openConnIn (↑(LatticeModels.box d n)) 0 y}

/-- Below `p_c` there is a.s. no infinite cluster at `x`: `θ_x(p) = 0` for `p < p_c`.
(Grimmett 1999, §1.4, (1.8), p. 13: `p_c = sup {p : θ(p) = 0}`.) [cite: GrimmettPercolation1999, §1.4 (1.8) p. 13] -/
def theta_eq_zero_of_lt_criticalProb : Prop :=
  ∀ [Countable V] (G : SimpleGraph V) (x : V) (p : unitInterval) (_hp : (p : ℝ) < criticalProb G x),
    theta G x p = 0

/-- Proof of `theta_eq_zero_of_lt_criticalProb`: if `θ_x(p) > 0` then `p` lies in the set
whose infimum is `p_c`, so `p_c ≤ p`; and `θ ≥ 0` is a probability. No coupling is needed.
(Grimmett 1999, §1.4, immediate from the definition (1.8), p. 13.) [cite: GrimmettPercolation1999, §1.4 (1.8) p. 13] -/
theorem theta_eq_zero_of_lt_criticalProb_holds : theta_eq_zero_of_lt_criticalProb (V := V) := by
  intro _ G x p hp
  by_contra hne
  have hpos : 0 < theta G x p := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hle : criticalProb G x ≤ p := by
    refine csInf_le ⟨0, ?_⟩ (Or.inl ⟨p.2, by simpa using hpos⟩)
    rintro q (⟨hq, -⟩ | hq)
    · exact hq.1
    · rw [Set.mem_singleton_iff] at hq
      rw [hq]; exact zero_le_one
  exact absurd hp (not_lt.mpr hle)

end Bond

abbrev SiteConfig (V : Type*) := Set V

section Coupling

variable {V : Type*}

/-- The law of i.i.d. uniform `[0, 1]` labels `(U_e)_{e ∈ Sym2 V}`: the infinite product of
Lebesgue measure restricted to `[0, 1]`. (Grimmett 1999, §1.3, p. 11.) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
noncomputable def labelMeasure (V : Type*) : Measure (Sym2 V → ℝ) :=
  Measure.infinitePi fun _ : Sym2 V => (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- The configuration `η_p = {e ∈ E(G) | U_e ≤ p}` obtained from labels `U` at level `p`; it is
increasing in `p`, which couples all `P_p` monotonically. (Grimmett 1999, §1.3, p. 11.) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
def configOfLabels (p : ℝ) (U : Sym2 V → ℝ) (G : SimpleGraph V) : BondConfig V :=
  {e | e ∈ G.edgeSet ∧ U e ≤ p}

/-- `configOfLabels` is monotone in the level `p`. (Grimmett 1999, §1.3.) [cite: GrimmettPercolation1999, §1.3] -/
theorem configOfLabels_mono (U : Sym2 V → ℝ) (G : SimpleGraph V) :
    Monotone fun p => configOfLabels p U G :=
  fun _ _ hpq _ ⟨he, hU⟩ => ⟨he, hU.trans hpq⟩

/-- Under i.i.d. uniform labels, `η_p` has law `P_p`. (Grimmett 1999, §1.3, p. 11.) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
def map_configOfLabels : Prop :=
  ∀ [Countable V] (G : SimpleGraph V) (p : unitInterval),
    (labelMeasure V).map (configOfLabels (p : ℝ) · G) = bondPercolation G p

end Coupling

end C710.Percolation

namespace C710.Percolation

open MeasureTheory

variable {V : Type*}

section Coupling

open ProbabilityTheory
open scoped ENNReal

/-- Lebesgue measure restricted to `[0, 1]` is a probability measure (the law of one uniform
label `U_e`). (Grimmett 1999, §1.3, p. 11.) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
theorem isProbabilityMeasure_volume_restrict_unitInterval :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- `labelMeasure V` (i.i.d. uniform `[0, 1]` labels, an infinite product of copies of
`Leb|[0,1]`) is a probability measure. Stated as a theorem (this is a proofs-only file); use
`have := isProbabilityMeasure_labelMeasure V` to make it available to instance search.
(Grimmett 1999, §1.3, p. 11.) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
theorem isProbabilityMeasure_labelMeasure (V : Type*) :
    IsProbabilityMeasure (labelMeasure V) := by
  have := isProbabilityMeasure_volume_restrict_unitInterval
  unfold labelMeasure; infer_instance

/-- The one-label threshold map `t ↦ [e ∈ E(G) ∧ t ≤ p]` is measurable. (Grimmett 1999, §1.3,
p. 11, the indicator `η_p(e)`.) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
theorem measurable_edgeThreshold (G : SimpleGraph V) (p : ℝ) (e : Sym2 V) :
    Measurable fun t : ℝ => (e ∈ G.edgeSet ∧ t ≤ p) :=
  measurable_const.and (measurableSet_setOfPred.1 measurableSet_Iic)

/-- `U ↦ η_p(U) = configOfLabels p U G` is measurable (each coordinate event `{e ∈ η_p}` is the
cylinder `{U_e ≤ p}` or empty). (Grimmett 1999, §1.3, p. 11.) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
theorem measurable_configOfLabels (p : ℝ) (G : SimpleGraph V) :
    Measurable fun U : Sym2 V → ℝ => configOfLabels p U G :=
  measurable_set_iff.2 fun e => (measurable_edgeThreshold G p e).comp (measurable_pi_apply e)

/-- The law of one thresholded uniform label: for `p ∈ [0, 1]`, under `U_e ∼ U[0, 1]` the
indicator `[e ∈ E(G) ∧ U_e ≤ p]` has law `p δ_{(e ∈ E(G))} + (1 - p) δ_False`, i.e. Bernoulli(`p`)
on edges of `G` and `δ_False` on non-edges — exactly the one-edge factor of `setBer(E(G), p)`.
(Grimmett 1999, §1.3, p. 11: "`P(η_p(e) = 0) = 1 - p`, `P(η_p(e) = 1) = p`".) [cite: GrimmettPercolation1999, §1.3 p. 11] -/
theorem map_edgeThreshold_volume_restrict (G : SimpleGraph V) (p : unitInterval) (e : Sym2 V) :
    ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t : ℝ => (e ∈ G.edgeSet ∧ t ≤ (p : ℝ))) =
      unitInterval.toNNReal p • Measure.dirac (e ∈ G.edgeSet) +
        unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False := by
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply (measurable_edgeThreshold G p e) (measurableSet_singleton a),
    Measure.restrict_apply ((measurable_edgeThreshold G p e) (measurableSet_singleton a))]
  by_cases he : e ∈ G.edgeSet
  · have heT : (e ∈ G.edgeSet) = True := eq_true he
    rcases Classical.em a with ha | ha
    · obtain rfl : a = True := eq_true ha
      -- `{t ∈ [0,1] | t ≤ p} = [0, p]`, of Lebesgue measure `p`
      have hpre : (fun t : ℝ => (e ∈ G.edgeSet ∧ t ≤ (p : ℝ))) ⁻¹' {True} ∩ Set.Icc 0 1 =
          Set.Icc 0 (p : ℝ) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, he, true_and,
          eq_iff_iff, iff_true, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hp1⟩
      rw [hpre, Real.volume_Icc, sub_zero]
      simp [heT, ENNReal.ofReal_eq_coe_nnreal hp0]
      rfl
    · obtain rfl : a = False := eq_false ha
      -- `{t ∈ [0,1] | ¬ t ≤ p} = (p, 1]`, of Lebesgue measure `1 - p`
      have hpre : (fun t : ℝ => (e ∈ G.edgeSet ∧ t ≤ (p : ℝ))) ⁻¹' {False} ∩ Set.Icc 0 1 =
          Set.Ioc (p : ℝ) 1 := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, he, true_and,
          eq_iff_iff, iff_false, not_le, Set.mem_Icc, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, hp0.trans h1.le, h2⟩
      rw [hpre, Real.volume_Ioc]
      simp [heT, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 hp1)]
      rfl
  · have heF : (e ∈ G.edgeSet) = False := eq_false he
    rcases Classical.em a with ha | ha
    · obtain rfl : a = True := eq_true ha
      have hpre : (fun t : ℝ => (e ∈ G.edgeSet ∧ t ≤ (p : ℝ))) ⁻¹' {True} ∩ Set.Icc 0 1 = ∅ := by
        ext t; simp [he]
      rw [hpre]
      simp [heF]
    · obtain rfl : a = False := eq_false ha
      have hpre : (fun t : ℝ => (e ∈ G.edgeSet ∧ t ≤ (p : ℝ))) ⁻¹' {False} ∩ Set.Icc 0 1 =
          Set.Icc 0 1 := by
        ext t; simp [he]
      rw [hpre, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      simp only [heF, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton _), ENNReal.smul_def, smul_eq_mul, mul_one]
      rw [← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]

/-- **Proof of `map_configOfLabels`** (the monotone coupling has the right marginals): under
i.i.d. uniform labels, `η_p = {e ∈ E(G) | U_e ≤ p}` has law `P_p = bondPercolation G p`. Proof:
`η_p = setOf ∘ (U ↦ (e ↦ [e ∈ E(G) ∧ U_e ≤ p]))`; the push-forward of the product measure
`labelMeasure` under this coordinatewise map is the product of the one-coordinate push-forwards
(Mathlib's `Measure.infinitePi_map_pi`), and each factor is `p δ_{(e ∈ E(G))} + (1 - p) δ_False`
(`map_edgeThreshold_volume_restrict`), the factor of `setBer(E(G), p)`
(`ProbabilityTheory.setBernoulli_eq_map`). (Grimmett 1999, §1.3, p. 11, coupling around (1.4);
proof of Thm. (2.1), p. 33.) [cite: GrimmettPercolation1999, §1.3 p. 11 (coupling around (1.4))] -/
theorem map_configOfLabels_holds : map_configOfLabels (V := V) := by
  intro _ G p
  have := isProbabilityMeasure_volume_restrict_unitInterval
  have hf : (fun U : Sym2 V → ℝ => configOfLabels (p : ℝ) U G) =
      (fun q : Sym2 V → Prop => {e | q e}) ∘
        fun (U : Sym2 V → ℝ) (e : Sym2 V) => (e ∈ G.edgeSet ∧ U e ≤ (p : ℝ)) := rfl
  rw [bondPercolation, setBernoulli_eq_map, hf,
    ← Measure.map_map (g := fun q : Sym2 V → Prop => {e | q e})
      (f := fun (U : Sym2 V → ℝ) (e : Sym2 V) => (e ∈ G.edgeSet ∧ U e ≤ (p : ℝ)))
      measurable_setOfPred (Measurable.of_eval fun e =>
        (measurable_edgeThreshold G p e).comp (measurable_pi_apply e)),
    labelMeasure, Measure.infinitePi_map_pi _ (measurable_edgeThreshold G (p : ℝ))]
  congrm Measure.map _ (Measure.infinitePi fun e => ?_)
  exact map_edgeThreshold_volume_restrict G p e

end Coupling
end C710.Percolation

namespace C710.Percolation

open MeasureTheory ProbabilityTheory LatticeModels
open scoped ProbabilityTheory ENNReal

variable {V : Type*}

def bondPercolation_indep : Prop :=
  ∀ [Countable V] (G : SimpleGraph V) (p : unitInterval),
    iIndepSet (fun e : Sym2 V => {ω : BondConfig V | e ∈ ω}) (bondPercolation G p)

def perc_sharpness : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (p : unitInterval) (_hp : (p : ℝ) < criticalProb (zdGraph d) 0),
    ∃ c > 0, ∀ n : ℕ, (bondPercolation (zdGraph d) p).real (siteToBoundary d n) ≤
      Real.exp (-c * n)

/-! ### Proof of `bondPercolation_indep` (Grimmett 1999, §1.3, p. 10: `P_p = ∏_e μ_e`) -/

/-- The edge indicators `ω ↦ (e ∈ ω)`, `e : Sym2 V`, are mutually independent random variables
(values in `Prop`) under `P_p = bondPercolation G p`. Proof: `setBer(E(G), p)` is the image under
the measurable equivalence `setOf : (Sym2 V → Prop) ≃ Set (Sym2 V)` of the product measure
`Measure.infinitePi μ` of the one-edge laws `μ_e = p δ_{e ∈ E(G)} + (1 - p) δ_False`, so the
joint law of the indicators is `infinitePi μ` and each marginal is `μ_e`
(`Measure.infinitePi_map_eval`); conclude by Mathlib's
`iIndepFun_iff_map_fun_eq_infinitePi_map`. (Grimmett, *Percolation* (1999), §1.3, p. 10:
"we take product measure with density `p` on `(Ω, 𝓕)` ... `P_p = ∏_{e ∈ 𝔼^d} μ_e`".) [cite: GrimmettPercolation1999, §1.3 p. 10 (product measure)] -/
theorem bondPercolation_iIndepFun_mem [Countable V] (G : SimpleGraph V) (p : unitInterval) :
    iIndepFun (fun (e : Sym2 V) (ω : BondConfig V) => e ∈ ω) (bondPercolation G p) := by
  -- the one-edge laws `μ_e` (Bernoulli(`p`) on edges of `G`, `δ_False` on non-edges)
  set μ : Sym2 V → Measure Prop := fun i =>
    unitInterval.toNNReal p • Measure.dirac (i ∈ G.edgeSet) +
      unitInterval.toNNReal (unitInterval.symm p) • Measure.dirac False
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun e => measurable_set_mem e)]
  have hS : Measurable fun q : Sym2 V → Prop => {i | q i} := measurable_setOfPred
  -- joint law of the indicators: `setOf⁻¹ ∘ setOf = id`
  have h1 : (bondPercolation G p).map (fun (ω : BondConfig V) (e : Sym2 V) => e ∈ ω) =
      Measure.infinitePi μ := by
    rw [bondPercolation, setBernoulli_eq_map, Measure.map_map (by fun_prop) hS]
    exact Measure.map_id
  rw [h1]
  congrm Measure.infinitePi fun e => ?_
  -- marginal at `e`: `eval e ∘ setOf`, whose law is `μ e`
  rw [bondPercolation, setBernoulli_eq_map, Measure.map_map (measurable_set_mem e) hS]
  exact (Measure.infinitePi_map_eval μ e).symm

/-- Proof of the statement `bondPercolation_indep`: the events
`{e open} = {ω | e ∈ ω}`, `e : Sym2 V`, are mutually independent under `P_p` (Mathlib's
`iIndepSet`). From `bondPercolation_iIndepFun_mem` via Mathlib's `iIndep_comap_mem_iff`
(`iIndepSet f μ ↔ iIndep (fun i ↦ comap (· ∈ f i) ⊤) μ`, and `iIndepFun` of `Prop`-valued maps
is by definition `iIndep` of the comaps of `⊤ = MeasurableSpace Prop`). (Grimmett, *Percolation*
(1999), §1.3, p. 10, `P_p = ∏_e μ_e`.) [cite: GrimmettPercolation1999, §1.3 p. 10 (product measure)] -/
theorem bondPercolation_indep_holds : bondPercolation_indep (V := V) := by
  intro _ G p
  rw [← iIndep_comap_mem_iff]
  exact bondPercolation_iIndepFun_mem G p

end C710.Percolation

namespace C710.Percolation
variable {d : ℕ}

theorem exists_eq_of_mem_innerBoundary_box {n : ℕ} {x : Site d}
    (hx : x ∈ LatticeModels.innerBoundary (LatticeModels.zdGraph d) (LatticeModels.box d n)) : ∃ i, x i = n ∨ x i = -n := by
  rw [LatticeModels.mem_innerBoundary_iff] at hx
  obtain ⟨hx, y, hy, hxy⟩ := hx
  rw [LatticeModels.mem_box] at hx hy
  push Not at hy
  obtain ⟨j, hj⟩ := hy
  rw [LatticeModels.zdGraph_adj_iff] at hxy
  obtain ⟨i, h | h⟩ := hxy
  · have hyj : y j = x j + (Pi.single i (1 : ℤ) : Site d) j := by rw [h]; rfl
    refine ⟨j, ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · simp at hyj; have := hx j; omega
    · simp [hji] at hyj; have := hx j; omega
  · have hxj : x j = y j + (Pi.single i (1 : ℤ) : Site d) j := by rw [h]; rfl
    refine ⟨j, ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · simp at hxj; have := hx j; omega
    · simp [hji] at hxj; have := hx j; omega

end C710.Percolation
