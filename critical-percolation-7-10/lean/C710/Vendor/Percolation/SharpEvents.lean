module

/-
Copyright 2026 Anthropic, PBC. Apache-2.0. See LICENSE and NOTICE.
Selected and modified from tomhutchcroft/near-critical-diffusivity,
c820fea91a7482c1755de0ec94ecb9f59ccfcacc, Percolation/Literature/
PercolationEvents.lean,
Crossings.lean,
SiteMonotonicity.lean,
SitePaths.lean,
FiniteEnergy.lean,
SitePercolationMeasure.lean,
BondPercolationSymmetry.lean.
C710 adaptation for E01 (paper line 543). Uses the shared bond law,
local namespaces, trimmed dependencies and Lean 4.35.0-rc2.
-/
public import C710.Vendor.Percolation.SharpBase
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Logic.Relation

@[expose] public section


namespace C710.Percolation

variable {ι : Type*}

/-! ### Finite dependence -/

/-- The event `A ⊆ Set ι` is *determined by* the coordinates in `F ⊆ ι`: whether `ω ∈ A`
depends only on `ω ∩ F`. Defined via Mathlib's `DependsOn` for the indicator function
`χ : ι → Prop` of `ω`. (Grimmett 1999, §2.2, events "defined in terms of the states of
finitely many edges".) [cite: GrimmettPercolation1999, §2.2 (events defined in terms of finitely many edges)] -/
def DeterminedBy (A : Set (Set ι)) (F : Set ι) : Prop :=
  DependsOn (fun χ : ι → Prop => {i | χ i} ∈ A) F

/-- Set-theoretic form of `DeterminedBy`: configurations agreeing on `F` agree on `A`.
(Grimmett 1999, §2.2.) [cite: GrimmettPercolation1999, §2.2] -/
theorem determinedBy_iff (A : Set (Set ι)) (F : Set ι) :
    DeterminedBy A F ↔ ∀ ω ω' : Set ι, ω ∩ F = ω' ∩ F → (ω ∈ A ↔ ω' ∈ A) := by
  constructor
  · intro h ω ω' hF
    have key : ∀ i ∈ F, (i ∈ ω) = (i ∈ ω') := fun i hi =>
      propext ⟨fun hω => ((Set.ext_iff.1 hF i).1 ⟨hω, hi⟩).1,
        fun hω' => ((Set.ext_iff.1 hF i).2 ⟨hω', hi⟩).1⟩
    have := h (x := fun i => i ∈ ω) (y := fun i => i ∈ ω') key
    simpa using this
  · intro h χ χ' hF
    refine propext (h {i | χ i} {i | χ' i} ?_)
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hχ, hi⟩ => ⟨(hF i hi) ▸ hχ, hi⟩, fun ⟨hχ, hi⟩ => ⟨(hF i hi) ▸ hχ, hi⟩⟩

/-- `A` is a *local* (cylinder, finite-dimensional) event: it is determined by finitely many
coordinates. (Grimmett 1999, §2.2.) [cite: GrimmettPercolation1999, §2.2] -/
def IsLocalEvent (A : Set (Set ι)) : Prop :=
  ∃ F : Finset ι, DeterminedBy A (↑F : Set ι)

/-- A local event is measurable for the product σ-algebra on `Set ι`
(`Set.instMeasurableSpace`): it is a finite union of finite-dimensional cylinders.
(Grimmett 1999, §2.2.) [cite: GrimmettPercolation1999, §2.2] -/
def measurableSet_of_isLocalEvent : Prop :=
  ∀ {A : Set (Set ι)} (_hA : IsLocalEvent A),
    MeasurableSet A

/-! ### Pivotality -/

/-- The coordinate `i` is *pivotal* for the event `A` in the configuration `ω` if exactly one
of the two configurations `ω ∪ {i}`, `ω \ {i}` (which agree with `ω` off `i`) lies in `A`.
(Grimmett 1999, §2.4, before Thm. (2.25).) [cite: GrimmettPercolation1999, §2.4 (before Thm. (2.25))] -/
def IsPivotal (A : Set (Set ι)) (i : ι) (ω : Set ι) : Prop :=
  Xor (insert i ω ∈ A) (ω \ {i} ∈ A)

/-- The set of coordinates pivotal for `A` in `ω`. (Grimmett 1999, §2.4.) [cite: GrimmettPercolation1999, §2.4] -/
def pivotals (A : Set (Set ι)) (ω : Set ι) : Set ι := {i | IsPivotal A i ω}

/-- Membership in `pivotals`. (Grimmett 1999, §2.4.) [cite: GrimmettPercolation1999, §2.4] -/
@[simp] theorem mem_pivotals (A : Set (Set ι)) (ω : Set ι) (i : ι) :
    i ∈ pivotals A ω ↔ IsPivotal A i ω := Iff.rfl

/-! ### Disjoint occurrence -/

/-- The cylinder of configurations agreeing with `ω` on `K`: `[ω]_K = {ω' | ω'(i) = ω(i) for all i ∈
 K}`. (Grimmett 1999, §2.3.) [cite: GrimmettPercolation1999, §2.3]
-/
def localCylinder (K ω : Set ι) : Set (Set ι) := {ω' | ∀ i ∈ K, i ∈ ω' ↔ i ∈ ω}

/-- `ω` lies in its own cylinder. (Grimmett 1999, §2.3.) [cite: GrimmettPercolation1999, §2.3] -/
@[simp] theorem mem_localCylinder_self (K ω : Set ι) : ω ∈ localCylinder K ω :=
  fun _ _ => Iff.rfl

/-! ### Connection events are increasing -/

section Bond

variable {V : Type*}

/-- Adding open edges preserves open paths: `openGraph` is monotone.
(Grimmett 1999, §2.1.) [cite: GrimmettPercolation1999, §2.1] -/
theorem openGraph_mono : Monotone (openGraph (V := V)) :=
  fun _ _ h => SimpleGraph.fromEdgeSet_mono h

/-- The connection event `{x ↔ y}` is increasing. (Grimmett 1999, §2.1, examples of increasing
events.) [cite: GrimmettPercolation1999, §2.1 (examples of increasing events)] -/
theorem isUpperSet_openConn (x y : V) : IsUpperSet (openConn x y : Set (BondConfig V)) :=
  fun _ _ h hω => hω.mono (openGraph_mono h)

/-- The event `{|C(x)| = ∞}` is increasing. (Grimmett 1999, §2.1.) [cite: GrimmettPercolation1999, §2.1] -/
theorem isUpperSet_percolatesAt (x : V) : IsUpperSet (percolatesAt x : Set (BondConfig V)) :=
  fun _ _ h hω => Set.Infinite.mono (fun _ hy => SimpleGraph.Reachable.mono (openGraph_mono h) hy) hω

end Bond

/-! ### Local events are measurable (discharge of `measurableSet_of_isLocalEvent`) -/

section LocalMeasurable

/-- `DeterminedBy` is monotone in the index set: an event determined by `F` is determined by any
`F' ⊇ F`. (Grimmett 1999, §2.2.) [folklore] -/
theorem DeterminedBy.mono {A : Set (Set ι)} {F F' : Set ι} (h : DeterminedBy A F) (hF : F ⊆ F') :
    DeterminedBy A F' := by
  rw [determinedBy_iff] at h ⊢
  intro ω ω' hω
  refine h ω ω' ?_
  rw [← Set.inter_eq_self_of_subset_left hF, Set.inter_comm F F', ← Set.inter_assoc,
    ← Set.inter_assoc, hω]

/-- The intersection of two events determined by `K` is determined by `K`.
(Grimmett 1999, §2.2.) [folklore] -/
theorem DeterminedBy.inter {A B : Set (Set ι)} {K : Set ι} (hA : DeterminedBy A K)
    (hB : DeterminedBy B K) : DeterminedBy (A ∩ B) K := by
  rw [determinedBy_iff] at hA hB ⊢
  intro ω ω' h
  rw [Set.mem_inter_iff, Set.mem_inter_iff, hA ω ω' h, hB ω ω' h]

/-- The sure event is determined by any index set. [folklore] -/
theorem determinedBy_univ (K : Set ι) : DeterminedBy (Set.univ : Set (Set ι)) K := by
  rw [determinedBy_iff]; simp

/-- Cylinders `[ω]_K` over a countable index set `K` are measurable for the product σ-algebra
`Set.instMeasurableSpace` (countable intersections of the coordinate events `{i ∈ ω'}` or their
complements). (Grimmett 1999, §2.2.) [folklore] -/
theorem measurableSet_localCylinder {K : Set ι} (hK : K.Countable) (ω : Set ι) :
    MeasurableSet (localCylinder K ω) := by
  have : localCylinder K ω = ⋂ i ∈ K, {ω' : Set ι | i ∈ ω' ↔ i ∈ ω} := by
    ext ω'; simp [localCylinder]
  rw [this]
  refine MeasurableSet.biInter hK fun i _ => ?_
  by_cases hi : i ∈ ω
  · simpa [hi] using measurableSet_mem i
  · simpa [hi] using measurableSet_notMem i

open Classical in
/-- An event determined by the finite set `F` is the finite union of the cylinders `[T]_F` over
the `T ⊆ F` with `T ∈ A`. (Grimmett 1999, §2.2, "cylinder events".) [folklore] -/
theorem DeterminedBy.eq_biUnion_localCylinder {A : Set (Set ι)} {F : Finset ι}
    (h : DeterminedBy A (↑F : Set ι)) :
    A = ⋃ T ∈ F.powerset.filter (fun T : Finset ι => (↑T : Set ι) ∈ A),
      localCylinder (↑F : Set ι) (↑T : Set ι) := by
  rw [determinedBy_iff] at h
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, exists_prop]
  constructor
  · intro hω
    refine ⟨F.filter (· ∈ ω), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · refine (h _ ω ?_).2 hω
      ext i
      simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe]
      tauto
    · intro i hi
      simp [Finset.mem_coe.1 hi]
  · rintro ⟨T, ⟨-, hTA⟩, hω⟩
    refine (h ω ↑T ?_).2 hTA
    ext i
    simp only [Set.mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hiω, hiF⟩; exact ⟨(hω i hiF).1 hiω, hiF⟩
    · rintro ⟨hiT, hiF⟩; exact ⟨(hω i hiF).2 hiT, hiF⟩

/-- An event determined by a finite set of coordinates is measurable. (Grimmett 1999, §2.2.) [folklore] -/
theorem DeterminedBy.measurableSet_of_finset {A : Set (Set ι)} {F : Finset ι}
    (h : DeterminedBy A (↑F : Set ι)) : MeasurableSet A := by
  classical
  rw [h.eq_biUnion_localCylinder]
  exact Finset.measurableSet_biUnion _ fun T _ =>
    measurableSet_localCylinder (F.finite_toSet.countable) _

/-- Discharge of `measurableSet_of_isLocalEvent`: local (cylinder) events are measurable for the
product σ-algebra on `Set ι`, being finite unions of finite-dimensional cylinders.
(Grimmett 1999, §2.2.) [cite: GrimmettPercolation1999, §2.2] -/
theorem measurableSet_of_isLocalEvent_holds : measurableSet_of_isLocalEvent (ι := ι) := by
  intro A ⟨F, hF⟩
  exact hF.measurableSet_of_finset

end LocalMeasurable

end C710.Percolation

namespace C710.Percolation
variable {V : Type*}

theorem isUpperSet_openConnIn (S : Set V) (x y : V) :
    IsUpperSet (openConnIn S x y : Set (BondConfig V)) := by
  rintro ω ω' h ⟨hx, hy, hr⟩
  refine ⟨hx, hy, hr.mono ?_⟩
  exact SimpleGraph.comap_monotone _ (openGraph_mono h)

end C710.Percolation

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace C710.Percolation

variable {V : Type*}

/-! ### `DeterminedBy` under unions and intersections -/

/-- An arbitrary intersection of events determined by `K` is determined by `K`. [folklore] -/
theorem DeterminedBy.iInter {ι : Sort*} {A : ι → Set (Set V)} {K : Set V}
    (h : ∀ i, DeterminedBy (A i) K) : DeterminedBy (⋂ i, A i) K := by
  rw [determinedBy_iff]
  intro ω ω' hω
  simp only [Set.mem_iInter]
  exact forall_congr' fun i => (determinedBy_iff _ _).1 (h i) ω ω' hω

/-- An arbitrary union of events determined by `K` is determined by `K`. [folklore] -/
theorem DeterminedBy.iUnion {ι : Sort*} {A : ι → Set (Set V)} {K : Set V}
    (h : ∀ i, DeterminedBy (A i) K) : DeterminedBy (⋃ i, A i) K := by
  rw [determinedBy_iff]
  intro ω ω' hω
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => (determinedBy_iff _ _).1 (h i) ω ω' hω

/-- The complement of an event determined by `K` is determined by `K`. [folklore] -/
theorem DeterminedBy.compl {A : Set (Set V)} {K : Set V} (h : DeterminedBy A K) :
    DeterminedBy Aᶜ K := by
  rw [determinedBy_iff] at h ⊢
  intro ω ω' hω
  rw [Set.mem_compl_iff, Set.mem_compl_iff, h ω ω' hω]

/-- The event `{v open}` is determined by the site `v`. [folklore] -/
theorem determinedBy_mem (v : V) : DeterminedBy {ω : SiteConfig V | v ∈ ω} ({v} : Set V) := by
  rw [determinedBy_iff]
  intro ω ω' h
  have := Set.ext_iff.1 h v
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_true] at this
  exact this

end C710.Percolation

namespace C710.Percolation

variable {V : Type*} {G : SimpleGraph V}

/-- `PathIn G A u v`: `u ∈ A` and there is a chain `u = a₀ ∼ a₁ ∼ ⋯ ∼ a_k = v` of `G`-adjacent
vertices all lying in `A` (`k = 0` allowed). (Grimmett 1999, §1.6: paths of open vertices.)
[cite: GrimmettPercolation1999, §1.6] -/
def PathIn (G : SimpleGraph V) (A : Set V) (u v : V) : Prop :=
  u ∈ A ∧ Relation.ReflTransGen (fun a b => G.Adj a b ∧ b ∈ A) u v

namespace PathIn

variable {A A' : Set V} {u v w : V}

/-- The trivial path. [folklore] -/
theorem refl (hu : u ∈ A) : PathIn G A u u := ⟨hu, Relation.ReflTransGen.refl⟩

/-- The start of a path lies in the set. [folklore] -/
theorem left_mem (h : PathIn G A u v) : u ∈ A := h.1

/-- The end of a path lies in the set. [folklore] -/
theorem right_mem (h : PathIn G A u v) : v ∈ A := by
  obtain ⟨hu, h⟩ := h
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2

/-- Extending a path by one edge. [folklore] -/
theorem tail (h : PathIn G A u v) (hvw : G.Adj v w) (hw : w ∈ A) : PathIn G A u w :=
  ⟨h.1, h.2.tail ⟨hvw, hw⟩⟩

/-- A one-edge path. [folklore] -/
theorem of_adj (hu : u ∈ A) (hv : v ∈ A) (h : G.Adj u v) : PathIn G A u v :=
  (refl hu).tail h hv

/-- Concatenation of paths. [folklore] -/
theorem trans (h₁ : PathIn G A u v) (h₂ : PathIn G A v w) : PathIn G A u w :=
  ⟨h₁.1, h₁.2.trans h₂.2⟩

/-- Reversal of paths. [folklore] -/
theorem symm (h : PathIn G A u v) : PathIn G A v u := by
  obtain ⟨hu, h⟩ := h
  induction h with
  | refl => exact refl hu
  | @tail b c _ hbc ih =>
    exact (of_adj hbc.2 ih.left_mem hbc.1.symm).trans ih

/-- Paths inside a smaller set are paths inside a larger set. [folklore] -/
theorem mono (hAA' : A ⊆ A') (h : PathIn G A u v) : PathIn G A' u v := by
  obtain ⟨hu, h⟩ := h
  refine ⟨hAA' hu, ?_⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hbc.1, hAA' hbc.2⟩

/-- Paths in a subgraph are paths in the larger graph. [folklore] -/
theorem mono_graph {G' : SimpleGraph V} (hGG' : G ≤ G') (h : PathIn G A u v) : PathIn G' A u v := by
  obtain ⟨hu, h⟩ := h
  refine ⟨hu, ?_⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hGG' hbc.1, hbc.2⟩

/-- **First exit.** A path inside `A` from a vertex of `R` either stays inside `R`, or it contains
an edge `a ∼ b` with `a ∈ R`, `b ∈ A \ R` such that its initial segment up to `a` lies in
`R ∩ A`. [folklore] -/
theorem exit_or {R : Set V} (h : PathIn G A u v) (hu : u ∈ R) :
    PathIn G (R ∩ A) u v ∨
      ∃ a b, a ∈ R ∧ b ∉ R ∧ b ∈ A ∧ G.Adj a b ∧ PathIn G (R ∩ A) u a := by
  obtain ⟨huA, h⟩ := h
  induction h with
  | refl => exact Or.inl (refl ⟨hu, huA⟩)
  | @tail b c _ hbc ih =>
    rcases ih with ih | ih
    · by_cases hc : c ∈ R
      · exact Or.inl (ih.tail hbc.1 ⟨hc, hbc.2⟩)
      · exact Or.inr ⟨b, c, ih.right_mem.1, hc, hbc.2, hbc.1, ih⟩
    · exact Or.inr ih

/-- **First exit** of a path that does leave `R`. [folklore] -/
theorem exit {R : Set V} (h : PathIn G A u v) (hu : u ∈ R) (hv : v ∉ R) :
    ∃ a b, a ∈ R ∧ b ∉ R ∧ b ∈ A ∧ G.Adj a b ∧ PathIn G (R ∩ A) u a := by
  rcases h.exit_or hu with h' | h'
  · exact absurd h'.right_mem.1 hv
  · exact h'

/-- **Last visit.** A path inside `A` from a vertex of `C` either ends in `C`, or it contains an
edge `a ∼ b` with `a ∈ C ∩ A`, `b ∉ C`, followed by a path inside `A \ C` from `b` to the end
(Duminil-Copin–Tassion 2016, proof of Thm. 1.1: the last vertex of the path in the cluster).
[cite: DuminilCopinTassionCMP2016, Thm. 1.1 (proof, item 1)] -/
theorem last_exit_or {C : Set V} (h : PathIn G A u v) (hu : u ∈ C) :
    v ∈ C ∨ ∃ a b, a ∈ C ∧ a ∈ A ∧ b ∉ C ∧ G.Adj a b ∧ PathIn G (A \ C) b v := by
  obtain ⟨huA, h⟩ := h
  induction h with
  | refl => exact Or.inl hu
  | @tail b c hub hbc ih =>
    by_cases hc : c ∈ C
    · exact Or.inl hc
    · right
      by_cases hb : b ∈ C
      · have hb' : PathIn G A u b := ⟨huA, hub⟩
        exact ⟨b, c, hb, hb'.right_mem, hc, hbc.1, refl ⟨hbc.2, hc⟩⟩
      · rcases ih with ih | ⟨a, b', ha, haA, hb', hab', hp⟩
        · exact absurd ih hb
        · exact ⟨a, b', ha, haA, hb', hab', hp.tail hbc.1 ⟨hbc.2, hc⟩⟩

/-- **Last visit** for a path that ends outside `C`. [cite: DuminilCopinTassionCMP2016, Thm. 1.1 (proof, item 1)] -/
theorem last_exit {C : Set V} (h : PathIn G A u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a b, a ∈ C ∧ a ∈ A ∧ b ∉ C ∧ G.Adj a b ∧ PathIn G (A \ C) b v := by
  rcases h.last_exit_or hu with h' | h'
  · exact absurd h' hv
  · exact h'

end PathIn

end C710.Percolation

noncomputable section

namespace C710.Percolation

open MeasureTheory ProbabilityTheory Filter unitInterval
open scoped ENNReal Topology

variable {V : Type*}

/-! ## The σ-algebra of a set of edges -/

/-- The σ-algebra `σ(S)` on bond configurations generated by the states `1_{e ∈ ω}` of the edges
`e ∈ S` (Grimmett 1999, §2.2 / p. 168 (iv): "measurable on the σ-field generated by the set of
states of edges …"). [cite: GrimmettPercolation1999, §7.3 p. 168 (iv)] -/
@[reducible] def edgeSigma (S : Set (Sym2 V)) : MeasurableSpace (BondConfig V) :=
  ⨆ e ∈ S, MeasurableSpace.comap (fun ω : BondConfig V => e ∈ ω) ⊤

/-- The one-edge σ-algebra is coarser than the product σ-algebra. [folklore] -/
theorem comap_mem_le (e : Sym2 V) :
    MeasurableSpace.comap (fun ω : BondConfig V => e ∈ ω) ⊤ ≤
      (Set.instMeasurableSpace : MeasurableSpace (BondConfig V)) :=
  (measurable_set_mem e).comap_le

/-- Restriction to `S`, `ω ↦ ω ∩ S`, is measurable from `σ(S)` to the product σ-algebra
(stated as an inequality of σ-algebras). [folklore] -/
theorem comap_inter_le_edgeSigma (S : Set (Sym2 V)) :
    MeasurableSpace.comap (fun ω : BondConfig V => ω ∩ S) Set.instMeasurableSpace ≤
      edgeSigma S := by
  have hpi : (Set.instMeasurableSpace : MeasurableSpace (BondConfig V)) =
      ⨆ e : Sym2 V, MeasurableSpace.comap (fun ω : BondConfig V => e ∈ ω) ⊤ := rfl
  rw [hpi, MeasurableSpace.comap_iSup]
  refine iSup_le fun e => ?_
  rw [MeasurableSpace.comap_comp]
  by_cases he : e ∈ S
  · have : ((fun ω : BondConfig V => e ∈ ω) ∘ fun ω : BondConfig V => ω ∩ S) =
        fun ω => e ∈ ω := by
      funext ω
      exact propext ⟨fun h => h.1, fun h => ⟨h, he⟩⟩
    rw [this]
    exact le_iSup₂ (f := fun e (_ : e ∈ S) =>
      MeasurableSpace.comap (fun ω : BondConfig V => e ∈ ω) ⊤) e he
  · have : ((fun ω : BondConfig V => e ∈ ω) ∘ fun ω : BondConfig V => ω ∩ S) =
        fun _ => False := by
      funext ω
      exact propext ⟨fun h => he h.2, False.elim⟩
    rw [this, MeasurableSpace.comap_const]
    exact bot_le

/-- Restriction to `S`, `ω ↦ ω ∩ S`, is measurable from `σ(S)` to the product σ-algebra.
[folklore] -/
theorem measurable_inter_edgeSigma (S : Set (Sym2 V)) :
    @Measurable (BondConfig V) (BondConfig V) (edgeSigma S) Set.instMeasurableSpace
      fun ω => ω ∩ S := by
  rw [measurable_iff_comap_le]
  exact comap_inter_le_edgeSigma S

/-- **A measurable event determined by the edges in `S` is `σ(S)`-measurable.** (It is the
preimage of itself under the `σ(S)`-measurable restriction `ω ↦ ω ∩ S`.)
[cite: GrimmettPercolation1999, §7.3 p. 168 (iv)] -/
theorem DeterminedBy.measurableSet_edgeSigma {A : Set (BondConfig V)} {S : Set (Sym2 V)}
    (hA : DeterminedBy A S) (hAm : MeasurableSet A) : MeasurableSet[edgeSigma S] A := by
  have hAeq : A = (fun ω : BondConfig V => ω ∩ S) ⁻¹' A := by
    ext ω
    exact (determinedBy_iff A S).1 hA ω (ω ∩ S) (by rw [Set.inter_assoc, Set.inter_self])
  rw [hAeq]
  exact measurable_inter_edgeSigma S hAm

/-! ## Independence of disjoint sets of edges -/

/-- **Disjoint sets of edges generate independent σ-algebras under `P_p`** (product measure;
Grimmett 1999, §1.3 p. 10, §2.2). [cite: GrimmettPercolation1999, §1.3 p. 10 (product measure)] -/
theorem bondPercolation_indep_edgeSigma [Countable V] (G : SimpleGraph V) (p : unitInterval)
    {S T : Set (Sym2 V)} (hST : Disjoint S T) :
    Indep (edgeSigma S) (edgeSigma T) (bondPercolation G p) := by
  have h := bondPercolation_indep_holds G p
  rw [← iIndep_comap_mem_iff] at h
  exact indep_iSup_of_disjoint (fun e => comap_mem_le e) h hST

/-- **Events determined by disjoint sets of edges are independent**: `P_p(A ∩ B) = P_p(A) P_p(B)`
for measurable `A`, `B` determined by disjoint (possibly infinite) edge sets `S`, `T`
(Grimmett 1999, §2.2; §7.3 p. 167). [cite: GrimmettPercolation1999, §1.3 p. 10 (product measure)] -/
theorem bondPercolation_inter_of_disjoint [Countable V] (G : SimpleGraph V) (p : unitInterval)
    {S T : Set (Sym2 V)} (hST : Disjoint S T) {A B : Set (BondConfig V)} (hA : DeterminedBy A S)
    (hB : DeterminedBy B T) (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    bondPercolation G p (A ∩ B) = bondPercolation G p A * bondPercolation G p B :=
  (Indep_iff _ _ _).1 (bondPercolation_indep_edgeSigma G p hST) A B
    (hA.measurableSet_edgeSigma hAm) (hB.measurableSet_edgeSigma hBm)

/-- Real-valued form of `bondPercolation_inter_of_disjoint`. [cite: GrimmettPercolation1999, §1.3 p. 10 (product measure)] -/
theorem bondPercolation_real_inter_of_disjoint [Countable V] (G : SimpleGraph V) (p : unitInterval)
    {S T : Set (Sym2 V)} (hST : Disjoint S T) {A B : Set (BondConfig V)} (hA : DeterminedBy A S)
    (hB : DeterminedBy B T) (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    (bondPercolation G p).real (A ∩ B) =
      (bondPercolation G p).real A * (bondPercolation G p).real B := by
  simp only [measureReal_def]
  rw [bondPercolation_inter_of_disjoint G p hST hA hB hAm hBm, ENNReal.toReal_mul]

/-! ## Closed edges -/

/-- The event "every edge of `F` is closed" is determined by `F`. [folklore] -/
theorem determinedBy_forall_notMem (F : Finset (Sym2 V)) :
    DeterminedBy {ω : BondConfig V | ∀ e ∈ F, e ∉ ω} (↑F : Set (Sym2 V)) := by
  rw [determinedBy_iff]
  intro ω ω' h
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hω e he he'
    exact hω e he ((Set.ext_iff.1 h e).2 ⟨he', Finset.mem_coe.2 he⟩).1
  · intro hω' e he heω
    exact hω' e he ((Set.ext_iff.1 h e).1 ⟨heω, Finset.mem_coe.2 he⟩).1

/-- The event "every edge of the finite set `F` is closed" is measurable. [folklore] -/
theorem measurableSet_forall_notMem (F : Finset (Sym2 V)) :
    MeasurableSet {ω : BondConfig V | ∀ e ∈ F, e ∉ ω} := by
  have : {ω : BondConfig V | ∀ e ∈ F, e ∉ ω} = ⋂ e ∈ F, {ω | e ∉ ω} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.biInter F.countable_toSet fun e _ => measurableSet_notMem e

/-- **All edges of a finite set `F` are closed with probability at least `(1 - p)^{|F|}`**
(exactly `∏_{e ∈ F} (1 - p 1_{e ∈ E(G)})`; Grimmett 1999, §1.3, product measure).
[cite: GrimmettPercolation1999, §1.3 p. 10 (product measure)] -/
theorem le_bondPercolation_real_forall_notMem (G : SimpleGraph V) (p : unitInterval)
    (F : Finset (Sym2 V)) :
    (1 - (p : ℝ)) ^ F.card ≤ (bondPercolation G p).real {ω | ∀ e ∈ F, e ∉ ω} := by
  classical
  have hpre : (fun q : Sym2 V → Prop => {i | q i}) ⁻¹' {ω : BondConfig V | ∀ e ∈ F, e ∉ ω}
      = Set.pi (F : Set (Sym2 V)) (fun _ => {False}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff, eq_iff_iff, iff_false]
  rw [measureReal_def, bondPercolation, setBernoulli_apply', hpre,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), ENNReal.toReal_prod,
    ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.2 p.2.2) fun e _ => ?_
  have h1 : ((toNNReal (σ p) : ℝ≥0∞)) ≤ (toNNReal p • Measure.dirac (e ∈ G.edgeSet) +
      toNNReal (σ p) • Measure.dirac False : Measure Prop) {False} := by
    rw [Measure.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply,
      Measure.coe_nnreal_smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton False),
      mul_one]
    exact le_add_self
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rwa [ENNReal.coe_toReal, coe_toNNReal, coe_symm_eq] at h2

end C710.Percolation
end

noncomputable section

open MeasureTheory ProbabilityTheory Measure unitInterval
open scoped ENNReal

namespace C710.Percolation

variable {V : Type*}

section Relabel

variable {W : Type*}

/-- Relabelling of site configurations along a bijection `e : V ≃ W`, `ω ↦ e '' ω`, as a
measurable equivalence (each coordinate `w ∈ e '' ω ↔ e⁻¹ w ∈ ω` is measurable). Used for
the translation and reflection invariance of site percolation on `ℤ^d`. [cite: GrimmettPercolation1999, §1.6] -/
def SiteConfig.relabel (e : V ≃ W) : SiteConfig V ≃ᵐ SiteConfig W where
  toEquiv := Equiv.setCongr e
  measurable_toFun := by
    refine measurable_set_iff.2 fun w => ?_
    have : (fun ω : Set V => w ∈ Equiv.setCongr e ω) = fun ω => e.symm w ∈ ω := by
      ext ω
      change w ∈ e '' ω ↔ _
      rw [Equiv.image_eq_preimage_symm]; rfl
    rw [this]; exact measurable_set_mem _
  measurable_invFun := by
    refine measurable_set_iff.2 fun v => ?_
    have : (fun ω : Set W => v ∈ (Equiv.setCongr e).symm ω) = fun ω => e v ∈ ω := by
      ext ω
      change v ∈ e.symm '' ω ↔ _
      rw [Equiv.image_eq_preimage_symm]; rfl
    rw [this]; exact measurable_set_mem _

/-- `relabel e ω = e '' ω`. [cite: GrimmettPercolation1999, §1.6] -/
@[simp] theorem SiteConfig.relabel_apply (e : V ≃ W) (ω : SiteConfig V) :
    SiteConfig.relabel e ω = e '' ω := rfl

/-- `w ∈ relabel e ω ↔ e⁻¹ w ∈ ω`. [cite: GrimmettPercolation1999, §1.6] -/
theorem SiteConfig.mem_relabel_iff (e : V ≃ W) (ω : SiteConfig V) (w : W) :
    w ∈ SiteConfig.relabel e ω ↔ e.symm w ∈ ω := by
  rw [SiteConfig.relabel_apply, Equiv.image_eq_preimage_symm]; rfl

end Relabel

end C710.Percolation

end

namespace C710.Percolation

open MeasureTheory ProbabilityTheory unitInterval

noncomputable section

/-! ### Bijections acting on unordered pairs -/

section Sym2

variable {V W : Type*}

/-- The bijection of unordered pairs induced by a bijection of the underlying types,
`s(x, y) ↦ s(e x, e y)` (`Sym2.map e` with inverse `Sym2.map e.symm`). Mathlib only has the
embedding version `Function.Embedding.sym2Map`. [folklore] -/
def sym2Equiv (e : V ≃ W) : Sym2 V ≃ Sym2 W where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv z := by rw [Sym2.map_map, e.symm_comp_self]; exact congrFun Sym2.map_id z
  right_inv z := by rw [Sym2.map_map, e.self_comp_symm]; exact congrFun Sym2.map_id z

/-- `sym2Equiv e` acts as `Sym2.map e`. [folklore] -/
@[simp] theorem sym2Equiv_apply (e : V ≃ W) (z : Sym2 V) : sym2Equiv e z = Sym2.map e z := rfl

/-- The inverse of `sym2Equiv e` is `sym2Equiv e⁻¹`. [folklore] -/
@[simp] theorem sym2Equiv_symm (e : V ≃ W) : (sym2Equiv e).symm = sym2Equiv e.symm := rfl

/-- On a pair: `sym2Equiv e s(x, y) = s(e x, e y)`. [folklore] -/
theorem sym2Equiv_mk (e : V ≃ W) (x y : V) : sym2Equiv e s(x, y) = s(e x, e y) := rfl

/-- A graph isomorphism maps the edge set onto the edge set (Mathlib's
`SimpleGraph.Iso.map_mem_edgeSet_iff`, restated for `sym2Equiv`). [folklore] -/
theorem sym2Equiv_mem_edgeSet_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (z : Sym2 V) : sym2Equiv φ.toEquiv z ∈ G'.edgeSet ↔ z ∈ G.edgeSet := by
  induction z using Sym2.ind with
  | h x y => simp [φ.map_adj_iff]

end Sym2

/-! ### Relabelling bond configurations -/

section Relabel

variable {V W : Type*}

/-- Relabelling of bond configurations along a bijection of pairs `e2 : Sym2 V ≃ Sym2 W`,
`ω ↦ e2 '' ω`, as a measurable equivalence. Since `BondConfig V = Set (Sym2 V)` this is
literally `SiteConfig.relabel e2` (`SitePercolationMeasure.lean`); the abbreviation only fixes
the intended reading. (Grimmett 1999, §1.6.) [cite: GrimmettPercolation1999, §1.6] -/
abbrev BondConfig.relabel (e2 : Sym2 V ≃ Sym2 W) : BondConfig V ≃ᵐ BondConfig W :=
  SiteConfig.relabel e2

/-- `relabel e2 ω = e2 '' ω`. [folklore] -/
theorem BondConfig.relabel_apply (e2 : Sym2 V ≃ Sym2 W) (ω : BondConfig V) :
    BondConfig.relabel e2 ω = e2 '' ω := rfl

/-- `z ∈ relabel e2 ω ↔ e2⁻¹ z ∈ ω`. [folklore] -/
theorem BondConfig.mem_relabel_iff (e2 : Sym2 V ≃ Sym2 W) (ω : BondConfig V) (z : Sym2 W) :
    z ∈ BondConfig.relabel e2 ω ↔ e2.symm z ∈ ω :=
  SiteConfig.mem_relabel_iff e2 ω z

/-- **Reindexing a product Bernoulli measure.** If the bijection of pairs `e2` maps `E` onto `E'`
(`e2 z ∈ E' ↔ z ∈ E`), then the image of `setBer(E, p)` under `ω ↦ e2 '' ω` is `setBer(E', p)`:
the one-coordinate laws `p δ_{z ∈ E} + (1 - p) δ_⊥` are carried to each other and the product
measure is invariant under reindexing (`Measure.infinitePi_map_piCongrLeft`).
(Grimmett 1999, §1.6, invariance of the product measure `P_p`.) [cite: GrimmettPercolation1999, §1.6] -/
theorem setBernoulli_map_relabel (e2 : Sym2 V ≃ Sym2 W) {E : Set (Sym2 V)} {E' : Set (Sym2 W)}
    (hE : ∀ z, e2 z ∈ E' ↔ z ∈ E) (p : unitInterval) :
    (setBer(E, p)).map (BondConfig.relabel e2) = setBer(E', p) := by
  set ν' : Sym2 W → Measure Prop :=
    fun i => toNNReal p • Measure.dirac (i ∈ E') + toNNReal (σ p) • Measure.dirac False
  have hν : (fun z => ν' (e2 z)) = fun z : Sym2 V =>
      toNNReal p • Measure.dirac (z ∈ E) + toNNReal (σ p) • Measure.dirac False := by
    funext z
    simp only [ν', propext (hE z)]
  have hpi := Measure.infinitePi_map_piCongrLeft (X := fun _ : Sym2 W => Prop) ν' e2
  have hcoe : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Sym2 W => Prop) e2) =
      fun χ : Sym2 V → Prop => fun w => χ (e2.symm w) := by
    funext χ w
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  have hcomm : (BondConfig.relabel e2) ∘ (fun χ : Sym2 V → Prop => {v | χ v}) =
      (fun χ : Sym2 W → Prop => {w | χ w}) ∘ fun χ : Sym2 V → Prop => fun w => χ (e2.symm w) := by
    funext χ
    ext w
    simp
  simp only [setBernoulli_eq_map, bernoulliMeasure_def]
  rw [Measure.map_map (BondConfig.relabel e2).measurable measurable_setOfPred, hcomm,
    ← Measure.map_map measurable_setOfPred (by fun_prop), ← hν, ← hcoe, hpi]

/-- Applied form of `setBernoulli_map_relabel`: `setBer(E, p) {ω | e2 '' ω ∈ S} = setBer(E', p) S`
for every `S` (no measurability needed, `relabel e2` being a measurable equivalence). [cite: GrimmettPercolation1999, §1.6] -/
theorem setBernoulli_real_preimage_relabel (e2 : Sym2 V ≃ Sym2 W) {E : Set (Sym2 V)}
    {E' : Set (Sym2 W)} (hE : ∀ z, e2 z ∈ E' ↔ z ∈ E) (p : unitInterval)
    (S : Set (BondConfig W)) :
    (setBer(E, p)).real (BondConfig.relabel e2 ⁻¹' S) = (setBer(E', p)).real S := by
  rw [measureReal_def, measureReal_def, ← MeasurableEquiv.map_apply,
    setBernoulli_map_relabel e2 hE]

end Relabel

/-! ### Graph isomorphisms -/

section Iso

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- Applied form: `P_p^G {ω | φ '' ω ∈ S} = P_p^{G'}(S)` for every event `S`.
(Grimmett 1999, §1.6.) [cite: GrimmettPercolation1999, §1.6] -/
theorem bondPercolation_real_preimage_relabel_iso (φ : G ≃g G') (p : unitInterval)
    (S : Set (BondConfig W)) :
    (bondPercolation G p).real (BondConfig.relabel (sym2Equiv φ.toEquiv) ⁻¹' S) =
      (bondPercolation G' p).real S :=
  setBernoulli_real_preimage_relabel _ (sym2Equiv_mem_edgeSet_iff φ) p S

/-- The open graph of a relabelled configuration: `φ x ∼ φ y` is open in `φ '' ω` iff `x ∼ y` is
open in `ω` (i.e. `openGraph (φ '' ω) = (openGraph ω).map φ`). [folklore] -/
theorem openGraph_relabel_adj_iff (e : V ≃ W) (ω : BondConfig V) (x y : V) :
    (openGraph (BondConfig.relabel (sym2Equiv e) ω)).Adj (e x) (e y) ↔ (openGraph ω).Adj x y := by
  rw [openGraph_adj, openGraph_adj, BondConfig.mem_relabel_iff, sym2Equiv_symm, sym2Equiv_mk,
    e.symm_apply_apply, e.symm_apply_apply, e.injective.ne_iff]

end Iso

/-! ### Translations of `ℤ^d` -/

section Shift

variable {d : ℕ}

/-- Applied form of translation invariance: `P_p {ω | ω + v ∈ S} = P_p(S)` for every event `S`
of bond percolation on `ℤ^d`. (Grimmett 1999, §1.6.) [cite: GrimmettPercolation1999, §1.6] -/
theorem bondPercolation_real_preimage_shift (v : Site d) (p : unitInterval)
    (S : Set (BondConfig (Site d))) :
    (bondPercolation (LatticeModels.zdGraph d) p).real (BondConfig.relabel (sym2Equiv (LatticeModels.Site.shift v)) ⁻¹' S) =
      (bondPercolation (LatticeModels.zdGraph d) p).real S :=
  bondPercolation_real_preimage_relabel_iso (G := LatticeModels.zdGraph d) (G' := LatticeModels.zdGraph d)
    { toEquiv := LatticeModels.Site.shift v, map_rel_iff' := fun {a b} => LatticeModels.zdGraph_adj_shift_iff v a b } p S

end Shift

end

end C710.Percolation
