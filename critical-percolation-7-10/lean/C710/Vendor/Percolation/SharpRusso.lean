module

/-
Copyright 2026 Anthropic, PBC. Apache-2.0. See LICENSE and NOTICE.
Selected and modified from tomhutchcroft/near-critical-diffusivity,
c820fea91a7482c1755de0ec94ecb9f59ccfcacc, Percolation/Literature/
Inequalities.lean,
RussoFormula.lean,
SharpnessDCT.lean.
C710 adaptation for E01 (paper line 543). Uses the shared bond law,
local namespaces, trimmed dependencies and Lean 4.35.0-rc2.
-/
public import C710.Vendor.Percolation.SharpEvents
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


namespace C710.Percolation

open MeasureTheory LatticeModels

variable {V : Type*}

def russo_formula_sum : Prop :=
  ∀ (G : SimpleGraph V) {A : Set (BondConfig V)} (_hA : IsUpperSet A) (F : Finset (Sym2 V)) (_hF : DeterminedBy A (↑F : Set (Sym2 V))) (p : ℝ) (_hp : p ∈ Set.Ioo (0 : ℝ) 1),
    HasDerivAt (fun q : ℝ => (bondPercolation G (Set.projIcc 0 1 zero_le_one q)).real A)
      (∑ e ∈ F, (bondPercolation G (Set.projIcc 0 1 zero_le_one p)).real
        {ω | e ∈ G.edgeSet ∧ IsPivotal A e ω}) p

end C710.Percolation

namespace C710.Percolation

open MeasureTheory ProbabilityTheory LatticeModels unitInterval
open scoped ProbabilityTheory ENNReal

variable {ι : Type*}

namespace Russo

/-! #### Pivotality and finite dependence -/

/-- If `A` is determined by `K`, then whether `e` is pivotal for `A` is determined by
`K \ {e}` (Russo 1981, §4, proof of Lemma 3: "`δ_i A ∈ 𝒜_{Λ ∖ {i}}`").
[cite: RussoZW1981, §4 Lemma 3 (proof)] -/
theorem determinedBy_isPivotal {A : Set (Set ι)} {K : Finset ι} [DecidableEq ι]
    (hA : DeterminedBy A (↑K : Set ι)) (e : ι) :
    DeterminedBy {ω | IsPivotal A e ω} (↑(K.erase e) : Set ι) := by
  rw [determinedBy_iff] at hA ⊢
  intro ω ω' h
  have hi : ∀ i ∈ K, i ≠ e → (i ∈ ω ↔ i ∈ ω') := by
    intro i hiK hie
    have := Set.ext_iff.1 h i
    simp only [Set.mem_inter_iff, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe,
      Set.mem_singleton_iff] at this
    tauto
  have h1 : insert e ω ∩ ↑K = insert e ω' ∩ ↑K := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Finset.mem_coe]
    by_cases hie : i = e
    · simp [hie]
    · constructor
      · rintro ⟨hi', hiK⟩
        exact ⟨Or.inr (((hi i hiK hie).1 (hi'.resolve_left hie))), hiK⟩
      · rintro ⟨hi', hiK⟩
        exact ⟨Or.inr (((hi i hiK hie).2 (hi'.resolve_left hie))), hiK⟩
  have h2 : (ω \ {e}) ∩ ↑K = (ω' \ {e}) ∩ ↑K := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
    by_cases hie : i = e
    · simp [hie]
    · constructor
      · rintro ⟨⟨hi', -⟩, hiK⟩
        exact ⟨⟨(hi i hiK hie).1 hi', hie⟩, hiK⟩
      · rintro ⟨⟨hi', -⟩, hiK⟩
        exact ⟨⟨(hi i hiK hie).2 hi', hie⟩, hiK⟩
  simp only [Set.mem_ofPred_eq, IsPivotal]
  rw [hA _ _ h1, hA _ _ h2]

/-- A coordinate outside a determining set is never pivotal (so Russo's
`n(A) = Σ_{i ∈ Λ} χ_{δ_i A}`, eq. (4.1), counts all pivotal coordinates).
[cite: RussoZW1981, §4 (4.1)] -/
theorem mem_of_isPivotal {A : Set (Set ι)} {K : Finset ι}
    (hA : DeterminedBy A (↑K : Set ι)) {e : ι} {ω : Set ι} (he : IsPivotal A e ω) :
    e ∈ K := by
  by_contra heK
  rw [determinedBy_iff] at hA
  have h : insert e ω ∩ ↑K = (ω \ {e}) ∩ ↑K := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Finset.mem_coe]
    constructor
    · rintro ⟨rfl | hi, hiK⟩
      · exact absurd hiK heK
      · exact ⟨⟨hi, fun hie => heK (hie ▸ hiK)⟩, hiK⟩
    · rintro ⟨⟨hi, -⟩, hiK⟩
      exact ⟨Or.inr hi, hiK⟩
  have := hA _ _ h
  unfold IsPivotal at he
  rw [this] at he
  exact (xor_self _).mp he |>.elim

/-- For an increasing event `A` and `e ∉ S`, `e` is pivotal in `S` iff `S ∉ A` and
`insert e S ∈ A` (Russo 1981, §4, proof of Lemma 3: for positive `A`,
`A ∖ S_i A = E_i⁺ ∩ δ_i A`). [cite: RussoZW1981, §4 Lemma 3 (proof)] -/
theorem isPivotal_iff_of_notMem {A : Set (Set ι)} (hA : IsUpperSet A) {e : ι} {S : Set ι}
    (he : e ∉ S) : IsPivotal A e S ↔ insert e S ∈ A ∧ S ∉ A := by
  unfold IsPivotal
  rw [Set.sdiff_singleton_eq_self he]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact absurd (hA (Set.subset_insert e S) h1) h2
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, h2⟩

/-! #### Cylinder probabilities as polynomials -/

open Classical in
/-- The one-coordinate weight of the cylinder `[S]_K` at coordinate `i` under `setBer(u, q)`:
`q` or `1 - q` for coordinates in `u` according as `i ∈ S` or not, and `0` or `1` for
coordinates outside `u` (which are a.s. closed); the factors of Russo's product measure
`μ_x = ∏_i ν_{x_i}` on the diagonal. [cite: RussoZW1981, §4 Lemma 3 (proof)] -/
noncomputable def weight (u : Set ι) (S : Set ι) (i : ι) (q : ℝ) : ℝ :=
  if i ∈ S then (if i ∈ u then q else 0) else (if i ∈ u then 1 - q else 1)

open Classical in
/-- The `q`-derivative of `weight u S i q`: `±1` on coordinates of `u`, `0` elsewhere.
[folklore] -/
noncomputable def dweight (u : Set ι) (S : Set ι) (i : ι) : ℝ :=
  if i ∈ S then (if i ∈ u then 1 else 0) else (if i ∈ u then -1 else 0)

/-- `weight u S i` is affine with derivative `dweight u S i`. [folklore] -/
theorem hasDerivAt_weight (u S : Set ι) (i : ι) (q : ℝ) :
    HasDerivAt (weight u S i) (dweight u S i) q := by
  classical
  by_cases hS : i ∈ S <;> by_cases hu : i ∈ u
  · have h1 : weight u S i = fun q => q := by ext q; simp [weight, hS, hu]
    have h2 : dweight u S i = 1 := by simp [dweight, hS, hu]
    rw [h1, h2]; exact hasDerivAt_id' q
  · have h1 : weight u S i = fun _ => 0 := by ext q; simp [weight, hS, hu]
    have h2 : dweight u S i = 0 := by simp [dweight, hS, hu]
    rw [h1, h2]; exact hasDerivAt_const q (0 : ℝ)
  · have h1 : weight u S i = fun q => 1 - q := by ext q; simp [weight, hS, hu]
    have h2 : dweight u S i = -1 := by simp [dweight, hS, hu]
    rw [h1, h2]; exact HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' q)
  · have h1 : weight u S i = fun _ => 1 := by ext q; simp [weight, hS, hu]
    have h2 : dweight u S i = 0 := by simp [dweight, hS, hu]
    rw [h1, h2]; exact hasDerivAt_const q (1 : ℝ)

/-- Off the coordinate `e`, the weights of `S` and `insert e S` agree. [folklore] -/
theorem weight_insert_of_ne (u S : Set ι) {e i : ι} (h : i ≠ e) (q : ℝ) :
    weight u (insert e S) i q = weight u S i q := by
  classical
  simp [weight, Set.mem_insert_iff, h]

/-- The probability of the cylinder `[S]_K` (`K` finite) under `setBer(u, p)` is the product of
the one-coordinate weights (finite-dimensional marginal of the product measure;
`Measure.infinitePi_pi`). (Grimmett 1999, §2.2; Russo 1981, §4, `μ_x = ∏ ν_{x_i}`.)
[cite: RussoZW1981, §4 Lemma 3 (proof)] -/
theorem setBernoulli_real_localCylinder (u : Set ι) (p : unitInterval) (K : Finset ι)
    (S : Set ι) :
    (setBer(u, p)).real (localCylinder (↑K) S) = ∏ i ∈ K, weight u S i p := by
  classical
  rw [measureReal_def, setBernoulli_apply']
  have hpre : (fun χ : ι → Prop => {i | χ i}) ⁻¹' localCylinder (↑K : Set ι) S
      = Set.pi (↑K) (fun i => {x : Prop | x ↔ i ∈ S}) := by
    ext χ; simp [localCylinder, Set.mem_pi]
  rw [hpre, Measure.infinitePi_pi _ (fun i _ => MeasurableSpace.measurableSet_top),
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [bernoulliMeasure_def, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply, weight]
  by_cases hS : i ∈ S <;> by_cases hu : i ∈ u <;>
    simp [hS, hu, Set.indicator, ENNReal.smul_def, ← ENNReal.coe_add]

open Classical in
/-- The polynomial `q ↦ Σ_{S ⊆ K, S ∈ B} ∏_{i ∈ K} weight u S i q`, which computes
`setBer(u, q)(B)` for an event `B` determined by the finite set `K` (Russo 1981, proof of
Prop. 1: such probabilities are "a continuous function of `x` (namely a polynomial)").
[cite: RussoZW1981, §4 Lemma 3 (proof)] -/
noncomputable def cylPoly (u : Set ι) (K : Finset ι) (B : Set (Set ι)) : ℝ → ℝ :=
  fun q => ∑ S ∈ K.powerset, if (↑S : Set ι) ∈ B then ∏ i ∈ K, weight u ↑S i q else 0

/-- Distinct subsets of `K` define disjoint `K`-cylinders. [folklore] -/
theorem disjoint_localCylinder {K S T : Finset ι} (hS : S ⊆ K) (hT : T ⊆ K) (hST : S ≠ T) :
    Disjoint (localCylinder (↑K : Set ι) ↑S) (localCylinder (↑K : Set ι) ↑T) := by
  rw [Set.disjoint_left]
  intro ω hωS hωT
  apply hST
  ext i
  constructor
  · intro hi
    exact Finset.mem_coe.1 ((hωT i (hS hi)).1 ((hωS i (hS hi)).2 (Finset.mem_coe.2 hi)))
  · intro hi
    exact Finset.mem_coe.1 ((hωS i (hT hi)).1 ((hωT i (hT hi)).2 (Finset.mem_coe.2 hi)))

/-- For an event `B` determined by the finite set `K`, `setBer(u, p)(B) = cylPoly u K B p`
(sum of the cylinder probabilities over the cylinders composing `B`).
[cite: RussoZW1981, §4 Lemma 3 (proof)] -/
theorem measureReal_eq_cylPoly {B : Set (Set ι)} {K : Finset ι}
    (hB : DeterminedBy B (↑K : Set ι)) (u : Set ι) (p : unitInterval) :
    (setBer(u, p)).real B = cylPoly u K B p := by
  classical
  conv_lhs => rw [hB.eq_biUnion_localCylinder]
  rw [measureReal_biUnion_finset]
  · simp only [cylPoly]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · exact setBernoulli_real_localCylinder u p K ↑S
    · rfl
  · intro S hS T hT hST
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset] at hS hT
    exact disjoint_localCylinder hS.1 hT.1 hST
  · intro S _
    exact measurableSet_localCylinder K.finite_toSet.countable _

open Classical in
/-- The derivative of `cylPoly`, computed by the product rule and with the two sums exchanged
(the one-variable form of Russo's `Σ_i ∂/∂x_i` on the diagonal).
[cite: RussoZW1981, §4 Lemma 3 (proof)] -/
theorem hasDerivAt_cylPoly [DecidableEq ι] (u : Set ι) (K : Finset ι) (B : Set (Set ι))
    (q : ℝ) :
    HasDerivAt (cylPoly u K B)
      (∑ e ∈ K, ∑ S ∈ K.powerset, if (↑S : Set ι) ∈ B then
        (∏ j ∈ K.erase e, weight u ↑S j q) * dweight u ↑S e else 0) q := by
  classical
  rw [Finset.sum_comm]
  unfold cylPoly
  refine HasDerivAt.fun_sum fun S _ => ?_
  split_ifs with hSB
  · have := HasDerivAt.fun_finsetProd (u := K) (x := q)
      (fun i _ => hasDerivAt_weight u (↑S : Set ι) i q)
    simpa [smul_eq_mul] using this
  · simpa using hasDerivAt_const q (0 : ℝ)

open Classical in
/-- The pairing `S ↔ insert e S`: for an increasing event `A` determined by `K` and `e ∈ K`,
the `e`-th partial derivative of `cylPoly` is the probability that `e ∈ u` is pivotal —
Russo's `∂/∂x_i μ_x(A) = μ_x(δ_i A)` (1981, §4, proof of Lemma 3), with the convention that
coordinates outside `u` (a.s. closed, weight independent of `q`) contribute `0`.
[cite: RussoZW1981, §4 Lemma 3 (proof)] -/
theorem sum_dweight_eq_measureReal_pivotal [DecidableEq ι] {A : Set (Set ι)}
    (hA : IsUpperSet A) {K : Finset ι} (hK : DeterminedBy A (↑K : Set ι)) (u : Set ι)
    (p : unitInterval) {e : ι} (he : e ∈ K) :
    (∑ S ∈ K.powerset, if (↑S : Set ι) ∈ A then
        (∏ j ∈ K.erase e, weight u ↑S j p) * dweight u ↑S e else 0) =
      (setBer(u, p)).real {ω | e ∈ u ∧ IsPivotal A e ω} := by
  classical
  by_cases heu : e ∈ u
  swap
  · have h0 : ∀ S : Finset ι, dweight u (↑S : Set ι) e = 0 := by
      intro S; unfold dweight; simp [heu]
    simp [h0, heu]
  have hev : {ω | e ∈ u ∧ IsPivotal A e ω} = {ω | IsPivotal A e ω} := by
    ext ω; simp [heu]
  rw [hev, measureReal_eq_cylPoly (determinedBy_isPivotal hK e) u p]
  simp only [cylPoly]
  have hpow : K.powerset = (K.erase e).powerset ∪ (K.erase e).powerset.image (insert e) := by
    rw [← Finset.powerset_insert, Finset.insert_erase he]
  have hdisj : Disjoint (K.erase e).powerset ((K.erase e).powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
    have := Finset.mem_powerset.1 hS (Finset.mem_insert_self e T)
    simp at this
  have hinj : Set.InjOn (insert e) (↑(K.erase e).powerset : Set (Finset ι)) := by
    intro S hS T hT hST
    have heS : e ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
    have heT : e ∉ T := fun h => by simpa using Finset.mem_powerset.1 hT h
    rw [← Finset.erase_insert heS, ← Finset.erase_insert heT, hST]
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have heS : e ∉ S := fun h => by simpa using Finset.mem_powerset.1 hS h
  have heS' : e ∉ (↑S : Set ι) := by simpa using heS
  have hdS : dweight u (↑S : Set ι) e = -1 := by simp [dweight, heS', heu]
  have hdiS : dweight u (↑(insert e S) : Set ι) e = 1 := by simp [dweight, heu]
  have hwi : ∏ j ∈ K.erase e, weight u (↑(insert e S) : Set ι) j p =
      ∏ j ∈ K.erase e, weight u (↑S : Set ι) j p := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.coe_insert]
    exact weight_insert_of_ne u _ (Finset.ne_of_mem_erase hj) _
  rw [hdS, hdiS, hwi, Set.mem_ofPred_eq, isPivotal_iff_of_notMem hA heS', Finset.coe_insert]
  by_cases hSA : (↑S : Set ι) ∈ A
  · have hiA : insert e (↑S : Set ι) ∈ A := hA (Set.subset_insert e _) hSA
    simp [hSA, hiA]
  · by_cases hiA : insert e (↑S : Set ι) ∈ A
    · simp [hSA, hiA]
    · simp [hSA, hiA]

end Russo

/-! #### Conclusion -/

variable {V : Type*}

/-- Proof of `russo_formula_sum` (Russo, *Z. Wahrsch. verw. Gebiete* 56 (1981), §4,
Lemma 3, eq. (4.2), p. 234; Grimmett, *Percolation* (1999), Thm. 2.25). Proof: for `A`
determined by the finite set `F`, `P_q(A)` is the polynomial `cylPoly E(G) F A q` on `(0, 1)`
(sum over the `F`-cylinders composing `A`); differentiate by the product rule and pair the
cylinders `S ↔ S ∪ {e}` coordinate by coordinate, as in Russo's proof via `∂/∂x_i μ_x(A) =
μ_x(δ_i A)`. [cite: RussoZW1981, §4 Lemma 3 (4.2)] -/
theorem russo_formula_sum_holds : russo_formula_sum (V := V) := by
  intro G A hA F hF p hp
  classical
  have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have heq : Russo.cylPoly G.edgeSet F A =ᶠ[nhds p]
      (fun q : ℝ => (bondPercolation G (Set.projIcc 0 1 zero_le_one q)).real A) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    rw [Set.projIcc_of_mem _ ⟨hq.1.le, hq.2.le⟩, bondPercolation]
    exact (Russo.measureReal_eq_cylPoly hF G.edgeSet ⟨q, hq.1.le, hq.2.le⟩).symm
  refine ((Russo.hasDerivAt_cylPoly G.edgeSet F A p).congr_deriv ?_).congr_of_eventuallyEq
    heq.symm
  rw [Set.projIcc_of_mem _ hpI]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [bondPercolation]
  exact Russo.sum_dweight_eq_measureReal_pivotal hA hF G.edgeSet ⟨p, hpI⟩ he

end C710.Percolation

namespace C710.Percolation

open MeasureTheory LatticeModels
open scoped ProbabilityTheory

variable {d : ℕ}

namespace DCT16

/-- `φ_p(S) := p · Σ_{x ∈ S} Σ_{y ∉ S, {x,y} ∈ E} P_p[0 ⟷ x in S]`, the expected number of open
edges of the edge boundary of `S` whose inner endpoint is joined to `0` inside `S`
(Duminil-Copin–Tassion 2016, §1, display defining `φ_p(S)`; CMP 343 (2016), §1.2 "Nearest-neighbor percolation").
Defined for every finite `S ⊆ ℤ^d` (the note only uses `S ∋ 0`).
[cite: DuminilCopinTassionEM2016, §1 (definition of φ_p(S))] -/
noncomputable def phi (p : unitInterval) (S : Finset (Site d)) : ℝ :=
  p * ∑ x ∈ S, ∑ y ∈ (zdGraph d).neighborFinset x with y ∉ S,
    (bondPercolation (zdGraph d) p).real (openConnIn (↑S : Set (Site d)) 0 x)

/-- `φ_p(S)` unfolded. [cite: DuminilCopinTassionEM2016, §1 (definition of φ_p(S))] -/
theorem phi_def (p : unitInterval) (S : Finset (Site d)) :
    phi p S = p * ∑ x ∈ S, ∑ y ∈ (zdGraph d).neighborFinset x with y ∉ S,
      (bondPercolation (zdGraph d) p).real (openConnIn (↑S : Set (Site d)) 0 x) := rfl

/-- `φ_p(S) ≥ 0`. [folklore] -/
theorem phi_nonneg (p : unitInterval) (S : Finset (Site d)) : 0 ≤ phi p S :=
  mul_nonneg p.2.1 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg)

/-- `φ_0(S) = 0`. [folklore] -/
@[simp] theorem phi_zero (S : Finset (Site d)) : phi 0 S = 0 := by
  simp [phi]

/-- The finite collection `{S | 0 ∈ S ⊆ Λ_n}` indexing the infimum in Lemma 2.1 of
Duminil-Copin–Tassion 2016. [cite: DuminilCopinTassionEM2016, Lemma 2.1] -/
noncomputable def originSets (d n : ℕ) : Finset (Finset (Site d)) :=
  (box d n).powerset.filter fun S => (0 : Site d) ∈ S

/-- Membership in `originSets`. [cite: DuminilCopinTassionEM2016, Lemma 2.1] -/
theorem mem_originSets {n : ℕ} {S : Finset (Site d)} :
    S ∈ originSets d n ↔ S ⊆ box d n ∧ (0 : Site d) ∈ S := by
  simp [originSets]

/-- `{0} ∈ originSets d n`, so the family is nonempty. [folklore] -/
theorem originSets_nonempty (d n : ℕ) : (originSets d n).Nonempty :=
  ⟨{0}, mem_originSets.2 ⟨by simp, by simp⟩⟩

/-- [cite: DuminilCopinTassionEM2016, Lemma 2.1] -/
noncomputable def thetaN (d n : ℕ) (q : ℝ) : ℝ :=
  (bondPercolation (zdGraph d) (Set.projIcc 0 1 zero_le_one q)).real (siteToBoundary d n)

/-- `θ_n` at a genuine parameter `p ∈ [0, 1]`. [folklore] -/
theorem thetaN_coe (d n : ℕ) (p : unitInterval) :
    thetaN d n p = (bondPercolation (zdGraph d) p).real (siteToBoundary d n) := by
  rw [thetaN, Set.projIcc_val]

/-! ### Objects of the proof

The events and random sets manipulated in §2 of Duminil-Copin–Tassion 2016, defined here (with
their informal meaning and locator) so that the proof files `SharpnessDCTProofs.lean` /
`BernoulliPercolationProofs.lean` are pure proofs. All connection events are phrased through
`openConnIn S x y = {x ⟷ y in S}`; the set of pairs inside a set `S` of sites (the
coordinates an event "inside `S`" depends on) is Mathlib's `Set.sym2 S`. -/

section Objects

/-- The translated one-arm event `{v ⟷ v + ∂Λ_n in v + Λ_n}`: some `a` with `a - v ∈ ∂Λ_n` is
joined to `v` inside `v + Λ_n`. For `v = 0` this is `siteToBoundary d n`. (Duminil-Copin–Tassion
2016, §2.1: "since `y ∈ Λ_L`, one can bound `P_p[y ⟷ ∂Λ_{kL}]` by `P_p[0 ⟷ ∂Λ_{(k-1)L}]`", i.e.
translation invariance applied to this event.) [cite: DuminilCopinTassionEM2016, §2.1] -/
def armEvent (v : Site d) (n : ℕ) : Set (BondConfig (Site d)) :=
  {ω | ∃ a, a - v ∈ innerBoundary (zdGraph d) (box d n) ∧
    ω ∈ openConnIn {z : Site d | z - v ∈ box d n} v a}

/-- `𝒞(ω) = {z ∈ S : 0 ⟷ z in S}`, the cluster of the origin in the configuration restricted to
`S` (Duminil-Copin–Tassion 2016, §2.1). It is a subset of `S`. [cite: DuminilCopinTassionEM2016, §2.1] -/
def clusterSet (S : Finset (Site d)) (ω : BondConfig (Site d)) : Set (Site d) :=
  {z | ω ∈ openConnIn (↑S : Set (Site d)) 0 z}

/-- The event `{𝒞 = C}` (Duminil-Copin–Tassion 2016, §2.1, "decomposition with respect to
possible values of `𝒞`"). [cite: DuminilCopinTassionEM2016, §2.1] -/
def clusterEvent (S C : Finset (Site d)) : Set (BondConfig (Site d)) :=
  {ω | clusterSet S ω = ↑C}

/-- The pairs inside `S` with at least one member in `C`: the pairs whose states determine the
event `{𝒞 = C}` (Duminil-Copin–Tassion 2016, §2.1, "the three events depend on different sets of
edges"). [cite: DuminilCopinTassionEM2016, §2.1] -/
def clusterPairs (S C : Finset (Site d)) : Finset (Sym2 (Site d)) := S.sym2 \ (S \ C).sym2

/-- The event `{y ⟷ ∂Λ_N in Λ_N ∖ C}` (Duminil-Copin–Tassion 2016, §2.1: `y ⟷ ∂Λ_{kL}` off `𝒞`;
an open path off `𝒞` to `∂Λ_N`, stopped at its first visit to `∂Λ_N`, lies in `Λ_N ∖ 𝒞`).
[cite: DuminilCopinTassionEM2016, §2.1] -/
def exitEvent (N : ℕ) (C : Finset (Site d)) (y : Site d) : Set (BondConfig (Site d)) :=
  {ω | ∃ z, z ∈ innerBoundary (zdGraph d) (box d N) ∧
    ω ∈ openConnIn ((↑(box d N) : Set (Site d)) \ ↑C) y z}

/-- `z ⟷ ∂Λ_n` (inside `Λ_n`): `z` is joined inside `Λ_n` by an open path to a site of `∂Λ_n`; for
`z = 0` this is literally `siteToBoundary d n` (Duminil-Copin–Tassion 2016, proof of Lemma 2.1).
[cite: DuminilCopinTassionEM2016, §2.2 (proof of Lemma 2.1)] -/
def BdryConn (n : ℕ) (ω : BondConfig (Site d)) (z : Site d) : Prop :=
  ∃ w ∈ innerBoundary (zdGraph d) (box d n), ω ∈ openConnIn (↑(box d n) : Set (Site d)) z w

/-- `{0 ⟷ ∂Λ_n} = siteToBoundary d n` is `BdryConn n · 0`. [folklore] -/
theorem mem_siteToBoundary_iff_bdryConn {n : ℕ} {ω : BondConfig (Site d)} :
    ω ∈ siteToBoundary d n ↔ BdryConn n ω 0 := Iff.rfl

open Classical in
/-- `𝒮(ω) := {z ∈ Λ_n : z ⟷̸ ∂Λ_n}` (Duminil-Copin–Tassion 2016, proof of Lemma 2.1: "the boundary
of `𝒮` corresponds to the outmost blocking surface"). [cite: DuminilCopinTassionEM2016, §2.2 (proof of Lemma 2.1)] -/
noncomputable def blockSet (n : ℕ) (ω : BondConfig (Site d)) : Finset (Site d) :=
  (box d n).filter fun z => ¬BdryConn n ω z

open Classical in
/-- Membership in `𝒮(ω)`. [cite: DuminilCopinTassionEM2016, §2.2 (proof of Lemma 2.1)] -/
theorem mem_blockSet_iff {n : ℕ} {ω : BondConfig (Site d)} {z : Site d} :
    z ∈ blockSet n ω ↔ z ∈ box d n ∧ ¬BdryConn n ω z := by
  unfold blockSet
  rw [Finset.mem_filter]

/-- The event `{𝒮 = S}` (Duminil-Copin–Tassion 2016, proof of Lemma 2.1, "by summing over the
possible values for `𝒮`"). [cite: DuminilCopinTassionEM2016, §2.2 (proof of Lemma 2.1)] -/
def blockEvent (n : ℕ) (S : Finset (Site d)) : Set (BondConfig (Site d)) := {ω | blockSet n ω = S}

end Objects

end DCT16

/-! ### The steps of the proof, as statements -/

/-- **Monotonicity of `φ_p(S)` in `p`** (used implicitly in the first sentence of §2.1 of
Duminil-Copin–Tassion 2016, "by definition, one can fix a finite set `S` containing the origin such
that `φ_p(S) < 1`" for `p < p̃_c`): `p ≤ q ⟹ φ_p(S) ≤ φ_q(S)`, since `{0 ⟷ x in S}` is increasing
and `P_p(A) ≤ P_q(A)` for increasing events (Grimmett, *Percolation* (1999), Thm. 2.1).
[cite: DuminilCopinTassionEM2016, §2.1] [cite: GrimmettPercolation1999, Thm. 2.1] -/
def DCT16_phi_mono : Prop :=
  ∀ {d : ℕ} (S : Finset (Site d)) {p q : unitInterval}, p ≤ q → DCT16.phi p S ≤ DCT16.phi q S

/-- **Duminil-Copin–Tassion 2016, §2.1 (proof of item 1 of Thm. 1.1).** If some finite `S ∋ 0`
has `φ_p(S) < 1` (and `p < 1`, automatic in the note where `p < p̃_c ≤ 1`), then there is
`c = c(p) > 0` with `P_p[0 ⟷ ∂Λ_n] ≤ e^{-cn}` for all `n` (the note states `n ≥ 1`; `n = 0` is
trivial). Printed proof: with `S ⊆ Λ_{L-1}`, an exploration of the cluster of `0` in `S` and
independence give `P_p[0 ⟷ ∂Λ_{kL}] ≤ φ_p(S) P_p[0 ⟷ ∂Λ_{(k-1)L}]`, whence `≤ φ_p(S)^{k-1}` by
induction. [cite: DuminilCopinTassionEM2016, §2.1] -/
def DCT16_expDecay_of_phi_lt_one : Prop :=
  ∀ {d : ℕ} (p : unitInterval) (S : Finset (Site d)), (0 : Site d) ∈ S → DCT16.phi p S < 1 →
    (p : ℝ) < 1 →
      ∃ c > 0, ∀ n : ℕ, (bondPercolation (zdGraph d) p).real (siteToBoundary d n) ≤
        Real.exp (-c * n)

/-- **Duminil-Copin–Tassion 2016, Lemma 2.1** (differential inequality). For `n ≥ 1` and
`p ∈ (0, 1)`,
`d/dp P_p[0 ⟷ ∂Λ_n] ≥ 1/(p(1-p)) · inf_{0 ∈ S ⊆ Λ_n} φ_p(S) · (1 - P_p[0 ⟷ ∂Λ_n])` (2.1);
here in the form: the real-parameter map `θ_n = DCT16.thetaN d n` has a derivative `D` at `p`
(Russo's formula) and `D` dominates the right-hand side. (Printed for `p ∈ [0, 1]`; the factor
`1/(p(1-p))` restricts it to the open interval.) [cite: DuminilCopinTassionEM2016, Lemma 2.1] -/
def DCT16_lemma21 : Prop :=
  ∀ {d : ℕ} (n : ℕ), 1 ≤ n → ∀ (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ D : ℝ, HasDerivAt (DCT16.thetaN d n) D p ∧
      1 / (p * (1 - p)) *
          (DCT16.originSets d n).inf' (DCT16.originSets_nonempty d n)
            (fun S => DCT16.phi (Set.projIcc 0 1 zero_le_one p) S) *
          (1 - DCT16.thetaN d n p) ≤ D

/-- **Duminil-Copin–Tassion 2016, §2.2 (proof of item 2 of Thm. 1.1 from Lemma 2.1).** If
`φ_q(S) ≥ 1` for every finite `S ∋ 0` and every parameter `q ≥ p₁`, then for `p₁ < p < 1`,
`θ(p) ≥ (p - p₁)/(p(1 - p₁))`: "integrating the differential inequality (2.1) between `p₁` and
`p` implies `P_p[0 ⟷ ∂Λ_n] ≥ (p - p₁)/(p(1 - p₁))` for every `n ≥ 1`; letting `n → ∞` gives the
lower bound on `P_p[0 ⟷ ∞]`" (printed with `p₁ = p̃_c`: for `q > p̃_c` the hypothesis holds by
the definition of `p̃_c`, and for `q = p̃_c` by Remark 3 of the note). [cite: DuminilCopinTassionEM2016, §2.2] -/
def DCT16_meanField_of_phi_ge_one : Prop :=
  ∀ {d : ℕ} (p₁ : unitInterval),
    (∀ q : unitInterval, p₁ ≤ q → ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ DCT16.phi q S) →
    ∀ p : unitInterval, (p₁ : ℝ) < p → (p : ℝ) < 1 →
      ((p : ℝ) - p₁) / (p * (1 - p₁)) ≤ theta (zdGraph d) 0 p

/-! ### Conclusion (Duminil-Copin–Tassion 2016, §2, first sentence) -/

/-- **Sharpness of the percolation transition on `ℤ^d` from the Duminil-Copin–Tassion steps**
(Duminil-Copin–Tassion 2016, §2: "it is sufficient to show items 1 and 2 with `p_c` replaced by
`p̃_c`"). Given `p < p_c`: either some finite `S ∋ 0` has `φ_p(S) < 1`, and §2.1
(`DCT16_expDecay_of_phi_lt_one`) gives the exponential decay; or `φ_p(S) ≥ 1` for all `S ∋ 0`,
hence (monotonicity, `DCT16_phi_mono`) `φ_q(S) ≥ 1` for all `q ≥ p`, and §2.2
(`DCT16_meanField_of_phi_ge_one`) at the midpoint `r` of `p` and `p_c` gives `θ(r) > 0`,
contradicting `θ(r) = 0` for `r < p_c` (`theta_eq_zero_of_lt_criticalProb_holds`).
[cite: DuminilCopinTassionEM2016, Thm. 1.1(1) and §2] -/
theorem perc_sharpness_of_DCT16 (h0 : DCT16_phi_mono) (h1 : DCT16_expDecay_of_phi_lt_one)
    (h3 : DCT16_meanField_of_phi_ge_one) : perc_sharpness := by
  intro d _hd p hp
  obtain ⟨-, hpc1⟩ := criticalProb_mem_Icc (zdGraph d) (0 : Site d)
  have hp1 : (p : ℝ) < 1 := hp.trans_le hpc1
  by_cases hS : ∃ S : Finset (Site d), (0 : Site d) ∈ S ∧ DCT16.phi p S < 1
  · obtain ⟨S, h0S, hφ⟩ := hS
    exact h1 p S h0S hφ hp1
  · exfalso
    push Not at hS
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    set r : ℝ := ((p : ℝ) + criticalProb (zdGraph d) 0) / 2 with hr
    have hpr : (p : ℝ) < r := by rw [hr]; linarith
    have hrc : r < criticalProb (zdGraph d) 0 := by rw [hr]; linarith
    have hr01 : r ∈ unitInterval := ⟨by linarith, by linarith⟩
    have hφ : ∀ q : unitInterval, p ≤ q → ∀ S : Finset (Site d), (0 : Site d) ∈ S →
        1 ≤ DCT16.phi q S :=
      fun q hq S h0S => (hS S h0S).trans (h0 S hq)
    have hθ := h3 p hφ ⟨r, hr01⟩ hpr (hrc.trans_le hpc1)
    have hzero : theta (zdGraph d) 0 ⟨r, hr01⟩ = 0 :=
      theta_eq_zero_of_lt_criticalProb_holds (zdGraph d) 0 ⟨r, hr01⟩ hrc
    have hpos : 0 < (r - p) / (r * (1 - p)) :=
      div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have hθ' : (r - p) / (r * (1 - p)) ≤ theta (zdGraph d) 0 ⟨r, hr01⟩ := hθ
    linarith

end C710.Percolation
