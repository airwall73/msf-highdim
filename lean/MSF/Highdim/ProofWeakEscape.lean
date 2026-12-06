import MSF.Highdim.ProofReferenceExits
import MSF.Highdim.ProofClusterTests
import MSF.Highdim.Vocabulary
/-! Differential and fixed-set escape bounds (result 13, manuscript lines 1081–1142). -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory ProbabilityTheory Set
open WP2 (Site)
open scoped BigOperators Classical ENNReal Topology

open private capExponent connectedIn deletedTarget deletedTargetEdgeCount edgesBetween
  fewDeletedEdgesProb referenceBondParam referenceConnection weakEscapeFailure
  from MSF.Highdim.StatementsA
open private measurable_weakWeight weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private cubeBonds labelInfo labelInfo_le markEvent markEvent_info markEvent_real measurable_reachable
  measurableSet_labelInfo measurable_spreadOpened spreadLaw_probability spreadLaw_real_inter
  spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private last_departure from MSF.Highdim.ProofLocal
open private mem_ports ports from MSF.Highdim.ProofTwoSoftSets
open private cap_positive from MSF.Highdim.ProofSoftFarHit
open private finite_referenceExits referenceParam_bounds from MSF.Highdim.ProofReferenceExits
open private bond_mem_nearby nearbyBonds from MSF.Highdim.ProofClusterTests
open private incidentEdge from MSF.Highdim.ProofPropPoint
open private measurable_weakLabels resampleLabels weakLabels weakLabels_map weakLabels_weight weakThreshold_edge
  from MSF.Highdim.ProofPropUpper

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure

section FiniteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def configWeight (p : ι → ℝ) (σ : ι → Bool) : ℝ :=
  ∏ i, if σ i then p i else 1 - p i

private def configProb (p : ι → ℝ) (A : Set (ι → Bool)) : ℝ :=
  ∑ σ, if σ ∈ A then configWeight p σ else 0

private def otherWeight (p : ι → ℝ) (σ : ι → Bool) (i : ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, if σ j then p j else 1 - p j

private theorem configWeight_split (p : ι → ℝ) (σ : ι → Bool) (i : ι) :
    configWeight p σ = (if σ i then p i else 1 - p i) * otherWeight p σ i :=
  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

private def flipConfig (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by simp
  right_inv σ := by simp

private theorem otherWeight_flip (p : ι → ℝ) (i : ι) (σ : ι → Bool) :
    otherWeight p (flipConfig i σ) i = otherWeight p σ i := by
  apply Finset.prod_congr rfl
  intro j hj
  simp [flipConfig, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private def closedPivotal (A : Set (ι → Bool)) (i : ι) : Set (ι → Bool) :=
  {σ | σ ∉ A ∧ Function.update σ i true ∈ A}

private def pivotalWeight (p : ι → ℝ) (A : Set (ι → Bool)) (i : ι) : ℝ :=
  ∑ σ, if σ ∈ closedPivotal A i then otherWeight p σ i else 0

private def signedWeight (p : ι → ℝ) (A : Set (ι → Bool)) (i : ι) (σ : ι → Bool) : ℝ :=
  if σ ∈ A then otherWeight p σ i * (if σ i then 1 else -1) else 0

private theorem sum_signedWeight (p : ι → ℝ) {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (i : ι) : (∑ σ, signedWeight p A i σ) = pivotalWeight p A i := by
  let pos (σ : ι → Bool) := if σ ∈ A ∧ σ i = true then otherWeight p σ i else 0
  let neg (σ : ι → Bool) := if σ ∈ A ∧ σ i = false then otherWeight p σ i else 0
  have hsplit (σ : ι → Bool) : signedWeight p A i σ = pos σ - neg σ := by
    cases h : σ i <;> by_cases hs : σ ∈ A <;> simp [signedWeight, pos, neg, hs, h]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [← (flipConfig i).sum_comp pos, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hle : σ ≤ Function.update σ i true := by
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simp [Function.update_of_ne hj]
  have hbit : flipConfig i σ i = !σ i := by simp [flipConfig]
  cases hs : σ i
  · have hflip : flipConfig i σ = Function.update σ i true := by simp [flipConfig, hs]
    by_cases hmem : σ ∈ A
    · have hup := hA hle hmem
      simp [pos, neg, hs, hflip ▸ otherWeight_flip p i σ, hflip, hup, hmem, closedPivotal]
    · by_cases hup : Function.update σ i true ∈ A <;>
        simp [pos, neg, hs, hflip ▸ otherWeight_flip p i σ, hflip, hmem, hup, closedPivotal]
  · have hup : Function.update σ i true = σ := by rw [← hs, Function.update_eq_self]
    simp [pos, neg, hbit, hs, closedPivotal, hup]

/-- Russo's formula with a separate derivative for each bond parameter (lines 1098–1108). -/
private theorem hasDerivAt_configProb {p : ℝ → ι → ℝ} {r : ι → ℝ} {s : ℝ}
    {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (hp : ∀ i, HasDerivAt (fun t => p t i) (r i) s) :
    HasDerivAt (fun t => configProb (p t) A) (∑ i, r i * pivotalWeight (p s) A i) s := by
  have hatom (σ : ι → Bool) : HasDerivAt (fun t => if σ ∈ A then configWeight (p t) σ else 0)
      (∑ i, r i * signedWeight (p s) A i σ) s := by
    by_cases hσ : σ ∈ A
    · have hbit (i : ι) : HasDerivAt (fun t => if σ i then p t i else 1 - p t i)
          (if σ i then r i else -r i) s := by
        cases h : σ i
        · simpa only [h, Bool.false_eq_true, ite_false] using (hp i).const_sub 1
        · simpa only [h, ite_true] using hp i
      simp only [hσ, ite_true, configWeight, signedWeight]
      convert HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hbit i) using 1
      simp only [smul_eq_mul, otherWeight]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases σ i <;> simp <;> ring
    · simp [hσ, signedWeight, hasDerivAt_const]
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => hatom σ)
  rw [Finset.sum_comm] at h
  simpa only [configProb, ← Finset.mul_sum, sum_signedWeight (p s) hA] using h

private theorem configProb_pivotal_le (p : ι → ℝ) (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (A : Set (ι → Bool)) (i : ι) :
    configProb p (closedPivotal A i) ≤ pivotalWeight p A i := by
  apply Finset.sum_le_sum
  intro σ _
  split_ifs
  · rw [configWeight_split p σ i]
    refine mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => ?_) ?_
    · split_ifs
      · exact (hp j).1
      · exact sub_nonneg.mpr (hp j).2
    · split_ifs
      · exact (hp i).2
      · linarith [(hp i).1]
  · exact le_rfl

end FiniteProduct

variable {d R : ℕ} {D U W : Finset (Site d)}

local instance weakEscapeIncidentFintype : Fintype (IncidentBond R D) :=
  Fintype.ofInjective (fun e => (⟨e.val.val, by
    obtain ⟨x, hx, hD⟩ := e.property
    exact bond_mem_nearby hx hD⟩ : ↥(nearbyBonds R D))) (by
    intro e f h
    exact Subtype.ext (Subtype.ext (congrArg (fun a : ↥(nearbyBonds R D) => a.val) h)))

private def uniformConfig (p : IncidentBond R D → ℝ) (ω : SpreadWgt d R) :
    IncidentBond R D → Bool := fun i => decide ((ω i.val : ℝ) ≤ p i)

private theorem measurable_uniformConfig (p : IncidentBond R D → ℝ) : Measurable (uniformConfig p) := by
  apply Measurable.of_eval
  intro i
  apply measurable_to_bool
  change MeasurableSet {ω : SpreadWgt d R | decide ((ω i.val : ℝ) ≤ p i) = true}
  simp only [decide_eq_true_eq]
  exact measurableSet_le (continuous_subtype_val.measurable.comp (measurable_pi_apply i.val))
    measurable_const

private theorem uniformConfig_probability (p : IncidentBond R D → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (A : Set (IncidentBond R D → Bool)) :
    (spreadLaw d R).real (uniformConfig p ⁻¹' A) = configProb p A := by
  let q : IncidentBond R D → unitInterval := fun i => ⟨p i, hp i⟩
  let ν := Measure.pi fun i => bernoulliMeasure true false (q i)
  let f (ω : SpreadWgt d R) (i : IncidentBond R D) := ω i.val
  have hf : MeasurePreserving f (spreadLaw d R)
      (Measure.pi fun _ : IncidentBond R D => (volume : Measure unitInterval)) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply i.val,
      (Measure.map_infinitePi_infinitePi_of_inj (f := Subtype.val) Subtype.val_injective).trans
        (Measure.infinitePi_eq_pi _)⟩
  have h : MeasurePreserving (uniformConfig p) (spreadLaw d R) ν :=
    (measurePreserving_pi _ _ (fun i => ⟨MSF.Sprinkling.measurable_criticalBit (q i),
      MSF.Sprinkling.map_criticalBit (q i)⟩)).comp hf
  rw [← map_measureReal_apply h.measurable A.toFinite.measurableSet, h.map_eq]
  have hatom (σ : IncidentBond R D → Bool) : ν.real {σ} = configWeight p σ := by
    unfold ν configWeight
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases σ i <;> simp [q, unitInterval.coe_symm_eq]
  have hset : A.toFinite.toFinset = Finset.univ.filter (fun σ => σ ∈ A) := by
    ext σ
    simp
  calc
    _ = ∑ σ ∈ A.toFinite.toFinset, configWeight p σ := by
      simp only [← hatom, sum_measureReal_singleton, Set.Finite.coe_toFinset]
    _ = _ := by rw [hset, Finset.sum_filter, configProb]

private def escapeParam (D U : Finset (Site d)) (b s : ℝ) (x y : Site d) : ℝ :=
  if x ∈ U ∧ y ∈ U then 0
  else if x ∈ U ∨ y ∈ U then b + s
  else if x ∈ D ∧ y ∈ D then (spreadPc d R : ℝ) + s
  else s / (1 - (spreadPc d R : ℝ))

private def escapeEdge (D U : Finset (Site d)) (b s : ℝ) (ω : SpreadWgt d R) (x y : Site d) : Prop :=
  spreadOpened ω (escapeParam (R := R) D U b s x y) x y

private def incidentParam (U : Finset (Site d)) (b s : ℝ) (i : IncidentBond R D) : ℝ :=
  if ∀ x ∈ i.val.val, x ∈ U then 0
  else if ∃ x ∈ i.val.val, x ∈ U then b + s
  else if ∀ x ∈ i.val.val, x ∈ D then (spreadPc d R : ℝ) + s
  else s / (1 - (spreadPc d R : ℝ))

private def incidentRate (U : Finset (Site d)) (i : IncidentBond R D) : ℝ :=
  if ∀ x ∈ i.val.val, x ∈ U then 0
  else if ∃ x ∈ i.val.val, x ∈ U then 1
  else if ∀ x ∈ i.val.val, x ∈ D then 1
  else 1 / (1 - (spreadPc d R : ℝ))

private theorem forall_ends {x y : Site d} (P : Site d → Prop) :
    (∀ z ∈ s(x, y), P z) ↔ P x ∧ P y := by
  constructor
  · intro h
    exact ⟨h x (Sym2.mem_mk_left ..), h y (Sym2.mem_mk_right ..)⟩
  · rintro ⟨hx, hy⟩ z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

private theorem exists_ends {x y : Site d} (P : Site d → Prop) :
    (∃ z ∈ s(x, y), P z) ↔ P x ∨ P y := by
  constructor
  · rintro ⟨z, hz, hP⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Or.inl hP
    · exact Or.inr hP
  · rintro (hx | hy)
    · exact ⟨x, Sym2.mem_mk_left .., hx⟩
    · exact ⟨y, Sym2.mem_mk_right .., hy⟩

private theorem incidentParam_edge (b s : ℝ) {x y : Site d} (hx : x ∈ D) (ha : spreadAdj R x y) :
    incidentParam U b s (incidentEdge hx ha) = escapeParam (R := R) D U b s x y := by
  simp only [incidentParam, escapeParam, incidentEdge, forall_ends, exists_ends]

private theorem incidentParam_mem {b s : ℝ} (hb : 0 < b)
    (hbPc : 3 * b / 2 < (spreadPc d R : ℝ)) (hTop : (spreadPc d R : ℝ) + 2 * b < 1)
    (hs : s ∈ Icc 0 (b / 2)) (i : IncidentBond R D) : incidentParam U b s i ∈ Icc 0 1 := by
  have hpc := (spreadPc d R).property.1
  have hDen : 0 < 1 - (spreadPc d R : ℝ) := by linarith
  obtain ⟨hs₀, hs₁⟩ := hs
  unfold incidentParam
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨div_nonneg hs₀ hDen.le, (div_le_one hDen).mpr (by linarith)⟩

private theorem incidentParam_deriv (U : Finset (Site d)) (b s : ℝ) (i : IncidentBond R D) :
    HasDerivAt (fun t => incidentParam U b t i) (incidentRate U i) s := by
  by_cases hInside : ∀ x ∈ i.val.val, x ∈ U
  · simpa only [incidentParam, incidentRate, ite_eq_left hInside] using hasDerivAt_const s (0 : ℝ)
  by_cases hTouch : ∃ x ∈ i.val.val, x ∈ U
  · simpa only [incidentParam, incidentRate, ite_eq_right hInside, ite_eq_left hTouch] using
      (hasDerivAt_id' s).const_add b
  by_cases hDomain : ∀ x ∈ i.val.val, x ∈ D
  · simpa only [incidentParam, incidentRate, ite_eq_right hInside, ite_eq_right hTouch, ite_eq_left hDomain] using
      (hasDerivAt_id' s).const_add (spreadPc d R : ℝ)
  · simpa only [incidentParam, incidentRate, ite_eq_right hInside, ite_eq_right hTouch,
      ite_eq_right hDomain, one_div] using
      (hasDerivAt_id' s).div_const (1 - (spreadPc d R : ℝ))

private theorem incidentRate_ge_one (hpc : (spreadPc d R : ℝ) < 1) {i : IncidentBond R D}
    (hOutside : ¬ ∀ x ∈ i.val.val, x ∈ U) : 1 ≤ incidentRate U i := by
  unfold incidentRate
  rw [ite_eq_right hOutside]
  split_ifs
  · rfl
  · rfl
  · exact (le_div_iff₀ (sub_pos.mpr hpc)).mpr (by linarith [(spreadPc d R).property.1])

private theorem incidentRate_nonneg (hpc : (spreadPc d R : ℝ) < 1) (i : IncidentBond R D) :
    0 ≤ incidentRate U i := by
  by_cases h : ∀ x ∈ i.val.val, x ∈ U
  · simp only [incidentRate, ite_eq_left h, le_rfl]
  · exact zero_le_one.trans (incidentRate_ge_one hpc h)

private def reachesExterior (D : Finset (Site d)) (edge : Site d → Site d → Prop) (x : Site d) : Prop :=
  ∃ y ∉ D, Relation.ReflTransGen (fun a t => a ∈ D ∧ edge a t) x y

private theorem reachesExterior_mono {edge edge' : Site d → Site d → Prop} {x : Site d}
    (h : ∀ a t, a ∈ D → edge a t → edge' a t) :
    reachesExterior D edge x → reachesExterior D edge' x := by
  rintro ⟨y, hy, hp⟩
  exact ⟨y, hy, hp.mono (fun a t he => ⟨he.1, h a t he.1 he.2⟩) x y⟩

private theorem measurable_reachesExterior {Ω : Type*} [MeasurableSpace Ω]
    {edge : Ω → Site d → Site d → Prop} (he : ∀ x y, Measurable (fun ω => edge ω x y))
    (x : Site d) : Measurable (fun ω => reachesExterior D (edge ω) x) :=
  .exists fun y => measurable_const.and (measurable_reachable
    (fun a t => measurable_const.and (he a t)) x y)

private def configEdge (σ : IncidentBond R D → Bool) (x y : Site d) : Prop :=
  ∃ i : IncidentBond R D, i.val.val = s(x, y) ∧ σ i = true

private theorem configEdge_mono {σ τ : IncidentBond R D → Bool} (h : σ ≤ τ) {x y : Site d} :
    configEdge σ x y → configEdge τ x y := by
  rintro ⟨i, he, hi⟩
  exact ⟨i, he, le_antisymm le_top (hi ▸ h i)⟩

private theorem configEdge_uniform (b s : ℝ) (ω : SpreadWgt d R) {x y : Site d} (hx : x ∈ D) :
    configEdge (uniformConfig (incidentParam U b s) ω : IncidentBond R D → Bool) x y ↔
      escapeEdge D U b s ω x y := by
  have aux (ha : spreadAdj R x y) :
      uniformConfig (incidentParam U b s) ω (incidentEdge hx ha) = true ↔
        spreadWeight ω x y ≤ escapeParam (R := R) D U b s x y := by
    simp only [uniformConfig, decide_eq_true_eq, incidentParam_edge, spreadWeight_eq_label ω ha]
    rfl
  constructor
  · rintro ⟨i, hi, hBit⟩
    have ha : spreadAdj R x y := by
      have h := i.val.property
      change i.val.val ∈ (spreadGraph d R).edgeSet at h
      simpa only [hi, SimpleGraph.mem_edgeSet, spreadGraph] using h
    have he : incidentEdge hx ha = i := Subtype.ext (Subtype.ext hi.symm)
    exact ⟨ha, (aux ha).mp (he.symm ▸ hBit)⟩
  · intro h
    exact ⟨incidentEdge hx h.1, rfl, (aux h.1).mpr h.2⟩

private def escapeEvent (R : ℕ) (D U : Finset (Site d)) : Set (IncidentBond R D → Bool) :=
  {σ | ∃ u ∈ U, reachesExterior D (configEdge σ) u}

private theorem escapeEvent_upper : IsUpperSet (escapeEvent R D U) := by
  rintro σ τ hστ ⟨u, hu, hPath⟩
  exact ⟨u, hu, reachesExterior_mono (fun _ _ _ => configEdge_mono hστ) hPath⟩

private theorem mem_escapeEvent_uniform (b s : ℝ) (ω : SpreadWgt d R) :
    uniformConfig (incidentParam (R := R) (D := D) U b s) ω ∈ escapeEvent R D U ↔
      ∃ u ∈ U, reachesExterior D (escapeEdge D U b s ω) u := by
  constructor <;> rintro ⟨u, hu, hp⟩
  · exact ⟨u, hu, reachesExterior_mono (fun _ _ hx => (configEdge_uniform b s ω hx).mp) hp⟩
  · exact ⟨u, hu, reachesExterior_mono (fun _ _ hx => (configEdge_uniform b s ω hx).mpr) hp⟩

private theorem weakEscapeFailure_eq_one_sub (b s : ℝ)
    (hp : ∀ i : IncidentBond R D, incidentParam U b s i ∈ Icc 0 1) :
    weakEscapeFailure R D U b s = 1 - configProb (incidentParam U b s) (escapeEvent R D U) := by
  change (spreadLaw d R).real {ω | ¬ ∃ u ∈ U, reachesExterior D (escapeEdge D U b s ω) u} = _
  rw [← uniformConfig_probability _ hp, ← probReal_univ (μ := spreadLaw d R), ← measureReal_compl
    (measurable_uniformConfig _ (escapeEvent R D U).toFinite.measurableSet)]
  apply congrArg (spreadLaw d R).real
  ext ω
  exact not_congr (mem_escapeEvent_uniform b s ω).symm

private def unreachedSlice {Ω : Type*} (D : Finset (Site d)) (edge : Ω → Site d → Site d → Prop)
    (W : Finset (Site d)) : Set Ω :=
  {ω | ∀ x : Site d, x ∉ W ↔ reachesExterior D (edge ω) x}

private theorem measurable_unreachedSlice {Ω : Type*} [MeasurableSpace Ω]
    {edge : Ω → Site d → Site d → Prop} (he : ∀ x y, Measurable (fun ω => edge ω x y)) :
    MeasurableSet (unreachedSlice D edge W) :=
  (Measurable.forall fun x => measurable_const.iff (measurable_reachesExterior he x)).setOf

private theorem path_restrict {V : Type*} {edge : V → V → Prop} {A : Set V} {x y : V}
    (hp : Relation.ReflTransGen edge x y) (hy : y ∈ A)
    (hstep : ∀ a t, edge a t → t ∈ A → a ∈ A) :
    x ∈ A ∧ Relation.ReflTransGen (fun a t => a ∈ A ∧ t ∈ A ∧ edge a t) x y := by
  induction hp with
  | refl => exact ⟨hy, .refl⟩
  | @tail a t _ he ih =>
    have ha := hstep a t he hy
    exact ⟨(ih ha).1, (ih ha).2.tail ⟨ha, hy, he⟩⟩

private theorem unreachedSlice_stable {Ω : Type*} {edge : Ω → Site d → Site d → Prop}
    (hWD : W ⊆ D) {ω η : Ω} (hω : ω ∈ unreachedSlice D edge W)
    (hEq : ∀ a t, a ∉ W ∨ t ∉ W → (edge ω a t ↔ edge η a t)) :
    η ∈ unreachedSlice D edge W := by
  have hclosed a t (ha : a ∈ D) (ht : t ∉ W) (he : edge ω a t) : a ∉ W := by
    obtain ⟨y, hy, hp⟩ := (hω t).mp ht
    exact (hω a).mpr ⟨y, hy, hp.head ⟨ha, he⟩⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, hp⟩ := (hω x).mp hx
    have hRestricted := path_restrict (A := (W : Set (Site d))ᶜ) hp (fun hyW => hy (hWD hyW))
      (fun a t he ht => hclosed a t he.1 ht he.2)
    exact ⟨y, hy, hRestricted.2.mono
      (fun a t he => ⟨he.2.2.1, (hEq a t (Or.inl he.1)).mp he.2.2.2⟩) x y⟩
  · rintro ⟨y, hy, hp⟩
    exact (path_restrict (A := (W : Set (Site d))ᶜ) hp (fun hyW => hy (hWD hyW))
      (fun a t he ht => hclosed a t he.1 ht ((hEq a t (Or.inr ht)).mpr he.2))).1

private theorem escapeSlice_info (b s : ℝ) (hWD : W ⊆ D) :
    MeasurableSet[labelInfo (cubeBonds R (W : Set (Site d)))ᶜ]
      (unreachedSlice D (escapeEdge D U b s) W) := by
  apply measurableSet_labelInfo (measurable_unreachedSlice fun a t => measurable_spreadOpened _ a t)
  intro ω η hEq hω
  apply unreachedSlice_stable hWD hω
  intro a t hout
  refine and_congr_right fun ha => ?_
  have he : (⟨s(a, t), ha⟩ : SpreadBond d R) ∉ cubeBonds R (W : Set (Site d)) := by
    rintro he
    exact hout.elim (fun hn => hn (he a (Sym2.mem_mk_left ..)))
      (fun hn => hn (he t (Sym2.mem_mk_right ..)))
  rw [spreadWeight_eq_label ω ha, spreadWeight_eq_label η ha, hEq he]

private theorem reference_inside_info (b : ℝ) (u : Site d) :
    MeasurableSet[labelInfo (cubeBonds R (W : Set (Site d)))]
      {ω | ∃ x ∈ U, connectedIn (W : Set (Site d))
        (fun a t => spreadOpened ω (referenceBondParam R U b a t) a t) x u} := by
  apply measurableSet_labelInfo
  · apply Measurable.setOf
    exact .exists fun x => measurable_const.and (measurable_const.and (measurable_const.and
      (measurable_reachable (fun a t => measurable_const.and
        (measurable_const.and (measurable_spreadOpened _ a t))) x u)))
  · rintro ω η hEq ⟨x, hx, hxW, hu, hp⟩
    refine ⟨x, hx, hxW, hu, hp.mono ?_ x u⟩
    rintro a t ⟨ha, ht, hadj, hOpen⟩
    have he : (⟨s(a, t), hadj⟩ : SpreadBond d R) ∈ cubeBonds R (W : Set (Site d)) :=
      (forall_ends (· ∈ (W : Set (Site d)))).mpr ⟨ha, ht⟩
    exact ⟨ha, ht, hadj, by rwa [spreadWeight_eq_label η hadj, ← hEq he, ← spreadWeight_eq_label ω hadj]⟩

private def orientedBond {A B : Set (Site d)} (e : edgesBetween R A B) : SpreadBond d R :=
  ⟨s(e.val.1, e.val.2), e.property.2.2⟩

private theorem orientedBond_injective {A B : Set (Site d)} (hAB : Disjoint A B) :
    Function.Injective (orientedBond (R := R) (A := A) (B := B)) := by
  intro e f h
  apply Subtype.ext
  rcases Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h) with hEq | hEq
  · exact hEq
  · exact (Set.disjoint_left.mp hAB e.property.1 (by rw [hEq]; exact f.property.2.1)).elim

private def cutIndex (hWD : W ⊆ D) (e : edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ) :
    IncidentBond R D := incidentEdge (hWD e.property.1) e.property.2.2

private theorem cutIndex_injective (hWD : W ⊆ D) : Function.Injective (cutIndex (R := R) hWD) :=
  fun _ _ h => orientedBond_injective disjoint_compl_right (congrArg Subtype.val h)

/-- An inside reference path makes its exit bond pivotal on the slice (lines 1111–1120). -/
private theorem reference_inside_pivotal (b s : ℝ) (hs : 0 ≤ s) (hUW : U ⊆ W) (hWD : W ⊆ D)
    (e : edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ) {ω : SpreadWgt d R}
    (hω : ω ∈ unreachedSlice D (escapeEdge D U b s) W)
    (hConn : ∃ x ∈ U, connectedIn (W : Set (Site d))
      (fun a t => spreadOpened ω (referenceBondParam R U b a t) a t) x e.val.1) :
    uniformConfig (incidentParam U b s) ω ∈ closedPivotal (escapeEvent R D U) (cutIndex hWD e) := by
  let σ := uniformConfig (incidentParam (R := R) (D := D) U b s) ω
  let i := cutIndex hWD e
  let τ := Function.update σ i true
  have hστ : σ ≤ τ := by
    intro j
    by_cases hj : j = i
    · simp [τ, hj]
    · simp [τ, Function.update_of_ne hj]
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨x, hx, hp⟩ := (mem_escapeEvent_uniform b s ω).mp h
    exact ((hω x).mpr hp) (hUW hx)
  · obtain ⟨x, hx, _, _, hp⟩ := hConn
    have hInside : Relation.ReflTransGen (fun a t => a ∈ D ∧ configEdge τ a t) x e.val.1 := by
      refine hp.mono ?_ _ _
      rintro a t ⟨ha, ht, hadj, hOpen⟩
      refine ⟨hWD ha, configEdge_mono hστ ((configEdge_uniform b s ω (hWD ha)).mpr ⟨hadj, ?_⟩)⟩
      refine hOpen.trans ?_
      simp only [referenceBondParam, escapeParam, hWD ha, hWD ht, and_self, ite_true]
      split_ifs <;> linarith
    have hEdge : configEdge τ e.val.1 e.val.2 := ⟨i, rfl, Function.update_self i true σ⟩
    have hSuffix : reachesExterior D (configEdge τ) e.val.2 :=
      reachesExterior_mono (fun _ _ ha he => configEdge_mono hστ ((configEdge_uniform b s ω ha).mpr he))
        ((hω e.val.2).mp e.property.2.1)
    obtain ⟨y, hy, hPath⟩ := hSuffix
    exact ⟨x, hx, y, hy, (hInside.tail ⟨hWD e.property.1, hEdge⟩).trans hPath⟩

private theorem unreached_partition {Ω : Type*} {edge : Ω → Site d → Site d → Prop} (hUD : U ⊆ D) :
    (⋃ W ∈ D.powerset.filter (U ⊆ ·), unreachedSlice D edge W) =
      {ω | ¬ ∃ u ∈ U, reachesExterior D (edge ω) u} := by
  ext ω
  constructor
  · intro hω
    obtain ⟨W, hW, hSlice⟩ := mem_iUnion₂.mp hω
    rintro ⟨u, hu, hp⟩
    exact ((hSlice u).mpr hp) ((Finset.mem_filter.mp hW).2 hu)
  · intro hω
    let W := D.filter fun x => ¬ reachesExterior D (edge ω) x
    have hMem : W ∈ D.powerset.filter (U ⊆ ·) := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), fun u hu =>
        Finset.mem_filter.mpr ⟨hUD hu, fun h => hω ⟨u, hu, h⟩⟩⟩
    refine mem_iUnion₂.mpr ⟨W, hMem, fun x => ?_⟩
    by_cases hx : x ∈ D
    · simp [W, hx]
    · exact ⟨fun _ => ⟨x, hx, .refl⟩, fun _ h => hx (Finset.filter_subset _ _ h)⟩

private theorem unreachedSlice_disjoint {Ω : Type*} {edge : Ω → Site d → Site d → Prop}
    (S : Finset (Finset (Site d))) : (S : Set (Finset (Site d))).PairwiseDisjoint
      (unreachedSlice D edge) := by
  intro W _ V _ hne
  refine Set.disjoint_left.mpr fun ω hW hV => hne ?_
  ext x
  exact not_iff_not.mp ((hW x).trans (hV x).symm)

/-- Average the exit flux over the unreached sets in a failed configuration (lines 1120–1122). -/
private theorem flux_le_pivotal_sum {b s a : ℝ} (hb : 0 < b) (hbPc : b ≤ (spreadPc d R : ℝ))
    (hpc : (spreadPc d R : ℝ) < 1) (hs : 0 ≤ s) (hUD : U ⊆ D)
    (hFlux : ∀ W : Finset (Site d), U ⊆ W → W ⊆ D →
      a ≤ ∑' e : edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ,
        referenceConnection R U b W e.val.1 * referenceBondParam R U b e.val.1 e.val.2) :
    a * weakEscapeFailure R D U b s ≤ ∑ i : IncidentBond R D, incidentRate U i *
      (spreadLaw d R).real (uniformConfig (incidentParam U b s) ⁻¹' closedPivotal (escapeEvent R D U) i) := by
  let μ := spreadLaw d R
  let S := D.powerset.filter (U ⊆ ·)
  let F := unreachedSlice D (escapeEdge (R := R) D U b s)
  let P (i : IncidentBond R D) := uniformConfig (incidentParam U b s) ⁻¹' closedPivotal (escapeEvent R D U) i
  have hF (W : Finset (Site d)) : MeasurableSet (F W) :=
    measurable_unreachedSlice fun a t => measurable_spreadOpened _ a t
  have hMass : ∑ W ∈ S, μ.real (F W) = weakEscapeFailure R D U b s := by
    rw [← measureReal_biUnion_finset (unreachedSlice_disjoint S) (fun W _ => hF W), unreached_partition hUD]
    rfl
  have hP (i : IncidentBond R D) : ∑ W ∈ S, μ.real (F W ∩ P i) ≤ μ.real (P i) := by
    rw [← measureReal_biUnion_finset
      (fun W hW V hV hne => (unreachedSlice_disjoint S hW hV hne).mono inter_subset_left inter_subset_left)
      (fun W _ => (hF W).inter (measurable_uniformConfig _ (closedPivotal (escapeEvent R D U) i).toFinite.measurableSet))]
    exact measureReal_mono (iUnion_subset fun _ => iUnion_subset fun _ => inter_subset_right)
  have hSlice (W : Finset (Site d)) (hW : W ∈ S) :
      a * μ.real (F W) ≤ ∑ i : IncidentBond R D, incidentRate U i * μ.real (F W ∩ P i) := by
    obtain ⟨hWD, hUW⟩ := Finset.mem_filter.mp hW
    have hWD := Finset.mem_powerset.mp hWD
    let E := edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ
    let exitFintype : Fintype E := (finite_referenceExits R W).fintype
    let J : E → IncidentBond R D := cutIndex hWD
    have h := mul_le_mul_of_nonneg_right (hFlux W hUW hWD) (show 0 ≤ μ.real (F W) from measureReal_nonneg)
    rw [tsum_fintype, Finset.sum_mul] at h
    refine h.trans (Finset.sum_le_sum_of_injOn J (cutIndex_injective hWD).injOn (fun _ _ => Finset.mem_univ _) ?_ ?_)
    · intro e _
      let B : Set (SpreadWgt d R) := {ω | ∃ x ∈ U, connectedIn (W : Set (Site d))
        (fun u v => spreadOpened ω (referenceBondParam R U b u v) u v) x e.val.1}
      have hCoeff := (referenceParam_bounds U hb.le hbPc e.val.1 e.val.2).2.trans (spreadPc d R).property.2
      have hRate : 1 ≤ incidentRate U (J e) := incidentRate_ge_one hpc fun hc =>
        e.property.2.1 (hUW (hc e.val.2 (Sym2.mem_mk_right ..)))
      calc
        _ ≤ μ.real B * μ.real (F W) := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right measureReal_nonneg hCoeff) measureReal_nonneg
        _ = μ.real (F W ∩ B) :=
          (mul_comm _ _).trans (spreadLaw_real_inter (A := F W) (B := B) disjoint_compl_left
            (escapeSlice_info b s hWD) (reference_inside_info b e.val.1)).symm
        _ ≤ μ.real (F W ∩ P (J e)) := measureReal_mono fun ω hω =>
          ⟨hω.1, reference_inside_pivotal b s hs hUW hWD e hω.1 hω.2⟩
        _ ≤ _ := le_mul_of_one_le_left measureReal_nonneg hRate
    · exact fun i _ _ => mul_nonneg (incidentRate_nonneg hpc i) measureReal_nonneg
  rw [← hMass, Finset.mul_sum]
  calc
    _ ≤ ∑ W ∈ S, ∑ i, incidentRate U i * μ.real (F W ∩ P i) := Finset.sum_le_sum hSlice
    _ = ∑ i, incidentRate U i * ∑ W ∈ S, μ.real (F W ∩ P i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP i) (incidentRate_nonneg hpc i)

private theorem weakEscapeFailure_continuousOn {b : ℝ} (hb : 0 < b)
    (hbPc : 3 * b / 2 < (spreadPc d R : ℝ)) (hTop : (spreadPc d R : ℝ) + 2 * b < 1) :
    ContinuousOn (weakEscapeFailure R D U b) (Icc 0 (b / 2)) := by
  let A := escapeEvent R D U
  have h : Continuous (fun s => configProb (incidentParam U b s) A) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_configProb escapeEvent_upper (incidentParam_deriv U b s)).continuousAt
  apply (continuous_const.sub h).continuousOn.congr
  intro s hs
  exact weakEscapeFailure_eq_one_sub b s (incidentParam_mem hb hbPc hTop hs)

private theorem weakEscapeFailure_differential {b a : ℝ} (hb : 0 < b)
    (hbPc : 3 * b / 2 < (spreadPc d R : ℝ)) (hTop : (spreadPc d R : ℝ) + 2 * b < 1) (hUD : U ⊆ D)
    (hFlux : ∀ W : Finset (Site d), U ⊆ W → W ⊆ D →
      a ≤ ∑' e : edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ,
        referenceConnection R U b W e.val.1 * referenceBondParam R U b e.val.1 e.val.2)
    (s : ℝ) (hs : s ∈ Ioo 0 (b / 2)) :
    ∃ slope : ℝ, HasDerivAt (weakEscapeFailure R D U b) slope s ∧
      a * weakEscapeFailure R D U b s ≤ -slope := by
  let A := escapeEvent R D U
  let p := incidentParam (R := R) (D := D) U b
  let B := ∑ i, incidentRate U i * pivotalWeight (p s) A i
  have hpc : (spreadPc d R : ℝ) < 1 := by linarith
  refine ⟨-B, ?_, ?_⟩
  · have h : HasDerivAt (fun t => configProb (p t) A) B s :=
      hasDerivAt_configProb escapeEvent_upper (incidentParam_deriv U b s)
    apply (h.const_sub 1).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact weakEscapeFailure_eq_one_sub b t (incidentParam_mem hb hbPc hTop ⟨ht.1.le, ht.2.le⟩)
  · rw [neg_neg]
    refine (flux_le_pivotal_sum hb (by linarith) hpc hs.1.le hUD hFlux).trans ?_
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (incidentRate_nonneg hpc i)
    have hp := incidentParam_mem (U := U) (D := D) hb hbPc hTop ⟨hs.1.le, hs.2.le⟩
    rw [uniformConfig_probability _ hp]
    exact configProb_pivotal_le (p s) hp A i

private def deletedEdge (U : Finset (Site d)) (edge : Site d → Site d → Prop) (x y : Site d) : Prop :=
  x ∉ U ∧ y ∉ U ∧ edge x y

private theorem outside_seed_of_deleted_reach {edge : Site d → Site d → Prop} {x : Site d}
    (hUD : U ⊆ D) (h : reachesExterior D (deletedEdge U edge) x) : x ∉ U := by
  intro hx
  obtain ⟨y, hy, hp⟩ := h
  rcases hp.cases_head with he | ⟨z, hStep, _⟩
  · exact hy (he ▸ hUD hx)
  · exact hStep.2.1 hx

private theorem deleted_partition {Ω : Type*} {edge : Ω → Site d → Site d → Prop} (hUD : U ⊆ D) :
    (⋃ W ∈ D.powerset.filter (U ⊆ ·), unreachedSlice D (fun ω => deletedEdge U (edge ω)) W) = univ := by
  rw [unreached_partition hUD]
  ext ω
  exact iff_true_intro fun ⟨x, hx, h⟩ => outside_seed_of_deleted_reach hUD h hx

/-- Take the last departure from `U` on a stopped path (lines 1127–1129). -/
private theorem reaches_from_seed_iff {edge : Site d → Site d → Prop} (hUD : U ⊆ D) :
    (∃ u ∈ U, reachesExterior D edge u) ↔
      ∃ u ∈ U, ∃ v, edge u v ∧ reachesExterior D (deletedEdge U edge) v := by
  constructor
  · rintro ⟨u, hu, y, hy, hp⟩
    have hp' : Relation.ReflTransGen
        (fun a t => a ∈ (univ : Set (Site d)) ∧ t ∈ (univ : Set (Site d)) ∧ a ∈ D ∧ edge a t) u y :=
      hp.mono (fun a t he => ⟨mem_univ a, mem_univ t, he⟩) u y
    obtain ⟨a, ha, t, ht, he, hSuffix⟩ := last_departure (S := (U : Set (Site d))) hp' hu
      ⟨mem_univ y, fun hyU => hy (hUD hyU)⟩
    exact ⟨a, ha.1, t, he.2, y, hy, hSuffix.mono
      (fun _ _ h => ⟨h.2.2.1, h.1.2, h.2.1.2, h.2.2.2⟩) t y⟩
  · rintro ⟨u, hu, v, huv, y, hy, hp⟩
    exact ⟨u, hu, y, hy, (hp.mono (fun _ _ h => ⟨h.1, h.2.2.2⟩) v y).head ⟨hUD hu, huv⟩⟩

private theorem deletedTarget_eq (hUD : U ⊆ D) (ω : WeakExitWgt R D) (s : ℝ) :
    deletedTarget ω U s = {x | reachesExterior D
      (deletedEdge U (spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + s))) x} := by
  ext x
  constructor
  · rintro (hx | ⟨_, _, y, hy, hp⟩)
    · exact ⟨x, hx, .refl⟩
    · exact ⟨y, hy, hp⟩
  · intro h
    by_cases hx : x ∈ D
    · exact Or.inr ⟨hx, outside_seed_of_deleted_reach hUD h, h⟩
    · exact Or.inl hx

private theorem weakLabels_open_iff (ω : SpreadWgt d R) (b s : ℝ) (hpc : (spreadPc d R : ℝ) < 1)
    {x y : Site d} (hx : x ∈ D) (hxU : x ∉ U) (hyU : y ∉ U) :
    spreadOpened (weakExitExtend (weakLabels D ω)) ((spreadPc d R : ℝ) + s) x y ↔
      escapeEdge D U b s ω x y := by
  refine and_congr_right fun ha => ?_
  rw [weakLabels_weight ω hx ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label ω ha]
  unfold resampleLabels
  rw [weakThreshold_edge (D : Set (Site d)) hx ha]
  simp only [escapeParam, hxU, hyU, false_and, or_false, ite_false, hx, true_and, Finset.mem_coe]
  by_cases hy : y ∈ D
  · simp only [ite_eq_left hy, Icc.convexComb_zero_one]
  · simp only [ite_eq_right hy]
    change (1 - (ω ⟨s(x, y), ha⟩ : ℝ)) * (spreadPc d R : ℝ) + (ω ⟨s(x, y), ha⟩ : ℝ) * 1 ≤
      (spreadPc d R : ℝ) + s ↔ (ω ⟨s(x, y), ha⟩ : ℝ) ≤ s / (1 - (spreadPc d R : ℝ))
    rw [le_div_iff₀ (sub_pos.mpr hpc)]
    constructor <;> intro h <;> linarith only [h]

private theorem deleted_reach_weakLabels (ω : SpreadWgt d R) (b s : ℝ) (hpc : (spreadPc d R : ℝ) < 1)
    (x : Site d) :
    reachesExterior D (deletedEdge U (spreadOpened (weakExitExtend (weakLabels D ω))
      ((spreadPc d R : ℝ) + s))) x ↔ reachesExterior D (deletedEdge U (escapeEdge D U b s ω)) x := by
  constructor <;> apply reachesExterior_mono
  · exact fun _ _ ha h => ⟨h.1, h.2.1, (weakLabels_open_iff ω b s hpc ha h.1 h.2.1).mp h.2.2⟩
  · exact fun _ _ ha h => ⟨h.1, h.2.1, (weakLabels_open_iff ω b s hpc ha h.1 h.2.1).mpr h.2.2⟩

private def deletedWeakSlice (D U : Finset (Site d)) (b : ℝ) (W : Finset (Site d)) : Set (WeakExitWgt R D) :=
  unreachedSlice D (fun ω => deletedEdge U (spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + b / 2))) W

private theorem measurable_deletedWeakSlice (b : ℝ) : MeasurableSet (deletedWeakSlice (R := R) D U b W) :=
  measurable_unreachedSlice fun a t => measurable_const.and (measurable_const.and
    (measurable_const.and ((measurable_weakWeight a t).le' measurable_const)))

private def deletedUniformSlice (D U : Finset (Site d)) (b : ℝ) (W : Finset (Site d)) : Set (SpreadWgt d R) :=
  unreachedSlice D (fun ω => deletedEdge U (escapeEdge D U b (b / 2) ω)) W

private theorem deletedUniformSlice_info (b : ℝ) :
    MeasurableSet[labelInfo (cubeBonds R (U : Set (Site d))ᶜ)] (deletedUniformSlice (R := R) D U b W) := by
  apply measurableSet_labelInfo
  · exact measurable_unreachedSlice fun a t => measurable_const.and (measurable_const.and
      (measurable_spreadOpened _ a t))
  · intro ω η hEq hω x
    have hEdge (a t : Site d) : deletedEdge U (escapeEdge D U b (b / 2) ω) a t ↔
        deletedEdge U (escapeEdge D U b (b / 2) η) a t := by
      refine and_congr_right fun ha => and_congr_right fun ht => and_congr_right fun hadj => ?_
      have he : (⟨s(a, t), hadj⟩ : SpreadBond d R) ∈ cubeBonds R (U : Set (Site d))ᶜ :=
        (forall_ends (· ∈ (U : Set (Site d))ᶜ)).mpr ⟨ha, ht⟩
      rw [spreadWeight_eq_label ω hadj, spreadWeight_eq_label η hadj, hEq he]
    exact (hω x).trans ⟨reachesExterior_mono fun a t _ => (hEdge a t).mp,
      reachesExterior_mono fun a t _ => (hEdge a t).mpr⟩

private theorem deletedSlice_probability (b : ℝ) (hpc : (spreadPc d R : ℝ) < 1) :
    (weakExitLaw R D).real (deletedWeakSlice D U b W) =
      (spreadLaw d R).real (deletedUniformSlice D U b W) := by
  rw [← weakLabels_map D, map_measureReal_apply (measurable_weakLabels D) (measurable_deletedWeakSlice b)]
  apply congrArg (spreadLaw d R).real
  ext ω
  exact forall_congr' fun x => iff_congr Iff.rfl (deleted_reach_weakLabels ω b (b / 2) hpc x)

private def endpointBond (e : ports R U (W : Set (Site d))ᶜ) : SpreadBond d R :=
  orientedBond (A := (U : Set (Site d))) (B := (W : Set (Site d))ᶜ) ⟨e.val, mem_ports.mp e.property⟩

private def endpointBonds (R : ℕ) (U W : Finset (Site d)) : Finset (SpreadBond d R) :=
  (ports R U (W : Set (Site d))ᶜ).attach.image endpointBond

private theorem mem_endpointBonds {e : SpreadBond d R} : e ∈ endpointBonds R U W ↔
    ∃ u ∈ U, ∃ v ∉ W, ∃ ha : spreadAdj R u v, e = ⟨s(u, v), ha⟩ := by
  constructor
  · rintro he
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hu, hv, ha⟩ := mem_ports.mp a.property
    exact ⟨a.val.1, hu, a.val.2, hv, ha, rfl⟩
  · rintro ⟨u, hu, v, hv, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨(u, v), mem_ports.mpr ⟨hu, hv, ha⟩⟩, Finset.mem_attach _ _, rfl⟩

private theorem endpointBonds_card (hUW : U ⊆ W) :
    (endpointBonds R U W).card = (edgesBetween R (U : Set (Site d)) (W : Set (Site d))ᶜ).ncard := by
  have hSet : edgesBetween R (U : Set (Site d)) (W : Set (Site d))ᶜ =
      ↑(ports R U (W : Set (Site d))ᶜ) := Set.ext fun _ => mem_ports.symm
  rw [hSet, Set.ncard_coe_finset, endpointBonds, Finset.card_image_of_injective, Finset.card_attach]
  intro a t h
  have hDis : Disjoint (U : Set (Site d)) (W : Set (Site d))ᶜ :=
    Set.disjoint_left.mpr fun _ hu hv => hv (hUW hu)
  exact Subtype.ext (congrArg (fun e : edgesBetween R (U : Set (Site d)) (W : Set (Site d))ᶜ => e.val)
    (orientedBond_injective hDis h))

/-- The labels on the candidate edges are independent of the deleted target (lines 1124–1131). -/
private theorem endpoint_slice_failure (b : ℝ) (hUD : U ⊆ D) (hUW : U ⊆ W)
    (q : unitInterval) (hq : (q : ℝ) = 3 * b / 2) :
    (spreadLaw d R).real (deletedUniformSlice D U b W ∩
      {ω | ¬ ∃ u ∈ U, reachesExterior D (escapeEdge D U b (b / 2) ω) u}) =
      (spreadLaw d R).real (deletedUniformSlice D U b W) * (1 - 3 * b / 2) ^ (endpointBonds R U W).card := by
  let B := endpointBonds R U W
  let F := deletedUniformSlice (R := R) D U b W
  have hSuccess (ω : SpreadWgt d R) (hω : ω ∈ F) :
      (∃ u ∈ U, reachesExterior D (escapeEdge D U b (b / 2) ω) u) ↔ ω ∈ markEvent B q := by
    rw [reaches_from_seed_iff hUD]
    have hMark {u v : Site d} (hu : u ∈ U) (hv : v ∉ W) (ha : spreadAdj R u v) :
        spreadWeight ω u v ≤ escapeParam (R := R) D U b (b / 2) u v ↔ ω ⟨s(u, v), ha⟩ ≤ q := by
      have hvU : v ∉ U := fun h => hv (hUW h)
      change _ ↔ (ω ⟨s(u, v), ha⟩ : ℝ) ≤ (q : ℝ)
      rw [spreadWeight_eq_label ω ha, hq]
      simp only [escapeParam, hu, hvU, and_false, ite_false, true_or, ite_true]
      rw [show b + b / 2 = 3 * b / 2 by ring]
    constructor
    · rintro ⟨u, hu, v, hEdge, hv⟩
      have hvW := (hω v).mpr hv
      exact ⟨⟨s(u, v), hEdge.1⟩, mem_endpointBonds.mpr ⟨u, hu, v, hvW, hEdge.1, rfl⟩,
        (hMark hu hvW hEdge.1).mp hEdge.2⟩
    · rintro ⟨e, he, hLabel⟩
      obtain ⟨u, hu, v, hv, ha, rfl⟩ := mem_endpointBonds.mp he
      exact ⟨u, hu, v, ⟨ha, (hMark hu hv ha).mpr hLabel⟩, (hω v).mp hv⟩
  have hDis : Disjoint (cubeBonds R (U : Set (Site d))ᶜ) (B : Set (SpreadBond d R)) := by
    refine Set.disjoint_left.mpr fun e hCube he => ?_
    obtain ⟨u, hu, v, _, _, rfl⟩ := mem_endpointBonds.mp he
    exact (hCube u (Sym2.mem_mk_left u v)) hu
  have hEq : F ∩ {ω | ¬ ∃ u ∈ U, reachesExterior D (escapeEdge D U b (b / 2) ω) u} =
      F ∩ (markEvent B q)ᶜ := Set.ext fun ω => and_congr_right fun hω => not_congr (hSuccess ω hω)
  have hInfo := markEvent_info B q
  have hMeas : MeasurableSet (markEvent B q) := labelInfo_le _ _ hInfo
  change (spreadLaw d R).real (_ ∩ _) = (spreadLaw d R).real F * (1 - 3 * b / 2) ^ B.card
  rw [hEq, spreadLaw_real_inter hDis (deletedUniformSlice_info b) hInfo.compl, measureReal_compl hMeas,
    probReal_univ, markEvent_real, hq, sub_sub_cancel]

private theorem endpoint_moment_split (hUD : U ⊆ D) (b q : ℝ) :
    (fun ω : WeakExitWgt R D => q ^ deletedTargetEdgeCount ω U b) =
      fun ω => ∑ W ∈ D.powerset.filter (U ⊆ ·),
        (deletedWeakSlice D U b W).indicator (fun _ => q ^ (endpointBonds R U W).card) ω := by
  funext ω
  let S := D.powerset.filter (U ⊆ ·)
  have hCover : (⋃ W ∈ S, deletedWeakSlice (R := R) D U b W) = univ := deleted_partition hUD
  obtain ⟨W, hW, hω⟩ := mem_iUnion₂.mp (hCover.symm ▸ mem_univ ω)
  have hTarget : deletedTarget ω U (b / 2) = (W : Set (Site d))ᶜ := by
    rw [deletedTarget_eq hUD]
    exact Set.ext fun x => (hω x).symm
  rw [Finset.sum_eq_single_of_mem W hW, Set.indicator_of_mem hω,
    endpointBonds_card (Finset.mem_filter.mp hW).2, deletedTargetEdgeCount, hTarget]
  intro V hV hne
  exact Set.indicator_of_notMem
    (fun h => Set.disjoint_left.mp (unreachedSlice_disjoint S hV hW hne) h hω) _

private theorem integrable_endpoint_moment (hUD : U ⊆ D) (b q : ℝ) :
    Integrable (fun ω => q ^ deletedTargetEdgeCount ω U b) (weakExitLaw R D) := by
  rw [endpoint_moment_split hUD b q]
  exact integrable_finsetSum _ fun _ _ => (integrable_const _).indicator (measurable_deletedWeakSlice b)

private theorem weakEscapeFailure_endpoint (hUD : U ⊆ D) {b : ℝ} (hb : 0 < b)
    (hbPc : 3 * b / 2 < (spreadPc d R : ℝ)) (hpc : (spreadPc d R : ℝ) < 1) :
    (∫ ω, (1 - 3 * b / 2) ^ deletedTargetEdgeCount ω U b ∂weakExitLaw R D) =
      weakEscapeFailure R D U b (b / 2) := by
  let μ := spreadLaw d R
  let S := D.powerset.filter (U ⊆ ·)
  let F := deletedUniformSlice (R := R) D U b
  let E : Set (SpreadWgt d R) := {ω | ¬ ∃ u ∈ U, reachesExterior D (escapeEdge D U b (b / 2) ω) u}
  let q : unitInterval := ⟨3 * b / 2, by positivity, (hbPc.trans hpc).le⟩
  have hCover : (⋃ W ∈ S, F W) = univ := deleted_partition hUD
  have hCoverE : (⋃ W ∈ S, F W ∩ E) = E := by
    ext ω
    constructor
    · intro hω
      obtain ⟨_, _, h⟩ := mem_iUnion₂.mp hω
      exact h.2
    · intro hω
      obtain ⟨W, hW, h⟩ := mem_iUnion₂.mp (hCover.symm ▸ mem_univ ω)
      exact mem_iUnion₂.mpr ⟨W, hW, h, hω⟩
  have hE : MeasurableSet E := (Measurable.exists fun u => measurable_const.and
    (measurable_reachesExterior (fun a t => measurable_spreadOpened _ a t) u)).setOf.compl
  rw [endpoint_moment_split hUD]
  rw [integral_finsetSum _ (fun _ _ => (integrable_const _).indicator (measurable_deletedWeakSlice b))]
  change _ = μ.real E
  calc
    _ = ∑ W ∈ S, μ.real (F W ∩ E) := by
      refine Finset.sum_congr rfl fun W hW => ?_
      rw [integral_indicator_const _ (measurable_deletedWeakSlice b), smul_eq_mul, deletedSlice_probability b hpc]
      exact (endpoint_slice_failure b hUD (Finset.mem_filter.mp hW).2 q rfl).symm
    _ = _ := by
      have h := measureReal_biUnion_finset (μ := μ) (s := S) (f := fun W => F W ∩ E)
        (fun W hW V hV hn => (unreachedSlice_disjoint S hW hV hn).mono inter_subset_left inter_subset_left)
        (fun W _ => (labelInfo_le _ _ (deletedUniformSlice_info b)).inter hE)
      rw [hCoverE] at h
      exact h.symm

/-- Integrate the differential inequality with the integrating factor `exp (a * s)`. -/
private theorem exponential_bound {f : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn f (Icc 0 t)) (h0 : f 0 ≤ 1)
    (h : ∀ s ∈ Ioo 0 t, ∃ v : ℝ, HasDerivAt f v s ∧ a * f s ≤ -v) :
    f t ≤ Real.exp (-(a * t)) := by
  let g (s : ℝ) := Real.exp (a * s) * f s
  have hg (s : ℝ) (hs : s ∈ Ioo 0 t) : ∃ v : ℝ, HasDerivAt g v s ∧ v ≤ 0 := by
    obtain ⟨v, hv, hineq⟩ := h s hs
    have he := ((hasDerivAt_id' s).const_mul a).exp
    refine ⟨_, he.mul hv, ?_⟩
    calc
      _ = Real.exp (a * s) * (a * f s + v) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)
  have hanti : AntitoneOn g (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
    · rw [interior_Icc]
      exact fun s hs => (hg s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨v, hv, hle⟩ := hg s hs
      rwa [hv.deriv]
  have hEnd : Real.exp (a * t) * f t ≤ f 0 := by
    simpa [g] using hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hDiv : f t ≤ 1 / Real.exp (a * t) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact hEnd.trans h0)
  simpa only [one_div, Real.exp_neg] using hDiv

private theorem fewDeletedEdges_bound (hUD : U ⊆ D) {b rate : ℝ} (hb : 0 < b)
    (hhalf : (1 / 2 : ℝ) ≤ 1 - 3 * b / 2)
    (hMoment : (∫ ω, (1 - 3 * b / 2) ^ deletedTargetEdgeCount ω U b ∂weakExitLaw R D) ≤ Real.exp (-rate))
    (m : ℕ) : fewDeletedEdgesProb R D U b m ≤ Real.exp (3 * b * (m : ℝ) - rate) := by
  let μ := weakExitLaw R D
  let q := 1 - 3 * b / 2
  let f (ω : WeakExitWgt R D) := q ^ deletedTargetEdgeCount ω U b
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) hhalf
  have hqOne : q ≤ 1 := by dsimp only [q]; linarith
  have hLog : -Real.log q ≤ 3 * b := calc
    _ = Real.log q⁻¹ := (Real.log_inv q).symm
    _ ≤ q⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    _ ≤ _ := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hq]
      have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 3 * b by positivity)
      dsimp only [q]
      nlinarith only [hmul]
  have hFactor : (q ^ m)⁻¹ ≤ Real.exp (3 * b * (m : ℝ)) := by
    rw [← Real.exp_log (pow_pos hq m), ← Real.exp_neg, Real.log_pow]
    apply Real.exp_le_exp.mpr
    calc
      -(↑m * Real.log q) = -Real.log q * (m : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLog (Nat.cast_nonneg m)
  have hProb : fewDeletedEdgesProb R D U b m ≤ (∫ ω, f ω ∂μ) / q ^ m := by
    apply (le_div_iff₀ (pow_pos hq m)).mpr
    rw [mul_comm]
    calc
      _ ≤ q ^ m * μ.real {ω | q ^ m ≤ f ω} := mul_le_mul_of_nonneg_left
        (measureReal_mono fun ω (hω : deletedTargetEdgeCount ω U b < m) =>
          pow_le_pow_of_le_one hq.le hqOne hω.le) (pow_nonneg hq.le _)
      _ ≤ _ := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => pow_nonneg hq.le _)
        (integrable_endpoint_moment hUD b q) _
  calc
    _ ≤ (∫ ω, f ω ∂μ) / q ^ m := hProb
    _ ≤ Real.exp (-rate) / q ^ m := div_le_div_of_nonneg_right hMoment (pow_nonneg hq.le _)
    _ ≤ Real.exp (-rate) * Real.exp (3 * b * (m : ℝ)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hFactor (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Result 13 of the manuscript. -/
theorem weakEscape_proved : paperLemReferenceExits → paperLemWeakEscape := by
  intro referenceExits d R mf
  obtain ⟨c, hc, hReference⟩ := referenceExits d R mf
  refine ⟨c / 2, by positivity, 3, by norm_num, ?_⟩
  intro armMax c_cube absorbCoeff cut D b hb hbCut U hU hUD
  have hbPc : 3 * b / 2 < (spreadPc d R : ℝ) := by linarith [cut.b_max_bounds.2.1]
  have hTop : (spreadPc d R : ℝ) + 2 * b < 1 := by linarith [cut.b_max_bounds.2.2]
  have hpc : (spreadPc d R : ℝ) < 1 := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 3 * b / 2 := by linarith
  let Ψ := weakEscapeFailure R D U b
  let mass := b * Cap U / (1 + b * Cap U ^ capExponent d)
  let rate := b ^ (2 : ℕ) * Cap U / (1 + b * Cap U ^ capExponent d)
  let a := c * mass
  have hm : 0 ≤ mass := by
    have hCap := cap_positive mf U hU
    exact div_nonneg (mul_nonneg hb.le hCap.le) (by positivity)
  have hFlux (W : Finset (Site d)) (hUW : U ⊆ W) (_ : W ⊆ D) :
      a ≤ ∑' e : edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ,
        referenceConnection R U b W e.val.1 * referenceBondParam R U b e.val.1 e.val.2 :=
    (hReference armMax c_cube absorbCoeff cut b hb hbCut U W hU hUW).2
  have hDiff := weakEscapeFailure_differential hb hbPc hTop hUD hFlux
  have hEndpoint := weakEscapeFailure_endpoint hUD hb hbPc hpc
  have hExp : Ψ (b / 2) ≤ Real.exp (-(c / 2 * rate)) := by
    have h := exponential_bound (by positivity : 0 ≤ b / 2)
      (weakEscapeFailure_continuousOn hb hbPc hTop) (show Ψ 0 ≤ 1 from measureReal_le_one) hDiff
    convert h using 2
    dsimp only [a, mass, rate]
    ring
  change (∀ s : ℝ, 0 < s → s < b / 2 → ∃ slope : ℝ, HasDerivAt Ψ slope s ∧
      c / 2 * mass * Ψ s ≤ -slope) ∧ _
  refine ⟨?_, hEndpoint, ?_, ?_⟩
  · intro s hs hs'
    obtain ⟨v, hv, hle⟩ := hDiff s ⟨hs, hs'⟩
    exact ⟨v, hv, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : c / 2 ≤ c) hm)
      (show 0 ≤ Ψ s from measureReal_nonneg)).trans hle⟩
  · rw [neg_mul]
    exact hExp
  · intro m _
    exact fewDeletedEdges_bound hUD hb hhalf (hEndpoint.trans_le hExp) m

end MSF.Highdim
