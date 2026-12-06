import MSF.Highdim.ProofSoftFarHit

/-! The first exit of a reference connection (result 12, manuscript lines 1534–1574). -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site rad)
open scoped BigOperators Classical

open private connectedIn edgesBetween markedHitProb referenceBondParam referenceConnection
  from MSF.Highdim.StatementsA
open private cubeBonds labelInfo labelInfo_union markEvent markEvent_info markEvent_real
  measurable_reachable measurable_spreadOpened measurableSet_labelInfo spreadLaw_probability
  spreadLaw_real_inter spreadOpened_symm spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private connectionEvent_labelInfo last_departure from MSF.Highdim.ProofLocal
open private connectionEvent connection_symm fullConnection mem_ports ports separationFactor
  from MSF.Highdim.ProofTwoSoftSets
open private clusterLabels connection_event_mono far_filter_neBot kernel_pos kernel_shift
  from MSF.Highdim.ProofSoftFarHit

attribute [local instance] spreadLaw_probability

variable {d R : ℕ}

private abbrev referenceOpen (R : ℕ) (U : Finset (Site d)) (b : ℝ) (ω : SpreadWgt d R)
    (u v : Site d) : Prop :=
  spreadOpened ω (referenceBondParam R U b u v) u v

private def referenceCluster (R : ℕ) (U : Finset (Site d)) (b : ℝ) (W : Set (Site d))
    (ω : SpreadWgt d R) : Set (Site d) :=
  {x | ∃ u ∈ U, connectedIn W (referenceOpen R U b ω) u x}

private theorem referenceCluster_subset (U : Finset (Site d)) (b : ℝ) (W : Set (Site d))
    (ω : SpreadWgt d R) : referenceCluster R U b W ω ⊆ W :=
  fun _ ⟨_, _, _, hx, _⟩ => hx

private theorem referenceParam_bounds (U : Finset (Site d)) {b : ℝ} (hb : 0 ≤ b)
    (hbPc : b ≤ (spreadPc d R : ℝ)) (u v : Site d) :
    0 ≤ referenceBondParam R U b u v ∧ referenceBondParam R U b u v ≤ (spreadPc d R : ℝ) := by
  unfold referenceBondParam
  split_ifs
  · exact ⟨le_rfl, (spreadPc d R).property.1⟩
  · exact ⟨hb, hbPc⟩
  · exact ⟨(spreadPc d R).property.1, le_rfl⟩

private abbrev referenceClusterSlice (R : ℕ) (U : Finset (Site d)) (b : ℝ)
    (W C : Finset (Site d)) : Set (SpreadWgt d R) :=
  {ω | referenceCluster R U b W ω = (C : Set (Site d))}

private theorem measurable_referenceClusterSlice (U : Finset (Site d)) (b : ℝ)
    (W C : Finset (Site d)) : MeasurableSet (referenceClusterSlice R U b W C) := by
  have hMem (x : Site d) : Measurable (fun ω => x ∈ referenceCluster R U b W ω) := by
    change Measurable (fun ω => ∃ u, u ∈ U ∧ connectedIn (W : Set (Site d))
      (referenceOpen R U b ω) u x)
    exact .exists fun u => measurable_const.and (measurable_const.and (measurable_const.and
      (measurable_reachable (fun a v => measurable_const.and
        (measurable_const.and (measurable_spreadOpened _ a v))) u x)))
  simp only [referenceClusterSlice, Set.ext_iff]
  exact (Measurable.forall fun x => (hMem x).iff measurable_const).setOf

/-- A slice of the inside cluster is determined by the bonds in `W` incident to that cluster. -/
private theorem referenceClusterSlice_info (U : Finset (Site d)) (b : ℝ)
    (W C : Finset (Site d)) :
    MeasurableSet[labelInfo (clusterLabels R W C)] (referenceClusterSlice R U b W C) := by
  refine measurableSet_labelInfo (measurable_referenceClusterSlice U b W C) ?_
  intro ω η hEq hω
  change referenceCluster R U b W ω = (C : Set (Site d)) at hω
  let step (ξ : SpreadWgt d R) (u v : Site d) := u ∈ (W : Set (Site d)) ∧
    v ∈ (W : Set (Site d)) ∧ referenceOpen R U b ξ u v
  have hAgree {u v : Site d} (huC : u ∈ (C : Set (Site d))) (hu : u ∈ W) (hv : v ∈ W) :
      referenceOpen R U b ω u v ↔ referenceOpen R U b η u v := by
    refine and_congr_right fun hadj => ?_
    have he : (⟨s(u, v), hadj⟩ : SpreadBond d R) ∈ clusterLabels R W C := by
      refine ⟨?_, u, Sym2.mem_mk_left u v, huC⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · exact hv
    rw [spreadWeight_eq_label ω hadj, spreadWeight_eq_label η hadj, hEq he]
  have hForward {a x : Site d} (ha : a ∈ U) (haW : a ∈ W)
      (hp : Relation.ReflTransGen (step ω) a x) : Relation.ReflTransGen (step η) a x := by
    induction hp with
    | refl => exact .refl
    | @tail u v hpath huv ih =>
        have hu : u ∈ referenceCluster R U b W ω := ⟨a, ha, haW, huv.1, hpath⟩
        exact ih.tail ⟨huv.1, huv.2.1, (hAgree (hω ▸ hu) huv.1 huv.2.1).mp huv.2.2⟩
  have hBackward {a x : Site d} (ha : a ∈ U) (haW : a ∈ W)
      (hp : Relation.ReflTransGen (step η) a x) : Relation.ReflTransGen (step ω) a x := by
    induction hp with
    | refl => exact .refl
    | @tail u v _ huv ih =>
        have hu : u ∈ referenceCluster R U b W ω := ⟨a, ha, haW, huv.1, ih⟩
        exact ih.tail ⟨huv.1, huv.2.1, (hAgree (hω ▸ hu) huv.1 huv.2.1).mpr huv.2.2⟩
  change referenceCluster R U b W η = (C : Set (Site d))
  rw [← hω]
  ext x
  exact ⟨fun ⟨a, ha, haW, hx, hp⟩ => ⟨a, ha, haW, hx, hBackward ha haW hp⟩,
    fun ⟨a, ha, haW, hx, hp⟩ => ⟨a, ha, haW, hx, hForward ha haW hp⟩⟩

/-- The slice, exit bond, and exterior connection use three disjoint sets of labels. -/
private theorem referenceExit_slice_le {U W C : Finset (Site d)} {b : ℝ} {u v z : Site d}
    (hu : u ∈ C) (hv : v ∉ W) (ha : spreadAdj R u v)
    (hp₀ : 0 ≤ referenceBondParam R U b u v) (hp₁ : referenceBondParam R U b u v ≤ 1) :
    (spreadLaw d R).real (referenceClusterSlice R U b W C ∩
      ({ω | referenceOpen R U b ω u v} ∩ connectionEvent (C : Set (Site d))ᶜ v z)) ≤
      (spreadLaw d R).real (referenceClusterSlice R U b W C) *
        referenceBondParam R U b u v * t_c R (z - v) := by
  let e : SpreadBond d R := ⟨s(u, v), ha⟩
  let p : unitInterval := ⟨referenceBondParam R U b u v, hp₀, hp₁⟩
  let E := clusterLabels R W C
  let F := cubeBonds R (C : Set (Site d))ᶜ
  let V := markEvent {e} p
  let B := connectionEvent (R := R) (C : Set (Site d))ᶜ v z
  have hOpen : {ω | referenceOpen R U b ω u v} = V := by
    ext ω
    simp [V, markEvent, referenceOpen, spreadOpened, ha, spreadWeight_eq_label ω ha, e, p]
    rfl
  have hEF : Disjoint E F := Set.disjoint_left.mpr fun _ he hf => by
    obtain ⟨a, hae, haC⟩ := he.2
    exact (hf a hae) haC
  have heE : e ∉ E := fun he => hv (he.1 v (Sym2.mem_mk_right u v))
  have heF : e ∉ F := fun he => (he u (Sym2.mem_mk_left u v)) hu
  have hV : MeasurableSet[labelInfo ({e} : Set (SpreadBond d R))] V := by
    rw [← Finset.coe_singleton]
    exact markEvent_info {e} p
  have hB : MeasurableSet[labelInfo F] B := connectionEvent_labelInfo _ _ _ _
  have hVB : MeasurableSet[labelInfo ({e} ∪ F)] (V ∩ B) := by
    rw [labelInfo_union]
    exact ((le_sup_left : labelInfo ({e} : Set (SpreadBond d R)) ≤ _) _ hV).inter
      ((le_sup_right : labelInfo F ≤ _) _ hB)
  have hProb : (spreadLaw d R).real V = referenceBondParam R U b u v := by
    change (spreadLaw d R).real (markEvent {e} p) = (p : ℝ)
    rw [markEvent_real]
    simp
  have hDis : Disjoint E ({e} ∪ F) := disjoint_union_right.mpr
    ⟨Set.disjoint_singleton_right.mpr heE, hEF⟩
  change (spreadLaw d R).real (_ ∩ (_ ∩ B)) ≤ _
  rw [hOpen, spreadLaw_real_inter hDis (referenceClusterSlice_info U b W C) hVB,
    spreadLaw_real_inter (Set.disjoint_singleton_left.mpr heF) hV hB, hProb, ← mul_assoc,
    ← fullConnection (R := R) v z]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (connection_event_mono (subset_univ _) v z))
    (mul_nonneg measureReal_nonneg hp₀)

private theorem finite_referenceExits (R : ℕ) (W : Finset (Site d)) :
    (edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ).Finite := by
  have hEq : edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ =
      (ports R W (W : Set (Site d))ᶜ : Set (Site d × Site d)) := Set.ext fun _ => mem_ports.symm
  rw [hEq]
  exact Finset.finite_toSet _

/-- Taking the last departure from the inside cluster gives an exit from `W`.
The remaining path avoids the cluster, so its labels are still independent of the slice. -/
private theorem reference_first_exit {U W : Finset (Site d)} {b : ℝ} (hUW : U ⊆ W)
    (hb : 0 ≤ b) (hbPc : b ≤ (spreadPc d R : ℝ)) {z : Site d} (hz : z ∉ W) :
    referenceConnection R U b univ z ≤
      ∑' e : edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ,
        referenceConnection R U b W e.val.1 * referenceBondParam R U b e.val.1 e.val.2 *
          t_c R (z - e.val.2) := by
  let μ := spreadLaw d R
  let exits := edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ
  let exitFintype : Fintype exits := (finite_referenceExits R W).fintype
  let slices (e : exits) := W.powerset.filter fun C => e.val.1 ∈ C
  let crossing (e : exits) (C : Finset (Site d)) := referenceClusterSlice R U b W C ∩
    ({ω | referenceOpen R U b ω e.val.1 e.val.2} ∩ connectionEvent (C : Set (Site d))ᶜ e.val.2 z)
  let B (e : exits) := ⋃ C ∈ slices e, crossing e C
  have hCover : {ω | z ∈ referenceCluster R U b univ ω} ⊆ ⋃ e : exits, B e := by
    rintro ω ⟨x, hx, _, _, hPath⟩
    let K := referenceCluster R U b W ω
    have hxK : x ∈ K := ⟨x, hx, hUW hx, hUW hx, .refl⟩
    have hzK : z ∉ K := fun h => hz (referenceCluster_subset U b W ω h)
    obtain ⟨u, hu, v, hv, huv, hSuffix⟩ :=
      last_departure (Q := univ) (S := K) hPath hxK ⟨mem_univ _, hzK⟩
    obtain ⟨a, ha, haW, huW, hPrefix⟩ := hu.1
    have hvW : v ∉ W := fun h => hv.2 ⟨a, ha, haW, h, hPrefix.tail ⟨huW, h, huv⟩⟩
    let e : exits := ⟨(u, v), huW, hvW, huv.1⟩
    let C := W.filter (· ∈ K)
    have hC : (C : Set (Site d)) = K := by
      ext y
      exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨referenceCluster_subset U b W ω h, h⟩⟩
    have huC : u ∈ (C : Set (Site d)) := hC.symm ▸ hu.1
    have hSlice : C ∈ slices e := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), huC⟩
    refine mem_iUnion.mpr ⟨e, mem_iUnion₂.mpr ⟨C, hSlice, hC.symm, huv, ?_⟩⟩
    change connectedIn (C : Set (Site d))ᶜ (spreadOpened ω (spreadPc d R : ℝ)) v z
    rw [hC]
    refine ⟨hv.2, hzK, hSuffix.mono ?_ _ _⟩
    rintro a t ⟨ha, ht, hOpen⟩
    exact ⟨ha.2, ht.2, hOpen.1, hOpen.2.trans (referenceParam_bounds U hb hbPc a t).2⟩
  change μ.real {ω | z ∈ referenceCluster R U b univ ω} ≤ ∑' e : exits, _
  rw [tsum_fintype]
  refine (measureReal_mono hCover).trans ((measureReal_iUnion_fintype_le B).trans ?_)
  refine Finset.sum_le_sum fun e _ => ?_
  have hMass : ∑ C ∈ slices e, μ.real (referenceClusterSlice R U b W C) ≤
      referenceConnection R U b W e.val.1 := by
    have hDis : (↑(slices e) : Set (Finset (Site d))).PairwiseDisjoint
        (fun C => referenceClusterSlice R U b W C) := by
      intro C _ D _ hne
      refine Set.disjoint_left.mpr fun ω hC hD => hne (Finset.coe_injective ?_)
      exact (show referenceCluster R U b W ω = (C : Set (Site d)) from hC).symm.trans hD
    rw [← measureReal_biUnion_finset hDis (fun C _ => measurable_referenceClusterSlice U b W C)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    obtain ⟨C, hSlice, hC⟩ := mem_iUnion₂.mp hω
    change e.val.1 ∈ referenceCluster R U b W ω
    rw [show referenceCluster R U b W ω = (C : Set (Site d)) from hC]
    exact (Finset.mem_filter.mp hSlice).2
  let p := referenceBondParam R U b e.val.1 e.val.2
  have hp : 0 ≤ p ∧ p ≤ (spreadPc d R : ℝ) := referenceParam_bounds U hb hbPc _ _
  calc
    μ.real (B e) ≤ ∑ C ∈ slices e, μ.real (crossing e C) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ C ∈ slices e, μ.real (referenceClusterSlice R U b W C) * p * t_c R (z - e.val.2) := by
      refine Finset.sum_le_sum fun C hC => ?_
      exact referenceExit_slice_le (Finset.mem_filter.mp hC).2 e.property.2.1 e.property.2.2
        hp.1 (hp.2.trans (spreadPc d R).property.2)
    _ = (∑ C ∈ slices e, μ.real (referenceClusterSlice R U b W C)) * p * t_c R (z - e.val.2) := by
      simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass hp.1) measureReal_nonneg

/-- From outside `U`, a reference connection reaches `U` through a marked boundary bond. -/
private theorem referenceConnection_eq_marked {U : Finset (Site d)} {b : ℝ} {z : Site d}
    (hz : z ∉ U) : referenceConnection R U b univ z = markedHitProb R U b z := by
  unfold referenceConnection markedHitProb
  apply congrArg (spreadLaw d R).real
  ext ω
  constructor
  · rintro ⟨x, hx, _, _, hPath⟩
    obtain ⟨u, hu, v, hv, huv, hp⟩ :=
      last_departure (Q := univ) (S := (U : Set (Site d))) hPath hx ⟨mem_univ _, hz⟩
    have huU : u ∈ U := hu.1
    have hvU : v ∉ U := hv.2
    have hEdge : spreadOpened ω b u v := by
      simpa [referenceBondParam, huU, hvU] using huv
    have hPath' : ω ∈ connectionEvent (U : Set (Site d))ᶜ v z := by
      refine ⟨hvU, hz, hp.mono ?_ _ _⟩
      rintro a t ⟨ha, ht, h⟩
      have haU : a ∉ U := ha.2
      have htU : t ∉ U := ht.2
      exact ⟨haU, htU, by simpa [referenceBondParam, haU, htU] using h⟩
    obtain ⟨ha, hLabel⟩ := spreadOpened_symm hEdge
    exact ⟨v, hvU, u, huU, ha, hLabel, connection_symm hPath'⟩
  · rintro ⟨v, hv, u, hu, ha, hLabel, hPath⟩
    have hEdge : referenceOpen R U b ω u v := by
      have h := spreadOpened_symm (show spreadOpened ω b v u from ⟨ha, hLabel⟩)
      simpa [referenceOpen, referenceBondParam, hu, hv] using h
    have hRev : ω ∈ connectionEvent (U : Set (Site d))ᶜ v z :=
      connection_symm (show ω ∈ connectionEvent (U : Set (Site d))ᶜ z v from hPath)
    refine ⟨u, hu, mem_univ _, mem_univ _,
      Relation.ReflTransGen.head ⟨mem_univ _, mem_univ _, hEdge⟩ (hRev.2.2.mono ?_ _ _)⟩
    rintro a t ⟨ha, ht, h⟩
    have haU : a ∉ U := ha
    have htU : t ∉ U := ht
    exact ⟨mem_univ _, mem_univ _, by simpa [referenceBondParam, haU, htU] using h⟩

/-- Result 12 of the manuscript. -/
theorem referenceExits_proved : paperLemReferenceExits := by
  intro d R mf
  obtain ⟨c, hc, hSoft⟩ := softFarHit_proved d R mf
  obtain ⟨a, C, ha, hC, hCritical⟩ := mf.bounds
  let M := C * separationFactor d
  have hM : 0 < M := mul_pos (ha.trans_le hC) (by unfold separationFactor; positivity)
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega)
  refine ⟨c / M, div_pos hc hM, ?_⟩
  intro armMax c_cube absorbCoeff cut b hb hbCut U W hU hUW
  have hbPc : b ≤ (spreadPc d R : ℝ) := by linarith [cut.b_max_bounds.1, cut.b_max_bounds.2.1]
  have hbOne : b ≤ 1 := hbPc.trans (spreadPc d R).property.2
  dsimp only
  refine ⟨fun z hz => reference_first_exit hUW hb.le hbPc hz, ?_⟩
  let exits := edgesBetween R (W : Set (Site d)) (W : Set (Site d))ᶜ
  let exitFintype : Fintype exits := (finite_referenceExits R W).fintype
  let weight (e : exits) := referenceConnection R U b W e.val.1 *
    referenceBondParam R U b e.val.1 e.val.2
  let Φ := ∑' e : exits, weight e
  let T := (ports R W (W : Set (Site d))ᶜ).image Prod.snd
  let l := comap (fun z : {z : Site d // z ∉ U} => rad z.val) atTop
  have hNeBot : NeBot l := far_filter_neBot (by have := mf.dim_gt_six; omega) U
  have hRad : Tendsto (fun z : {z : Site d // z ∉ U} => rad z.val) l atTop := tendsto_comap
  have hUpper : ∀ᶠ z : {z : Site d // z ∉ U} in l,
      markedHitProb R U b z.val / k 2 z.val ≤ M * Φ := by
    filter_upwards [hRad.eventually (eventually_ge_atTop (max (W.sup rad + 1) (2 * T.sup rad)))]
      with z hz
    have hzW : z.val ∉ W := by
      intro h
      have hLe := Finset.le_sup (f := rad) h
      have hLt := (le_max_left (W.sup rad + 1) (2 * T.sup rad)).trans hz
      omega
    have hzT := (le_max_right (W.sup rad + 1) (2 * T.sup rad)).trans hz
    rw [← referenceConnection_eq_marked z.property]
    apply (div_le_iff₀ (kernel_pos z.val)).mpr
    refine (reference_first_exit hUW hb.le hbPc hzW).trans ?_
    change (∑' e : exits, weight e * t_c R (z.val - e.val.2)) ≤ M * Φ * k 2 z.val
    dsimp only [Φ]
    rw [tsum_fintype, tsum_fintype]
    calc
      _ ≤ ∑ e : exits, weight e * (M * k 2 z.val) := by
        refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_
          (mul_nonneg measureReal_nonneg (referenceParam_bounds U hb.le hbPc _ _).1)
        let v : T := ⟨e.val.2, Finset.mem_image.mpr ⟨e.val, mem_ports.mpr e.property, rfl⟩⟩
        refine (hCritical (z.val - e.val.2)).2.trans ?_
        change C * k 2 (z.val - v.val) ≤ M * k 2 z.val
        simpa only [M, mul_assoc] using
          mul_le_mul_of_nonneg_left (kernel_shift hd hzT v).2 (ha.trans_le hC).le
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hLim : liminf (fun z : {z : Site d // z ∉ U} => markedHitProb R U b z.val / k 2 z.val) l ≤
      M * Φ := by
    refine liminf_le_of_le (isBoundedUnder_of ⟨0, fun z =>
      div_nonneg measureReal_nonneg (kernel_pos z.val).le⟩) ?_
    intro lower hLower
    obtain ⟨_, hl, hu⟩ := (hLower.and hUpper).exists
    exact hl.trans hu
  change c / M * _ ≤ Φ
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hM).mpr ((hSoft U hU b hb hbOne).trans (hLim.trans_eq (mul_comm _ _)))

end MSF.Highdim
