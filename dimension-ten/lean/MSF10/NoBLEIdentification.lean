import MSF10.ClassicalLaceIdentity

/-! The percolation kernels in Fitzner–van der Hofstad v2, Proposition 2.1 and §3. -/

noncomputable section

namespace MSF10.NoBLE

open Function MeasureTheory Set
open ProbabilityTheory (Indep_iff)
open MSF.Highdim (spreadAdj spreadGraph spreadLaw SpreadBond SpreadWgt)
open WP2 (Site)
open scoped Classical ENNReal

open private step opposite from MSF10.InputDefinitions
open private Open Reach Via NoCut C edge head tail open_measurable
  measure_open_connection line CuttingEvent clusterSlice clusterSlice_measurable
  noCutSlice noCutSlice_measurable clusterSlice_stable noCut_congr_cluster exposedBonds
  exteriorEvent avoids_measurable opened_congr pivot_iff_exterior tail_in_cluster cluster_subset
  cluster_finite noCut_measurable cutting_measurable cutting_partition cutting_disjoint noCut_iff
  open_edge_iff avoids within via_iff
  from MSF10.ClassicalLaceIdentity
open private exteriorBonds directedStepEquiv openBondEvent openBond_info openBond_real
  from MSF10.PivotalIdentity
open private unitStep_iff_signed unitSteps tau_nonneg from MSF10.Subcritical
open private adj_sub from MSF10.OdeBlock
open private measurable_reachable spreadLaw_probability labelInfo labelInfo_union
  measurableSet_labelInfo spreadLaw_indep_labels from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

private abbrev Sites := Site dd
private abbrev OrientedBond := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)
private abbrev Labels := SpreadWgt dd 1
private abbrev UnorientedBond := SpreadBond dd 1
private abbrev law := spreadLaw dd 1

private theorem step_adj (x : Sites) (κ : Direction) : spreadAdj 1 x (x + step κ) := by
  apply (adj_sub _ _).mpr
  rw [add_sub_cancel_left]
  obtain ⟨i, b⟩ := κ
  apply unitStep_iff_signed.mpr
  cases b
  · exact ⟨i, 1, Or.inl rfl, rfl⟩
  · exact ⟨i, -1, Or.inr rfl, by simp [step, basisSite, ← Pi.single_neg]⟩

private def outgoing (x : Sites) (κ : Direction) : OrientedBond :=
  ⟨(x, x + step κ), step_adj x κ⟩

private theorem step_opposite (κ : Direction) : step (opposite κ) = -step κ := by
  obtain ⟨i, b⟩ := κ
  cases b <;> simp [step, opposite]

private def incoming (x : Sites) (κ : Direction) : OrientedBond :=
  ⟨(x, x - step κ), by
    change spreadAdj 1 x (x - step κ)
    simpa only [step_opposite, sub_eq_add_neg] using step_adj x (opposite κ)⟩

/-- Encode the open status at `p` as a zero label and the closed status as a one label.
Testing the resulting labels at zero implements the deletion of `B` for every configuration. -/
private def deletedLabels (p : ℝ) (B : Set UnorientedBond) (ω : Labels) : Labels :=
  fun e => if e ∉ B ∧ (ω e : ℝ) ≤ p then 0 else 1

/-- The start and through set for a single expectation in Lemma 3.3, together with the
vertices whose incident bonds are vacant and any extra deleted bonds at the start. -/
private structure CutState where
  start : Sites
  through : Set Sites
  isolated : Set Sites
  extraDeleted : Set UnorientedBond

private def CutState.deleted (s : CutState) : Set UnorientedBond :=
  (exteriorBonds s.isolated)ᶜ ∪ s.extraDeleted

private def CutState.labels (s : CutState) (p : ℝ) (ω : Labels) : Labels :=
  deletedLabels p s.deleted ω

/-- The next `E′` event uses the current deleted-bond cluster, enlarged by the isolated
vertices. The next configuration has all bonds incident to the tail of `e` vacant.
This is the update of Fitzner–van der Hofstad v2, Lemma 3.3, (3.20)–(3.21), (3.26)–(3.33). -/
private def CutState.afterCluster (s : CutState) (e : OrientedBond) (S : Set Sites) : CutState where
  start := head e
  through := S ∪ s.isolated
  isolated := {tail e}
  extraDeleted := ∅

private def CutState.afterCut (s : CutState) (p : ℝ) (e : OrientedBond) (ω : Labels) : CutState :=
  s.afterCluster e (C 0 (s.labels p ω) e s.start)

/-- The combined cut indicator in (3.22)–(3.25). The selected bond is retained by the
current deletion, its tail has the `E′` connection, and its head lies outside the cut set.
The opening probability of the selected bond is inserted by `cutAlong`. -/
private def cutAllowed (p : ℝ) (s : CutState) (e : OrientedBond) (ω : Labels) : Prop :=
  edge e ∉ s.deleted ∧ NoCut 0 (s.labels p ω) s.through s.start (tail e) ∧
    head e ∉ (s.afterCut p e ω).through

private abbrev Kernel := CutState → Sites → ℝ≥0∞

/-- Take the current expectation, advance across the cut, and evaluate `K` in the new state.
Every terminal probability or further cut in `K` uses a fresh copy of the label law. -/
private def cutAlong (p : ℝ) (K : Kernel) (s : CutState) (e : OrientedBond) (x : Sites) : ℝ≥0∞ :=
  ENNReal.ofReal p * ∫⁻ ω, (if cutAllowed p s e ω then K (s.afterCut p e ω) x else 0) ∂law

private def cutStep (p : ℝ) (K : Kernel) (s : CutState) (x : Sites) : ℝ≥0∞ :=
  ∑' e : OrientedBond, cutAlong p K s e x

/-- The terminal probability in `Ξ` of (3.23), (3.27) and (3.31). -/
private def xiEvent (p : ℝ) (s : CutState) (x : Sites) : ℝ≥0∞ :=
  law {ω | NoCut 0 (s.labels p ω) s.through s.start x}

/-- The terminal probability in `Ψ` of (3.24), (3.28) and (3.32).
The prospective bond from `x` to `x - e_κ` has no factor `p` until the next cut. -/
private def psiEvent (p : ℝ) (κ : Direction) (s : CutState) (x : Sites) : ℝ≥0∞ :=
  law {ω | cutAllowed p s (incoming x κ) ω}

/-- The terminal connection through the cut set in the signed remainder of (3.25),
(3.29) and (3.33). The state's deletion is in force for this event. -/
private def throughEvent (p : ℝ) (s : CutState) (x : Sites) : ℝ≥0∞ :=
  law {ω | Via 0 (s.labels p ω) s.through s.start x}

private def initialState : CutState := ⟨0, {0}, ∅, ∅⟩

private def directedState (ι : Direction) : CutState :=
  ⟨0, {step ι}, ∅, {edge (outgoing 0 ι)}⟩

private def xiKernel (p : ℝ) (n : ℕ) : Kernel := (cutStep p)^[n] (xiEvent p)

private def psiKernel (p : ℝ) (n : ℕ) (κ : Direction) : Kernel :=
  (cutStep p)^[n] (psiEvent p κ)

private def remainderKernel (p : ℝ) (m : ℕ) : Kernel := (cutStep p)^[m + 1] (throughEvent p)

private def directedKernel (p : ℝ) (K : ℕ → Kernel) (n : ℕ) (ι : Direction) (x : Sites) : ℝ≥0∞ :=
  K n (directedState ι) x +
    match n with
    | 0 => 0
    | n + 1 => cutAlong p (K n) initialState (outgoing 0 ι) x

/-- [PROPOSITION] The percolation NoBLE kernels of Fitzner–van der Hofstad v2,
Proposition 2.1, (3.41)–(3.44) and (3.53)–(3.57).
The sign of the second directed remainder term follows the subtraction in (3.50).
After order `m + 1` both unsigned terms carry the common sign `(-1) ^ (m + 2)`. -/
def percolationCoefficients (p : ℝ) : Coefficients where
  xi n x := if n = 0 ∧ x = 0 then 0 else (xiKernel p n initialState x).toReal
  directedXi n ι x := (directedKernel p (xiKernel p) n ι x).toReal
  psi n κ x := if n = 0 ∧ x = 0 then 0 else (p / mu p) * (psiKernel p n κ initialState x).toReal
  pi n ι κ x := p * (directedKernel p (fun m => psiKernel p m κ) n ι x).toReal
  remainder m x := (-1 : ℝ) ^ (m + 1) * (remainderKernel p m initialState x).toReal
  directedRemainder m ι x := (-1 : ℝ) ^ (m + 1) *
    (directedKernel p (remainderKernel p) m ι x).toReal

private theorem deletedLabels_open_iff (p : unitInterval) (B : Set UnorientedBond) (ω : Labels)
    (a b : Sites) : Open 0 (deletedLabels p B ω) a b ↔
      ∃ h : (spreadGraph dd 1).Adj a b,
        (⟨s(a, b), h⟩ : UnorientedBond) ∉ B ∧ ω ⟨s(a, b), h⟩ ≤ p := by
  apply exists_congr
  intro h
  change (if (⟨s(a, b), h⟩ : UnorientedBond) ∉ B ∧ (ω ⟨s(a, b), h⟩ : ℝ) ≤ p
    then (0 : unitInterval) else 1) ≤ 0 ↔ _
  split
  · rename_i hOpen
    exact iff_of_true le_rfl hOpen
  · rename_i hClosed
    exact iff_of_false (not_le_of_gt (by norm_num : (0 : unitInterval) < 1)) hClosed

private theorem deletedLabels_open (p : unitInterval) (B : Set UnorientedBond) (ω : Labels)
    (a b : Sites) : Open 0 (deletedLabels p B ω) a b → Open p ω a b := by
  intro h
  obtain ⟨hab, _, hopen⟩ := (deletedLabels_open_iff p B ω a b).mp h
  exact ⟨hab, hopen⟩

private theorem deletedLabels_measurable (p : ℝ) (B : Set UnorientedBond) :
    Measurable (deletedLabels p B) := by
  apply measurable_pi_iff.mpr
  intro e
  exact Measurable.ite (measurable_const.and
    ((measurable_subtype_coe.comp (measurable_pi_apply e)).le' measurable_const)).setOf
    measurable_const measurable_const

private theorem deletedLabels_eqOn (p : ℝ) (B : Set UnorientedBond) {ω η : Labels}
    {E : Set UnorientedBond} (h : EqOn ω η E) :
    EqOn (deletedLabels p B ω) (deletedLabels p B η) E := fun e he => by
  simp only [deletedLabels, h he]

private theorem openEdge_deletedLabels (p : unitInterval) (s : CutState) (e : OrientedBond)
    (ω : Labels) : s.labels p ω ∈ openBondEvent 0 (edge e) ↔
      edge e ∉ s.deleted ∧ ω ∈ openBondEvent p (edge e) := by
  change (s.labels p ω (edge e) : ℝ) ≤ 0 ↔ _
  unfold CutState.labels deletedLabels
  by_cases he : edge e ∉ s.deleted ∧ (ω (edge e) : ℝ) ≤ p
  · rw [ite_eq_left he]
    exact iff_of_true (show (0 : ℝ) ≤ 0 from le_rfl) he
  · rw [ite_eq_right he]
    exact iff_of_false (show ¬ (1 : ℝ) ≤ 0 by norm_num) he

/-- [PROVED] The deleted-bond version of the cutting-slice factorization in
Fitzner–van der Hofstad v2, Lemma 3.5, (3.17)–(3.18). For a specified deleted-bond
cluster, the event at the tail, the open cut bond, and the exterior path use disjoint
sets of labels. The exterior configuration retains the current deterministic deletion. -/
private theorem measure_deleted_cut_slice (p : unitInterval) (s : CutState)
    (e : OrientedBond) (x : Sites) (S : Finset Sites) (he : edge e ∉ s.deleted) :
    law (s.labels p ⁻¹' (clusterSlice 0 s.start e S ∩ CuttingEvent 0 s.through s.start x e)) =
      ENNReal.ofReal (p : ℝ) * (law (s.labels p ⁻¹' noCutSlice 0 s.through s.start e S) *
        law (s.labels p ⁻¹' exteriorEvent 0 S (head e) x)) := by
  let L := s.labels p
  let N := L ⁻¹' noCutSlice 0 s.through s.start e S
  let E := openBondEvent p (edge e)
  let O := L ⁻¹' exteriorEvent 0 S (head e) x
  have hSet : L ⁻¹' (clusterSlice 0 s.start e S ∩ CuttingEvent 0 s.through s.start x e) =
      (E ∩ N) ∩ O := by
    ext ω
    constructor
    · rintro ⟨hs, hn, hp⟩
      have hv : head e ∉ C 0 (L ω) e s.start := fun h => hp.2.2.2 (h.trans hp.2.2.1)
      obtain ⟨hOpen, hExt⟩ := (pivot_iff_exterior hs (hs ▸ hp.2.1) (hs ▸ hv)).mp hp
      exact ⟨⟨((openEdge_deletedLabels p s e ω).mp hOpen).2, hs, hn⟩, hExt⟩
    · rintro ⟨⟨hOpen, hs, hn⟩, hExt⟩
      have hv : head e ∉ C 0 (L ω) e s.start :=
        (hs : C 0 (L ω) e s.start = (S : Set Sites)).symm ▸ hExt.1
      have hu := tail_in_cluster hv hn.1.1
      exact ⟨hs, hn, (pivot_iff_exterior hs (hs ▸ hu) hExt.1).mpr
        ⟨(openEdge_deletedLabels p s e ω).mpr ⟨he, hOpen⟩, hExt⟩⟩
  change law (L ⁻¹' _) = ENNReal.ofReal (p : ℝ) * (law N * law O)
  rw [hSet]
  have hP : law E = ENNReal.ofReal (p : ℝ) := by
    rw [← openBond_real (p := (p : ℝ)) p.property (edge e), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top law E)]
  by_cases hv : head e ∈ (S : Set Sites)
  · have hEmpty : O = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h => h.1 hv
    simp [hEmpty]
  by_cases hu : tail e ∈ (S : Set Sites)
  · have hN : MeasurableSet[labelInfo (exposedBonds e S)] N := by
      refine measurableSet_labelInfo ((noCutSlice_measurable 0 _ _ _ _).preimage
        (deletedLabels_measurable p s.deleted)) ?_
      intro ω η hEq ⟨hω, hNo⟩
      have hLabels := deletedLabels_eqOn p s.deleted hEq
      have hη := clusterSlice_stable hLabels hω
      exact ⟨hη, (noCut_congr_cluster hω hη hv hu hLabels).mp hNo⟩
    have hO : MeasurableSet[labelInfo (exteriorBonds (S : Set Sites))] O := by
      refine measurableSet_labelInfo ((avoids_measurable 0 (S : Set Sites) _ _).setOf.preimage
        (deletedLabels_measurable p s.deleted)) ?_
      intro ω η hEq ⟨ha, hb, hr⟩
      refine ⟨ha, hb, hr.mono (fun z w hz => ⟨?_, hz.2⟩) _ _⟩
      refine (opened_congr (p := 0) (deletedLabels_eqOn p s.deleted hEq) fun h t ht => ?_).mp hz.1
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact hz.2.1
      · exact hz.2.2
    have hE : MeasurableSet[labelInfo ({edge e} : Set UnorientedBond)] E := openBond_info _ _
    have hd₁ : Disjoint ({edge e} : Set UnorientedBond) (exposedBonds e S) := by
      rw [Set.disjoint_singleton_left]
      exact fun h => h.2 (mem_singleton _)
    have hd₂ : Disjoint (({edge e} : Set UnorientedBond) ∪ exposedBonds e S)
        (exteriorBonds (S : Set Sites)) := by
      refine disjoint_union_left.mpr ⟨Set.disjoint_singleton_left.mpr ?_, ?_⟩
      · exact fun h => h (tail e) (Sym2.mem_mk_left _ _) hu
      · exact Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.1 h₂
    have hEN : MeasurableSet[labelInfo (({edge e} : Set UnorientedBond) ∪ exposedBonds e S)]
        (E ∩ N) := by
      rw [labelInfo_union]
      exact ((le_sup_left : labelInfo ({edge e} : Set UnorientedBond) ≤ _) _ hE).inter
        ((le_sup_right : labelInfo (exposedBonds e S) ≤ _) _ hN)
    rw [(Indep_iff ..).mp (spreadLaw_indep_labels hd₂) _ _ hEN hO,
      (Indep_iff ..).mp (spreadLaw_indep_labels hd₁) _ _ hE hN, hP, mul_assoc]
  · have hEmpty : N = ∅ := eq_empty_iff_forall_notMem.mpr fun ω ⟨hs, hn⟩ => by
      have hout : head e ∉ C 0 (L ω) e s.start :=
        (hs : C 0 (L ω) e s.start = (S : Set Sites)).symm ▸ hv
      exact hu (hs ▸ tail_in_cluster hout hn.1.1)
    simp [hEmpty]

private theorem deletedCluster_finite {p : unitInterval} (hτ : Summable (tau p)) :
    ∀ᵐ ω ∂law, ∀ (s : CutState) (e : OrientedBond), (C 0 (s.labels p ω) e s.start).Finite := by
  filter_upwards [cluster_finite hτ] with ω hω s e
  exact (hω _).subset fun z hz => (cluster_subset 0 (s.labels p ω) e s.start hz).mono
    (deletedLabels_open p s.deleted ω) _ z

private theorem lintegral_deletedClusterSlices {p : unitInterval} (hτ : Summable (tau p))
    (s : CutState) (e : OrientedBond) {E : Set Labels} (hE : MeasurableSet E)
    (F : Set Sites → ℝ≥0∞) :
    (∫⁻ ω, E.indicator (fun η => F (C 0 (s.labels p η) e s.start)) ω ∂law) =
      ∑' S : Finset Sites, F S * law ((s.labels p ⁻¹' clusterSlice 0 s.start e S) ∩ E) := by
  let slice (S : Finset Sites) := (s.labels p ⁻¹' clusterSlice 0 s.start e S) ∩ E
  let term (S : Finset Sites) := (slice S).indicator (fun _ : Labels => F S)
  have hSlice (S : Finset Sites) : MeasurableSet (slice S) :=
    ((clusterSlice_measurable 0 _ _ _).preimage (deletedLabels_measurable p s.deleted)).inter hE
  have hAe : E.indicator (fun ω => F (C 0 (s.labels p ω) e s.start)) =ᵐ[law]
      fun ω => ∑' S, term S ω := by
    filter_upwards [deletedCluster_finite hτ] with ω hω
    by_cases h : ω ∈ E
    · let hFin := hω s e
      have hMem : ω ∈ slice hFin.toFinset := ⟨hFin.coe_toFinset.symm, h⟩
      rw [indicator_of_mem h, tsum_eq_single hFin.toFinset]
      · rw [show term hFin.toFinset ω = F (hFin.toFinset : Set Sites) from
          indicator_of_mem hMem _, hFin.coe_toFinset]
      · intro S hS
        refine indicator_of_notMem ?_ _
        intro hz
        exact hS (Finset.coe_injective ((show C 0 (s.labels p ω) e s.start = (S : Set Sites)
          from hz.1).symm.trans hFin.coe_toFinset.symm))
    · simp [h, term, slice]
  rw [lintegral_congr_ae hAe, lintegral_tsum (fun S => (measurable_const.indicator (hSlice S)).aemeasurable)]
  exact tsum_congr fun S => lintegral_indicator_const (hSlice S) _

private theorem measure_deleted_cut {p : unitInterval} (hτ : Summable (tau p))
    (s : CutState) (e : OrientedBond) (x : Sites) (he : edge e ∉ s.deleted) :
    law (s.labels p ⁻¹' CuttingEvent 0 s.through s.start x e) = ENNReal.ofReal (p : ℝ) *
      ∫⁻ ω, (s.labels p ⁻¹' {η | NoCut 0 η s.through s.start (tail e)}).indicator
        (fun η => law (s.labels p ⁻¹' exteriorEvent 0 (C 0 (s.labels p η) e s.start) (head e) x)) ω ∂law := by
  let E := s.labels p ⁻¹' CuttingEvent 0 s.through s.start x e
  let N := s.labels p ⁻¹' {η | NoCut 0 η s.through s.start (tail e)}
  have hE : MeasurableSet E :=
    (cutting_measurable 0 _ _ _ _).preimage (deletedLabels_measurable p s.deleted)
  have hN : MeasurableSet N := (noCut_measurable 0 _ _ _).setOf.preimage
    (deletedLabels_measurable p s.deleted)
  have hSum := lintegral_deletedClusterSlices hτ s e hE (fun _ => 1)
  rw [lintegral_indicator_const hE, one_mul] at hSum
  change law E = ENNReal.ofReal (p : ℝ) * ∫⁻ ω, N.indicator _ ω ∂law
  rw [hSum, lintegral_deletedClusterSlices hτ s e hN
    (fun S => law (s.labels p ⁻¹' exteriorEvent 0 S (head e) x)), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun S => ?_
  simpa only [one_mul, E, N, noCutSlice, Set.preimage_inter] using
    (measure_deleted_cut_slice p s e x S he).trans (congrArg (ENNReal.ofReal (p : ℝ) * ·) (mul_comm _ _))

private theorem measure_deleted_cutting_partition {p : unitInterval} (hτ : Summable (tau p))
    (s : CutState) (x : Sites) : throughEvent p s x = xiEvent p s x +
      ∑' e : OrientedBond, law (s.labels p ⁻¹' CuttingEvent 0 s.through s.start x e) := by
  let L := s.labels p
  let N := L ⁻¹' {ω | NoCut 0 ω s.through s.start x}
  let E (e : OrientedBond) := L ⁻¹' CuttingEvent 0 s.through s.start x e
  have hAe : {ω | Via 0 (L ω) s.through s.start x} =ᵐ[law] (N ∪ ⋃ e, E e) := by
    filter_upwards [cluster_finite hτ] with ω hω
    have hFin : {z | Reach (Open 0 (L ω)) s.start z}.Finite :=
      (hω s.start).subset fun z hz => hz.mono (deletedLabels_open p s.deleted ω) _ z
    apply propext
    simpa only [N, E, mem_union, mem_iUnion, mem_ofPred_eq, mem_preimage] using
      cutting_partition s.through s.start x hFin
  have hMeas (e : OrientedBond) : MeasurableSet (E e) :=
    (cutting_measurable 0 _ _ _ _).preimage (deletedLabels_measurable p s.deleted)
  have hDisj : Disjoint N (⋃ e, E e) := by
    refine Set.disjoint_left.mpr fun ω hN hE => ?_
    obtain ⟨e, he⟩ := mem_iUnion.mp hE
    exact ((noCut_iff 0 (L ω) _ _ _).mp hN).2 ⟨e, he.2, he.1.1⟩
  have hPairwise : Pairwise (Disjoint on E) := fun e f h =>
    (cutting_disjoint 0 s.through s.start x h).preimage L
  change law {ω | Via 0 (L ω) s.through s.start x} = law N + _
  rw [measure_congr hAe, measure_union hDisj (.iUnion hMeas), measure_iUnion hPairwise hMeas]

private theorem deleted_cut_eq_exterior {p : unitInterval} (hτ : Summable (tau p))
    (s : CutState) (e : OrientedBond) (x : Sites) :
    law (s.labels p ⁻¹' CuttingEvent 0 s.through s.start x e) = ENNReal.ofReal (p : ℝ) *
      ∫⁻ ω, (if cutAllowed p s e ω then
        law (s.labels p ⁻¹' exteriorEvent 0 (C 0 (s.labels p ω) e s.start) (head e) x)
        else 0) ∂law := by
  by_cases he : edge e ∉ s.deleted
  · rw [measure_deleted_cut hτ s e x he]
    congr 1
    apply lintegral_congr
    intro ω
    let S := C 0 (s.labels p ω) e s.start
    have hIso : head e ∉ s.isolated := fun h =>
      he (Or.inl fun hext => hext (head e) (Sym2.mem_mk_right _ _) h)
    have hGuard : head e ∉ (s.afterCut p e ω).through ↔ head e ∉ S := by
      change head e ∉ S ∪ s.isolated ↔ _
      simp [hIso]
    by_cases hN : NoCut 0 (s.labels p ω) s.through s.start (tail e)
    · rw [Set.indicator_of_mem (show ω ∈ s.labels p ⁻¹' {η | NoCut 0 η s.through s.start (tail e)}
        from hN)]
      change law (s.labels p ⁻¹' exteriorEvent 0 S (head e) x) = _
      by_cases hS : head e ∈ S
      · have hEmpty : s.labels p ⁻¹' exteriorEvent 0 S (head e) x = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ h => h.1 hS
        simp [hEmpty, cutAllowed, hGuard, hS]
      · simp only [cutAllowed, he, hN, hGuard, hS, not_false_eq_true, and_self, ite_true, S]
    · rw [Set.indicator_of_notMem (show ω ∉ s.labels p ⁻¹' {η | NoCut 0 η s.through s.start (tail e)}
        from hN)]
      simp [cutAllowed, hN]
  · have hEmpty : s.labels p ⁻¹' CuttingEvent 0 s.through s.start x e = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ω h =>
        he ((openEdge_deletedLabels p s e ω).mp ((open_edge_iff 0 (s.labels p ω) e).mp h.2.1)).1
    simp [hEmpty, cutAllowed, he]

/-- [PROVED] The first-cut identity of Fitzner–van der Hofstad v2, Lemma 3.5 and (3.21),
before replacing the probability of the exterior connection by the shifted two-point
function and a through-cluster correction. -/
private theorem through_eq_xi_add_exterior {p : unitInterval} (hτ : Summable (tau p))
    (s : CutState) (x : Sites) : throughEvent p s x = xiEvent p s x +
      ∑' e : OrientedBond, ENNReal.ofReal (p : ℝ) * ∫⁻ ω, (if cutAllowed p s e ω then
        law (s.labels p ⁻¹' exteriorEvent 0 (C 0 (s.labels p ω) e s.start) (head e) x)
        else 0) ∂law := by
  rw [measure_deleted_cutting_partition hτ]
  exact congrArg (xiEvent p s x + ·) (tsum_congr (fun e => deleted_cut_eq_exterior hτ s e x))

private def cutSliceWeight (p : ℝ) (s : CutState) (e : OrientedBond) (S : Finset Sites) : ℝ≥0∞ :=
  if edge e ∉ s.deleted ∧ head e ∉ (s.afterCluster e S).through then
    ENNReal.ofReal p * law (s.labels p ⁻¹' noCutSlice 0 s.through s.start e S) else 0

private theorem cutAlong_eq_slices {p : unitInterval} (hτ : Summable (tau p))
    (K : Kernel) (s : CutState) (e : OrientedBond) (x : Sites) :
    cutAlong p K s e x = ∑' S : Finset Sites, cutSliceWeight p s e S * K (s.afterCluster e S) x := by
  let N := s.labels p ⁻¹' {η | NoCut 0 η s.through s.start (tail e)}
  let F (S : Set Sites) := if edge e ∉ s.deleted ∧ head e ∉ (s.afterCluster e S).through then
    K (s.afterCluster e S) x else 0
  have hN : MeasurableSet N := (noCut_measurable 0 _ _ _).setOf.preimage
    (deletedLabels_measurable p s.deleted)
  have hFn : (fun ω => if cutAllowed p s e ω then K (s.afterCut p e ω) x else 0) =
      N.indicator (fun ω => F (C 0 (s.labels p ω) e s.start)) := by
    funext ω
    by_cases h : NoCut 0 (s.labels p ω) s.through s.start (tail e)
    · rw [indicator_of_mem (show ω ∈ N from h)]
      simp [F, cutAllowed, CutState.afterCut, h]
    · rw [indicator_of_notMem (show ω ∉ N from h)]
      simp [cutAllowed, h]
  rw [cutAlong, hFn, lintegral_deletedClusterSlices hτ s e hN F, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun S => ?_
  by_cases h : edge e ∉ s.deleted ∧ head e ∉ (s.afterCluster e S).through
  · simp only [F, cutSliceWeight, ite_eq_left h, noCutSlice, Set.preimage_inter, N]
    ac_rfl
  · simp only [F, h, ite_false, cutSliceWeight, zero_mul, mul_zero]

private theorem cutAlong_add {p : unitInterval} (hτ : Summable (tau p))
    (F G : Kernel) (s : CutState) (e : OrientedBond) (x : Sites) :
    cutAlong p (F + G) s e x = cutAlong p F s e x + cutAlong p G s e x := by
  simp only [cutAlong_eq_slices hτ, Pi.add_apply, mul_add, ENNReal.tsum_add]

private theorem open_deleted_avoids (p : unitInterval) (B : Set UnorientedBond) (ω : Labels)
    {a b : Sites} {S : Set Sites} (hS : (exteriorBonds S)ᶜ ⊆ B)
    (h : Open 0 (deletedLabels p B ω) a b) : a ∉ S ∧ b ∉ S := by
  obtain ⟨hab, hRetained, _⟩ := (deletedLabels_open_iff p B ω a b).mp h
  have he : (⟨s(a, b), hab⟩ : UnorientedBond) ∈ exteriorBonds S :=
    not_not.mp fun hS' => hRetained (hS hS')
  exact ⟨he a (Sym2.mem_mk_left _ _), he b (Sym2.mem_mk_right _ _)⟩

private theorem avoids_deletedLabels_iff (p : unitInterval) (B : Set UnorientedBond) (ω : Labels)
    (S : Set Sites) (hB : B ⊆ (exteriorBonds S)ᶜ) (a b : Sites) :
    avoids (Open 0 (deletedLabels p B ω)) S a b ↔ avoids (Open p ω) S a b := by
  constructor
  · rintro ⟨ha, hb, hr⟩
    exact ⟨ha, hb, hr.mono (fun x y h => ⟨deletedLabels_open p B ω x y h.1, h.2⟩) a b⟩
  · rintro ⟨ha, hb, hr⟩
    refine ⟨ha, hb, hr.mono (fun x y h => ⟨?_, h.2⟩) a b⟩
    obtain ⟨hab, hp⟩ := h.1
    refine (deletedLabels_open_iff p B ω x y).mpr ⟨hab, fun hIn => hB hIn ?_, hp⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact h.2.1
    · exact h.2.2

private theorem avoids_add_isolated (p : unitInterval) (s : CutState) (ω : Labels) (S : Set Sites)
    {a b : Sites} (ha : a ∉ s.isolated) :
    avoids (Open 0 (s.labels p ω)) S a b ↔ avoids (Open 0 (s.labels p ω)) (S ∪ s.isolated) a b := by
  constructor
  · rintro ⟨haS, hbS, hr⟩
    have hb : b ∉ s.isolated := by
      cases hr with
      | refl => exact ha
      | tail _ h => exact (open_deleted_avoids p s.deleted ω (fun _ h' => Or.inl h') h.1).2
    refine ⟨not_or.mpr ⟨haS, ha⟩, not_or.mpr ⟨hbS, hb⟩, hr.mono (fun x y h => ?_) a b⟩
    obtain ⟨hx, hy⟩ := open_deleted_avoids p s.deleted ω (fun _ h' => Or.inl h') h.1
    exact ⟨h.1, not_or.mpr ⟨h.2.1, hx⟩, not_or.mpr ⟨h.2.2, hy⟩⟩
  · rintro ⟨haS, hbS, hr⟩
    exact ⟨(not_or.mp haS).1, (not_or.mp hbS).1,
      hr.mono (fun _ _ h => ⟨h.1, (not_or.mp h.2.1).1, (not_or.mp h.2.2).1⟩) a b⟩

private def complementProbability (p : unitInterval) (s : CutState) (x : Sites) : ℝ≥0∞ :=
  law (exteriorEvent p s.through s.start x)

private theorem masked_exterior_eq (p : unitInterval) (s : CutState)
    (hs : ∀ b ∈ s.extraDeleted, s.start ∈ b.val) (e : OrientedBond) (ω : Labels)
    (he : edge e ∉ s.deleted) (x : Sites) :
    law (s.labels p ⁻¹' exteriorEvent 0 (C 0 (s.labels p ω) e s.start) (head e) x) =
      complementProbability p (s.afterCut p e ω) x := by
  unfold complementProbability
  congr 1
  let S := C 0 (s.labels p ω) e s.start
  have hStart : s.start ∈ S := Relation.ReflTransGen.refl
  have hIso : head e ∉ s.isolated := fun h =>
    he (Or.inl fun hext => hext (head e) (Sym2.mem_mk_right _ _) h)
  have hB : s.deleted ⊆ (exteriorBonds (S ∪ s.isolated))ᶜ := by
    rintro b (hb | hb) hbOut
    · exact hb (fun z hz hZ => hbOut z hz (Or.inr hZ))
    · exact hbOut s.start (hs b hb) (Or.inl hStart)
  ext η
  exact (avoids_add_isolated p s η S hIso).trans
    (avoids_deletedLabels_iff p s.deleted η (S ∪ s.isolated) hB (head e) x)

private def restrictedLine (p : ℝ) (e : OrientedBond) (x : Sites) : ℝ≥0∞ :=
  law {ω | Reach (Open 0 (deletedLabels p (exteriorBonds {tail e})ᶜ ω)) (head e) x}

private theorem through_add_exterior_afterCut (p : unitInterval) (s : CutState) (e : OrientedBond)
    (ω : Labels) (x : Sites) (hTail : tail e ∈ (s.afterCut p e ω).through) :
    throughEvent p (s.afterCut p e ω) x + complementProbability p (s.afterCut p e ω) x =
      restrictedLine p e x := by
  let s' := s.afterCut p e ω
  have hDel : s'.deleted = (exteriorBonds {tail e})ᶜ := by
    simp [s', CutState.deleted, CutState.afterCut, CutState.afterCluster]
  have hB : s'.deleted ⊆ (exteriorBonds s'.through)ᶜ := by
    rw [hDel]
    exact fun b h hb => h (fun z hz hZ => hb z hz ((mem_singleton_iff.mp hZ).symm ▸ hTail))
  let V : Set Labels := {η | Via 0 (s'.labels p η) s'.through s'.start x}
  let O : Set Labels := {η | avoids (Open 0 (s'.labels p η)) s'.through s'.start x}
  have hO : O = exteriorEvent p s'.through s'.start x := Set.ext fun η =>
    avoids_deletedLabels_iff p s'.deleted η s'.through hB s'.start x
  change law V + complementProbability p s' x = _
  rw [complementProbability, ← hO]
  have hd : Disjoint V O := Set.disjoint_left.mpr fun η hV hO =>
    ((via_iff 0 (s'.labels p η) s'.through s'.start x).mp hV).2 hO
  have hm : MeasurableSet O := (avoids_measurable 0 s'.through s'.start x).setOf.preimage
    (deletedLabels_measurable p s'.deleted)
  rw [← measure_union hd hm]
  congr 1
  ext η
  simp only [V, O, mem_union, mem_ofPred_eq, via_iff]
  rw [← hDel]
  exact ⟨fun h => h.elim And.left (fun hExt => hExt.2.2.mono (fun _ _ h' => h'.1) _ _),
    fun h => by
      by_cases hExt : avoids (Open 0 (s'.labels p η)) s'.through s'.start x
      · exact Or.inr hExt
      · exact Or.inl ⟨h, hExt⟩⟩

private def lastBondTerm (p : ℝ) : Kernel :=
  fun s x => ∑' e : OrientedBond, cutAlong p (fun _ => restrictedLine p e) s e x

/-- [PROVED] The positive form of one NoBLE step, Fitzner–van der Hofstad v2,
Lemma 3.3 and (3.22). Adding the next through-cluster term leaves the restricted
two-point function with the cut tail deleted. -/
private theorem firstCut_expansion {p : unitInterval} (hτ : Summable (tau p)) (s : CutState)
    (hs : ∀ b ∈ s.extraDeleted, s.start ∈ b.val) (x : Sites) :
    throughEvent p s x + cutStep p (throughEvent p) s x = xiEvent p s x + lastBondTerm p s x := by
  rw [through_eq_xi_add_exterior hτ, add_assoc]
  congr 1
  unfold cutStep lastBondTerm
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun e => ?_
  have hExt : ENNReal.ofReal (p : ℝ) * (∫⁻ ω, (if cutAllowed p s e ω then
      law (s.labels p ⁻¹' exteriorEvent 0 (C 0 (s.labels p ω) e s.start) (head e) x) else 0) ∂law) =
      cutAlong p (complementProbability p) s e x := by
    unfold cutAlong
    congr 1
    apply lintegral_congr
    intro ω
    by_cases h : cutAllowed p s e ω
    · simpa only [ite_eq_left h] using masked_exterior_eq p s hs e ω h.1 x
    · simp [h]
  rw [hExt, ← cutAlong_add hτ]
  unfold cutAlong
  congr 1
  apply lintegral_congr
  intro ω
  by_cases h : cutAllowed p s e ω
  · have hTail : tail e ∈ (s.afterCut p e ω).through := Or.inl
      (tail_in_cluster (fun hMem => h.2.2 (Or.inl hMem)) h.2.1.1.1)
    simp only [ite_eq_left h, Pi.add_apply]
    rw [add_comm]
    exact through_add_exterior_afterCut p s e ω x hTail
  · simp [h]

private theorem cutAlong_mono (p : ℝ) {K L : Kernel} (h : K ≤ L)
    (s : CutState) (e : OrientedBond) (x : Sites) : cutAlong p K s e x ≤ cutAlong p L s e x := by
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro ω
  by_cases he : cutAllowed p s e ω
  · simpa only [ite_eq_left he] using h (s.afterCut p e ω) x
  · simp only [ite_eq_right he, le_refl]

private theorem cutStep_mono (p : ℝ) : Monotone (cutStep p) := by
  intro K L h s x
  exact ENNReal.tsum_le_tsum (fun e => cutAlong_mono p h s e x)

private theorem psiKernel_le_xiKernel (p : ℝ) (n : ℕ) (κ : Direction) :
    psiKernel p n κ ≤ xiKernel p n :=
  ((cutStep_mono p).iterate n) (fun _ _ => measure_mono fun _ h => h.2.1)

private theorem directedKernel_mono (p : ℝ) {K L : ℕ → Kernel} (h : K ≤ L)
    (n : ℕ) (ι : Direction) (x : Sites) : directedKernel p K n ι x ≤ directedKernel p L n ι x := by
  cases n with
  | zero => exact add_le_add (h 0 _ _) le_rfl
  | succ n => exact add_le_add (h (n + 1) _ _) (cutAlong_mono p (h n) _ _ _)

private theorem cutAlong_le {p : unitInterval} {K : Kernel} {A : ℝ≥0∞}
    (hK : ∀ s x, K s x ≤ A) (s : CutState) (e : OrientedBond) (x : Sites) :
    cutAlong p K s e x ≤ ENNReal.ofReal (p : ℝ) * (line p (tail e - s.start) * A) := by
  let E : Set Labels := {ω | Reach (Open p ω) s.start (tail e)}
  have hE : MeasurableSet E :=
    (measurable_reachable (open_measurable p) s.start (tail e)).setOf
  unfold cutAlong
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∫⁻ ω, E.indicator (fun _ => A) ω ∂law := by
      apply lintegral_mono
      intro ω
      by_cases h : cutAllowed p s e ω
      · have hMem : ω ∈ E := h.2.1.1.1.mono (deletedLabels_open p s.deleted ω) _ _
        simpa only [ite_eq_left h, Set.indicator_of_mem hMem] using hK (s.afterCut p e ω) x
      · simp only [ite_eq_right h, zero_le]
    _ = _ := by
      rw [lintegral_indicator_const hE, show law E = _ from measure_open_connection p _ _, mul_comm]

private theorem cutStep_le {p : unitInterval} (hτ : Summable (tau p))
    {K : Kernel} {A : ℝ≥0∞} (hK : ∀ s x, K s x ≤ A) (s : CutState) (x : Sites) :
    cutStep p K s x ≤ ENNReal.ofReal (p : ℝ) * (Fintype.card ↥(unitSteps dd) *
      ENNReal.ofReal (chi p) * A) := by
  let f (z : Sites) := line p (z - s.start)
  have hsum : (∑' e : OrientedBond, f (tail e)) = Fintype.card ↥(unitSteps dd) *
      ENNReal.ofReal (chi p) := by
    calc
      _ = ∑' q : ↥(unitSteps dd) × Sites, f q.2 :=
        (directedStepEquiv.symm.tsum_eq (fun e : OrientedBond => f (tail e))).symm
      _ = _ := by
        rw [ENNReal.tsum_prod', tsum_fintype]
        change (∑ _ : ↥(unitSteps dd), (∑' z : Sites, f z)) = _
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        congr 1
        exact ((Equiv.subRight s.start).tsum_eq (line p)).trans
          (ENNReal.ofReal_tsum_of_nonneg (tau_nonneg p) hτ).symm
  unfold cutStep
  refine (ENNReal.tsum_le_tsum fun e => cutAlong_le hK s e x).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hsum]

private theorem iterate_cutStep_finite {p : unitInterval} (hτ : Summable (tau p)) {K : Kernel}
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (hK : ∀ s x, K s x ≤ A) (n : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ s x, (cutStep (p : ℝ))^[n] K s x ≤ B := by
  induction n with
  | zero => exact ⟨A, hA, hK⟩
  | succ n ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨ENNReal.ofReal (p : ℝ) * (Fintype.card ↥(unitSteps dd) * ENNReal.ofReal (chi p) * B),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) hB), ?_⟩
    intro s x
    rw [Function.iterate_succ_apply']
    exact cutStep_le hτ h s x

private theorem xiKernel_finite {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ s x, xiKernel p n s x ≤ B :=
  iterate_cutStep_finite hτ ENNReal.one_ne_top (fun _ _ => prob_le_one) n

private theorem directedXi_finite {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (ι : Direction) (x : Sites) : directedKernel p (xiKernel p) n ι x ≠ ⊤ := by
  have hξ (n : ℕ) (s : CutState) (x : Sites) : xiKernel p n s x ≠ ⊤ := by
    obtain ⟨B, hB, h⟩ := xiKernel_finite hτ n
    exact ne_top_of_le_ne_top hB (h s x)
  cases n with
  | zero => simpa only [directedKernel, add_zero] using hξ 0 (directedState ι) x
  | succ n =>
    obtain ⟨B, hB, h⟩ := xiKernel_finite hτ n
    refine ENNReal.add_ne_top.mpr ⟨hξ _ _ _, ne_top_of_le_ne_top ?_ (cutAlong_le h _ _ _)⟩
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB)

/-- [PROVED] The four percolation kernels are nonnegative, and the final cut indicator
gives the pointwise comparisons of Fitzner–van der Hofstad v2, Proposition 2.1 and §3.5.
Subcritical susceptibility ensures that taking real values preserves the order comparison. -/
theorem percolationCoefficients_pointwise (p : unitInterval) (hτ : Summable (tau p))
    (hμ : 0 < mu p) (n : ℕ) (x : Sites) :
    let c := percolationCoefficients p
    0 ≤ c.xi n x ∧ ∀ ι, 0 ≤ c.directedXi n ι x ∧
      0 ≤ c.psi n ι x ∧ c.psi n ι x ≤ (p : ℝ) / mu p * c.xi n x ∧
      ∀ κ, 0 ≤ c.pi n ι κ x ∧ c.pi n ι κ x ≤ (p : ℝ) * c.directedXi n ι x := by
  have hp := p.property.1
  have hScale : 0 ≤ (p : ℝ) / mu p := div_nonneg hp hμ.le
  have hξ : xiKernel p n initialState x ≠ ⊤ := by
    obtain ⟨B, hB, h⟩ := xiKernel_finite hτ n
    exact ne_top_of_le_ne_top hB (h _ _)
  dsimp only [percolationCoefficients]
  refine ⟨?_, fun ι => ⟨ENNReal.toReal_nonneg, ?_, ?_, fun κ => ⟨?_, ?_⟩⟩⟩
  · split <;> first | exact le_rfl | exact ENNReal.toReal_nonneg
  · split <;> first | exact le_rfl | exact mul_nonneg hScale ENNReal.toReal_nonneg
  · by_cases h : n = 0 ∧ x = 0
    · simp [h]
    · simp only [ite_eq_right h]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hξ (psiKernel_le_xiKernel _ _ _ _ _)) hScale
  · exact mul_nonneg hp ENNReal.toReal_nonneg
  · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (directedXi_finite hτ n ι x)
      (directedKernel_mono _ (fun m => psiKernel_le_xiKernel _ m _) n ι x)) hp

private theorem cutStep_add {p : unitInterval} (hτ : Summable (tau p)) (F G : Kernel)
    (s : CutState) (x : Sites) :
    cutStep p (F + G) s x = cutStep p F s x + cutStep p G s x := by
  simp only [cutStep, cutAlong_add hτ, ENNReal.tsum_add]

private theorem iterate_cut_recursion {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ)
    (s : CutState) (hs : ∀ b ∈ s.extraDeleted, s.start ∈ b.val) (x : Sites) :
    (cutStep (p : ℝ))^[n] (throughEvent p) s x + (cutStep (p : ℝ))^[n + 1] (throughEvent p) s x =
      (cutStep (p : ℝ))^[n] (xiEvent p) s x + (cutStep (p : ℝ))^[n] (lastBondTerm p) s x := by
  induction n generalizing s x with
  | zero => simpa only [Function.iterate_zero_apply, zero_add, Function.iterate_one] using
      firstCut_expansion hτ s hs x
  | succ n ih =>
    rw [Function.iterate_succ_apply' _ n (throughEvent p),
      Function.iterate_succ_apply' _ (n + 1) (throughEvent p),
      Function.iterate_succ_apply' _ n (xiEvent p), Function.iterate_succ_apply' _ n (lastBondTerm p),
      ← cutStep_add hτ, ← cutStep_add hτ]
    unfold cutStep
    refine tsum_congr fun e => ?_
    unfold cutAlong
    congr 1
    apply lintegral_congr
    intro ω
    by_cases h : cutAllowed p s e ω
    · simp only [ite_eq_left h, Pi.add_apply]
      exact ih (s.afterCut p e ω) (fun _ hEmpty => hEmpty.elim) x
    · simp only [ite_eq_right h]

private theorem cutStep_through_le (p : ℝ) : cutStep p (throughEvent p) ≤ lastBondTerm p := by
  intro s x
  refine ENNReal.tsum_le_tsum fun e => ?_
  unfold cutAlong
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro ω
  by_cases h : cutAllowed p s e ω
  · simp only [ite_eq_left h]
    refine measure_mono fun η hV => ?_
    change Reach (Open 0 (deletedLabels p (exteriorBonds {tail e})ᶜ η)) (head e) x
    simpa [CutState.labels, CutState.deleted, CutState.afterCut, CutState.afterCluster] using hV.1
  · simp only [ite_eq_right h, le_refl]

private theorem lastBondTerm_iterate_finite {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (s : CutState) (x : Sites) : (cutStep (p : ℝ))^[n] (lastBondTerm p) s x ≠ ⊤ := by
  have hBound (s : CutState) (x : Sites) : lastBondTerm p s x ≤
      ENNReal.ofReal (p : ℝ) * (Fintype.card ↥(unitSteps dd) * ENNReal.ofReal (chi p) * 1) := by
    refine (ENNReal.tsum_le_tsum fun e => cutAlong_mono (p : ℝ) ?_ s e x).trans
      (cutStep_le hτ (K := fun _ _ => 1) (fun _ _ => le_rfl) s x)
    exact fun _ _ => prob_le_one
  obtain ⟨B, hB, h⟩ := iterate_cutStep_finite hτ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      ENNReal.one_ne_top)) hBound n
  exact ne_top_of_le_ne_top hB (h s x)

private theorem alternating_recursion (a b : ℕ → ℝ) (h : ∀ n, a n + a (n + 1) = b n)
    (m : ℕ) : a 0 = (∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ n * b n) +
      (-1 : ℝ) ^ (m + 1) * a (m + 1) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one]
    linarith [h 0]
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ (n := m + 1)]
    linear_combination ih + (-1 : ℝ) ^ (m + 1) * h (m + 1)

/-- [PROVED] The finite alternating identity at a cut state, before reindexing the
last-bond sum by directions. The remainder is bounded by the positive last-bond term
of the same order. This is the form of Fitzner–van der Hofstad v2, Lemma 3.3,
(3.10) and (3.35), with the last-bond operation kept inside the iteration. -/
private theorem finite_cut_expansion {p : unitInterval} (hτ : Summable (tau p))
    (s : CutState) (hs : ∀ b ∈ s.extraDeleted, s.start ∈ b.val) (m : ℕ) (x : Sites) :
    let b n := ((cutStep (p : ℝ))^[n] (lastBondTerm p) s x).toReal
    (throughEvent p s x).toReal = (∑ n ∈ Finset.range (m + 1), (-1 : ℝ) ^ n *
      ((xiKernel p n s x).toReal + b n)) + (-1 : ℝ) ^ (m + 1) * (remainderKernel p m s x).toReal ∧
    (remainderKernel p m s x).toReal ≤ b m := by
  dsimp only
  let a n := ((cutStep (p : ℝ))^[n] (throughEvent p) s x).toReal
  let b n := (xiKernel p n s x).toReal + ((cutStep (p : ℝ))^[n] (lastBondTerm p) s x).toReal
  have hA (n : ℕ) : (cutStep (p : ℝ))^[n] (throughEvent p) s x ≠ ⊤ := by
    obtain ⟨B, hB, h⟩ := iterate_cutStep_finite hτ ENNReal.one_ne_top
      (K := throughEvent p) (fun _ _ => prob_le_one) n
    exact ne_top_of_le_ne_top hB (h s x)
  have hX (n : ℕ) : (cutStep (p : ℝ))^[n] (xiEvent p) s x ≠ ⊤ := by
    obtain ⟨B, hB, h⟩ := xiKernel_finite hτ n
    exact ne_top_of_le_ne_top hB (h s x)
  have hRec (n : ℕ) : a n + a (n + 1) = b n := by
    have h := congrArg ENNReal.toReal (iterate_cut_recursion hτ n s hs x)
    rw [ENNReal.toReal_add (hA n) (hA (n + 1)),
      ENNReal.toReal_add (hX n) (lastBondTerm_iterate_finite hτ n s x)] at h
    exact h
  refine ⟨alternating_recursion a b hRec m, ENNReal.toReal_mono (lastBondTerm_iterate_finite hτ m s x) ?_⟩
  unfold remainderKernel
  rw [Function.iterate_succ_apply]
  exact ((cutStep_mono (p : ℝ)).iterate m) (cutStep_through_le p) s x

end MSF10.NoBLE
