import MSF10.NoBLEIdentification

/-! Normalization of the finite percolation NoBLE in Fitzner–van der Hofstad v2,
Proposition 2.1 and §3.3. -/

noncomputable section

namespace MSF10.NoBLE

open Function MeasureTheory Set
open MSF.Highdim (spreadAdj spreadGraph spreadLaw spreadOpened spreadPc SpreadBond SpreadWgt)
open WP2 (Site)
open scoped Classical ENNReal

open private step opposite partialSum directedConvolution from MSF10.InputDefinitions
open private CutState CutState.start CutState.through CutState.deleted CutState.labels
  CutState.afterCluster CutState.afterCut
  cutAlong cutAlong_eq_slices cutStep cutStep_le cutStep_mono
  xiEvent psiEvent throughEvent xiKernel psiKernel remainderKernel directedKernel
  initialState directedState lastBondTerm restrictedLine cutAllowed outgoing incoming
  step_adj step_opposite deletedLabels deletedLabels_open_iff deletedLabels_open
  deletedLabels_measurable finite_cut_expansion iterate_cut_recursion firstCut_expansion
  alternating_recursion cutStep_through_le directedKernel_mono cutAlong_add
  masked_exterior_eq deleted_cut_eq_exterior through_add_exterior_afterCut psiKernel_le_xiKernel
  complementProbability
  from MSF10.NoBLEIdentification
open private Open Reach Via NoCut C edge head tail Pivot CuttingEvent
  noCut_iff via_iff avoids off open_measurable noCut_measurable line
  measure_open_connection cutting_measurable pivot_of_conn Pivot.conn via_measurable
  from MSF10.ClassicalLaceIdentity
open private volumeOpen_iff directedStepEquiv exteriorBonds deletedTau_equiv
  neg_adj volumeOpen_univ from MSF10.PivotalIdentity
open private unitSteps signedStep signedStep_injective mem_unitSteps tau_nonneg
  from MSF10.Subcritical
open private opened_eq from MSF10.ClassicalLacePivotal
open private opened_pullLabels pullLabels pullLabels_preserving coordinatePerm
  coordinatePerm_adj constant_on_neighbours eOne_adj summable_conv_term
  conv_comm J_support_sum volumeOpen from MSF10.OdeBlock
open private measurable_reachable spreadLaw_probability markEvent markEvent_real
  from MSF.Highdim.ProofForestLower
open private spreadAdj_translate from MSF.Highdim.ProofPropUpper

attribute [local instance] spreadLaw_probability

private abbrev Sites := Site dd
private abbrev Bond := SpreadBond dd 1
private abbrev OrientedBond := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)
private abbrev Labels := SpreadWgt dd 1
private abbrev law := spreadLaw dd 1
private abbrev Kernel := CutState → Sites → ℝ≥0∞

/-! ## Reindexing the last bond -/

private theorem signedStep_eq (κ : Direction) : signedStep κ = -step κ := by
  obtain ⟨i, b⟩ := κ
  cases b <;> simp [signedStep, step, basisSite, Pi.single_neg]

private def directionEquiv : Direction ≃ ↥(unitSteps dd) :=
  Equiv.ofBijective (fun κ => ⟨signedStep κ, Finset.mem_map.mpr ⟨κ, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => signedStep_injective (congrArg Subtype.val h), fun ⟨_, h⟩ => by
      obtain ⟨κ, _, rfl⟩ := Finset.mem_map.mp h
      exact ⟨κ, rfl⟩⟩

private def incomingEquiv : Direction × Sites ≃ OrientedBond :=
  (Equiv.prodCongr directionEquiv (Equiv.refl Sites)).trans directedStepEquiv.symm

private theorem incomingEquiv_apply (κ : Direction) (y : Sites) :
    incomingEquiv (κ, y) = incoming y κ := by
  apply Subtype.ext
  change (y, y + signedStep κ) = (y, y - step κ)
  rw [signedStep_eq, sub_eq_add_neg]

private theorem masked_open_iff (p : unitInterval) (B : Set Bond) (ω : Labels) (a b : Sites) :
    Open 0 (deletedLabels p B ω) a b ↔ volumeOpen Bᶜ none ω p a b := by
  rw [deletedLabels_open_iff, volumeOpen_iff]
  constructor
  · rintro ⟨hab, hB, hω⟩
    exact ⟨(opened_eq p ω a b).mp ⟨hab, hω⟩, ⟨⟨s(a, b), hab⟩, hB, rfl⟩⟩
  · rintro ⟨h, i, hi, hab⟩
    obtain ⟨ha, hω⟩ := (opened_eq p ω a b).mpr h
    have he : i = ⟨s(a, b), ha⟩ := Subtype.ext hab
    exact ⟨ha, he ▸ hi, hω⟩

private theorem masked_open_isolated (p : unitInterval) (ω : Labels) (v a b : Sites) :
    Open 0 (deletedLabels p (exteriorBonds {v})ᶜ ω) a b ↔
      spreadOpened ω p a b ∧ a ≠ v ∧ b ≠ v := by
  rw [masked_open_iff, compl_compl, volumeOpen_iff]
  refine and_congr_right (fun ho => ⟨?_, ?_⟩)
  · rintro ⟨i, hi, hab⟩
    change ∀ z ∈ i.val, z ∉ ({v} : Set Sites) at hi
    rw [hab] at hi
    exact ⟨fun ha => hi a (Sym2.mem_mk_left _ _) ha, fun hb => hi b (Sym2.mem_mk_right _ _) hb⟩
  · rintro ⟨ha, hb⟩
    refine ⟨⟨s(a, b), ho.1⟩, ?_, rfl⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ha
    · exact hb

private def restrictedConnection (p : ℝ) (v a b : Sites) : Set Labels :=
  {ω | Reach (fun x y => spreadOpened ω p x y ∧ x ≠ v ∧ y ≠ v) a b}

private theorem restrictedConnection_equiv (e : Sites ≃ Sites)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b) (p : unitInterval) (v a b : Sites) :
    law (restrictedConnection p v a b) = law (restrictedConnection p (e v) (e a) (e b)) := by
  have hm := pullLabels_preserving e he
  have hstep (ω : Labels) (x y : Sites) :
      (spreadOpened (pullLabels e he ω) p x y ∧ x ≠ v ∧ y ≠ v) ↔
        (spreadOpened ω p (e x) (e y) ∧ e x ≠ e v ∧ e y ≠ e v) := by
    simp only [opened_pullLabels, e.injective.ne_iff]
  have hpre : pullLabels e he ⁻¹' restrictedConnection p v a b =
      restrictedConnection p (e v) (e a) (e b) := by
    ext ω
    change Reach _ a b ↔ Reach _ (e a) (e b)
    refine ⟨Relation.ReflTransGen.lift e (fun x y => (hstep ω x y).mp) a b, ?_⟩
    intro h
    have hback (x y : Sites) (hxy : spreadOpened ω p x y ∧ x ≠ e v ∧ y ≠ e v) :=
      (hstep ω (e.symm x) (e.symm y)).mpr (by simpa only [e.apply_symm_apply] using hxy)
    have hb := Relation.ReflTransGen.lift
      (p := fun x y => spreadOpened (pullLabels e he ω) p x y ∧ x ≠ v ∧ y ≠ v)
      e.symm hback (e a) (e b) h
    simpa only [Function.onFun, e.symm_apply_apply] using hb
  have hmeas : MeasurableSet (restrictedConnection p v a b) := by
    rw [show restrictedConnection p v a b =
      (deletedLabels p (exteriorBonds {v})ᶜ) ⁻¹' {ω | Reach (Open 0 ω) a b} by
        ext ω
        exact ⟨fun h => h.mono (fun x y => (masked_open_isolated p ω v x y).mpr) a b,
          fun h => h.mono (fun x y => (masked_open_isolated p ω v x y).mp) a b⟩]
    exact (measurable_reachable (open_measurable 0) a b).setOf.preimage
      (deletedLabels_measurable p _)
  rw [← hpre, ← Measure.map_apply hm.measurable hmeas, hm.map_eq]

private theorem restrictedLine_eq (p : unitInterval) (e : OrientedBond) (κ : Direction)
    (hκ : tail e - head e = step κ) (x : Sites) :
    restrictedLine p e x = ENNReal.ofReal (restrictedTau p κ (x - head e)) := by
  have hSet : {ω | Reach (Open 0 (deletedLabels p (exteriorBonds {tail e})ᶜ ω)) (head e) x} =
      restrictedConnection p (tail e) (head e) x := by
    ext ω
    exact ⟨fun h => h.mono (fun a b => (masked_open_isolated p ω _ a b).mp) _ _,
      fun h => h.mono (fun a b => (masked_open_isolated p ω _ a b).mpr) _ _⟩
  rw [restrictedLine, hSet]
  have h := restrictedConnection_equiv (Equiv.addLeft (-head e)) (spreadAdj_translate (-head e))
    p (tail e) (head e) x
  change law _ = law (restrictedConnection p (-head e + tail e) (-head e + head e) (-head e + x)) at h
  rw [neg_add_eq_sub, hκ, neg_add_cancel, neg_add_eq_sub] at h
  rw [h, restrictedTau, Measure.real, ENNReal.ofReal_toReal (measure_ne_top law _)]
  rfl

private theorem restrictedLine_incoming (p : unitInterval) (κ : Direction) (x y : Sites) :
    restrictedLine p (incoming y κ) x = ENNReal.ofReal (restrictedTau p κ (x + step κ - y)) := by
  rw [restrictedLine_eq p (incoming y κ) κ (by change y - (y - step κ) = _; abel)]
  congr 2
  change x - (y - step κ) = x + step κ - y
  abel

private theorem restrictedLine_outgoing (p : unitInterval) (ι : Direction) (x : Sites) :
    restrictedLine p (outgoing 0 ι) x = ENNReal.ofReal (restrictedTau p (opposite ι) (x - step ι)) := by
  rw [restrictedLine_eq p (outgoing 0 ι) (opposite ι) (by
    change 0 - (0 + step ι) = _
    rw [step_opposite, zero_add, zero_sub])]
  simp [outgoing]

private theorem cutAllowed_measurable (p : unitInterval) (s : CutState) (e : OrientedBond) :
    MeasurableSet {ω | cutAllowed p s e ω} := by
  have hC : MeasurableSet {ω : Labels | head e ∈ C 0 (CutState.labels s p ω) e (CutState.start s)} := by
    change MeasurableSet (deletedLabels p (CutState.deleted s) ⁻¹'
      {ω : Labels | head e ∈ C 0 ω e (CutState.start s)})
    apply MeasurableSet.preimage _ (deletedLabels_measurable p (CutState.deleted s))
    apply (measurable_reachable ?_ (CutState.start s) (head e)).setOf
    intro a b
    exact (open_measurable 0 a b).and measurable_const
  simp only [cutAllowed, CutState.afterCut, CutState.afterCluster, mem_union, not_or]
  exact MeasurableSet.inter measurable_const.setOf
    (((noCut_measurable 0 _ _ _).setOf.preimage (deletedLabels_measurable p (CutState.deleted s))).inter
      (hC.compl.inter measurable_const.setOf))

private theorem cutAlong_const (p : unitInterval) (s : CutState) (e : OrientedBond)
    (x : Sites) (a : ℝ≥0∞) :
    cutAlong p (fun _ _ => a) s e x = ENNReal.ofReal (p : ℝ) * law {ω | cutAllowed p s e ω} * a := by
  rw [cutAlong, mul_assoc, mul_comm (law _), ← lintegral_indicator_const
    (cutAllowed_measurable p s e)]
  rfl

private theorem cutAlong_tsum_weighted {p : unitInterval} (hτ : Summable (tau p))
    {α : Type*} (K : α → Kernel) (a : α → ℝ≥0∞) (s : CutState) (e : OrientedBond) (x : Sites) :
    cutAlong p (fun t y => ∑' i, K i t y * a i) s e x =
      ∑' i, cutAlong p (K i) s e x * a i := by
  simp only [cutAlong_eq_slices hτ, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_comm

private theorem cutStep_tsum_weighted {p : unitInterval} (hτ : Summable (tau p))
    {α : Type*} (K : α → Kernel) (a : α → ℝ≥0∞) (s : CutState) (x : Sites) :
    cutStep p (fun t y => ∑' i, K i t y * a i) s x = ∑' i, cutStep p (K i) s x * a i := by
  simp only [cutStep, cutAlong_tsum_weighted hτ, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm

private theorem iteratedLastBond_eq {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ) (x : Sites) :
    (fun s : CutState => (cutStep (p : ℝ))^[n] (lastBondTerm p) s x) = fun s =>
      ∑' ky : Direction × Sites, psiKernel p n ky.1 s ky.2 *
        (ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (restrictedTau p ky.1 (x + step ky.1 - ky.2))) := by
  induction n with
  | zero =>
    funext s
    rw [Function.iterate_zero_apply, lastBondTerm, ← incomingEquiv.tsum_eq]
    refine tsum_congr fun ⟨κ, y⟩ => ?_
    rw [incomingEquiv_apply]
    change cutAlong p (fun _ _ => restrictedLine p (incoming y κ) x) s (incoming y κ) x = _
    rw [cutAlong_const p s (incoming y κ) x, restrictedLine_incoming]
    unfold psiKernel psiEvent
    rw [Function.iterate_zero_apply]
    ac_rfl
  | succ n ih =>
    funext s
    let K (ky : Direction × Sites) (t : CutState) (_ : Sites) := psiKernel p n ky.1 t ky.2
    let a (ky : Direction × Sites) := ENNReal.ofReal (p : ℝ) *
      ENNReal.ofReal (restrictedTau p ky.1 (x + step ky.1 - ky.2))
    rw [Function.iterate_succ_apply']
    have he : cutStep p ((cutStep (p : ℝ))^[n] (lastBondTerm p)) s x =
        cutStep p (fun t y => ∑' ky, K ky t y * a ky) s x := by
      simp only [cutStep, cutAlong, congrFun ih, K, a]
    rw [he, cutStep_tsum_weighted hτ]
    exact tsum_congr fun ⟨κ, y⟩ => by
      rw [psiKernel, Function.iterate_succ_apply']
      rfl

private theorem directedLastBond_eq {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ)
    (ι : Direction) (x : Sites) :
    directedKernel p (fun m => (cutStep (p : ℝ))^[m] (lastBondTerm p)) n ι x =
      ∑' ky : Direction × Sites, directedKernel p (fun m => psiKernel p m ky.1) n ι ky.2 *
        (ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (restrictedTau p ky.1 (x + step ky.1 - ky.2))) := by
  cases n with
  | zero => simpa only [directedKernel, add_zero] using congrFun (iteratedLastBond_eq hτ 0 x) (directedState ι)
  | succ n =>
    simp only [directedKernel, congrFun (iteratedLastBond_eq hτ (n + 1) x), add_mul, ENNReal.tsum_add]
    congr 1
    have h (s : CutState) := congrFun (iteratedLastBond_eq hτ n x) s
    unfold cutAlong
    have he := cutAlong_tsum_weighted hτ (fun (ky : Direction × Sites) t _ => psiKernel p n ky.1 t ky.2)
      (fun ky => ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (restrictedTau p ky.1 (x + step ky.1 - ky.2)))
      initialState (outgoing 0 ι) x
    simpa only [cutAlong, h] using he

/-! ## Spatial mass at each order -/

private theorem cutAlong_mass {p : unitInterval} (hτ : Summable (tau p)) (K : Kernel)
    (s : CutState) (e : OrientedBond) (y : Sites) :
    (∑' x, cutAlong p K s e x) = cutAlong p (fun t _ => ∑' z, K t z) s e y := by
  simpa only [mul_one, cutAlong] using (cutAlong_tsum_weighted hτ (fun z t _ => K t z) (fun _ => 1) s e y).symm

private theorem cutStep_mass {p : unitInterval} (hτ : Summable (tau p)) (K : Kernel)
    (s : CutState) (y : Sites) :
    (∑' x, cutStep p K s x) = cutStep p (fun t _ => ∑' z, K t z) s y := by
  simpa only [mul_one, cutStep, cutAlong] using (cutStep_tsum_weighted hτ (fun z t _ => K t z) (fun _ => 1) s y).symm

private def cutMassFactor (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal p * (Fintype.card ↥(unitSteps dd) * ENNReal.ofReal (chi p))

private theorem cutMassFactor_ne_top (p : ℝ) : cutMassFactor p ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)

private theorem iterate_cutStep_mass_le {p : unitInterval} (hτ : Summable (tau p))
    {K : Kernel} {A : ℝ≥0∞} (hK : ∀ s, (∑' x, K s x) ≤ A) (n : ℕ) (s : CutState) :
    (∑' x, (cutStep (p : ℝ))^[n] K s x) ≤ cutMassFactor p ^ n * A := by
  induction n generalizing s with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hK s
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [cutStep_mass hτ _ _ 0, pow_succ', mul_assoc]
    simpa only [cutMassFactor, mul_assoc] using
      cutStep_le hτ (K := fun t _ => ∑' z, (cutStep (p : ℝ))^[n] K t z) (fun t _ => ih t) s 0

private theorem throughEvent_mass_le {p : unitInterval} (hτ : Summable (tau p)) (s : CutState) :
    (∑' x, throughEvent p s x) ≤ ENNReal.ofReal (chi p) := by
  calc
    _ ≤ ∑' x, line p (x - CutState.start s) := ENNReal.tsum_le_tsum fun x => by
      rw [← measure_open_connection]
      exact measure_mono fun _ h => h.1.mono (deletedLabels_open p (CutState.deleted s) _) _ _
    _ = _ := ((Equiv.subRight (CutState.start s)).tsum_eq (line p)).trans
      (ENNReal.ofReal_tsum_of_nonneg (tau_nonneg p) hτ).symm

private theorem iteratedThrough_mass_ne_top {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (s : CutState) : (∑' x, (cutStep (p : ℝ))^[n] (throughEvent p) s x) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (cutMassFactor_ne_top p))
    ENNReal.ofReal_ne_top) (iterate_cutStep_mass_le hτ (throughEvent_mass_le hτ) n s)

private theorem xiKernel_mass_ne_top {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (s : CutState) : (∑' x, xiKernel p n s x) ≠ ⊤ :=
  ne_top_of_le_ne_top (iteratedThrough_mass_ne_top hτ n s) (ENNReal.tsum_le_tsum fun x =>
    ((cutStep_mono (p : ℝ)).iterate n) (fun _ _ => measure_mono fun _ h => h.1) s x)

private theorem directedKernel_mass_ne_top {p : unitInterval} (hτ : Summable (tau p))
    {K : ℕ → Kernel} {A : ℕ → ℝ≥0∞} (hA : ∀ n, A n ≠ ⊤)
    (hK : ∀ n s, (∑' x, K n s x) ≤ A n) (n : ℕ) (ι : Direction) :
    (∑' x, directedKernel p K n ι x) ≠ ⊤ := by
  cases n with
  | zero =>
    simpa only [directedKernel, add_zero] using ne_top_of_le_ne_top (hA 0) (hK 0 (directedState ι))
  | succ n =>
    simp only [directedKernel, ENNReal.tsum_add, cutAlong_mass hτ _ _ _ 0]
    refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (hA (n + 1)) (hK _ _), ?_⟩
    have h := cutStep_le hτ (K := fun t _ => ∑' z, K n t z)
      (fun t _ => hK n t) initialState 0
    have hbound : cutStep p (fun t _ => ∑' z, K n t z) initialState 0 ≤ cutMassFactor p * A n := by
      simpa only [cutMassFactor, mul_assoc] using h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (cutMassFactor_ne_top p) (hA n))
      ((ENNReal.le_tsum (outgoing 0 ι)).trans hbound)

private theorem directedXi_mass_ne_top {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (ι : Direction) : (∑' x, directedKernel p (xiKernel p) n ι x) ≠ ⊤ :=
  directedKernel_mass_ne_top hτ (A := fun m => cutMassFactor p ^ m * ENNReal.ofReal (chi p))
    (fun _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top (cutMassFactor_ne_top p)) ENNReal.ofReal_ne_top)
    (iterate_cutStep_mass_le hτ (fun s =>
      (ENNReal.tsum_le_tsum fun _ => measure_mono fun _ h => h.1).trans (throughEvent_mass_le hτ s))) n ι

/-! ## The origin bond and the deleted-site two-point function -/

private theorem initial_deleted : CutState.deleted initialState = ∅ := by
  ext i
  simp [CutState.deleted, initialState, exteriorBonds]

private theorem directed_deleted (ι : Direction) :
    CutState.deleted (directedState ι) = {edge (outgoing 0 ι)} := by
  ext i
  simp [CutState.deleted, directedState, exteriorBonds]

private theorem root_edge (ι : Direction) : (edge (outgoing 0 ι)).val = s(0, step ι) := by
  change s(0, 0 + step ι) = _
  rw [zero_add]

private theorem root_head (ι : Direction) : head (outgoing 0 ι) = step ι := zero_add _

private theorem initial_open (p : unitInterval) (ω : Labels) (a b : Sites) :
    Open 0 (CutState.labels initialState p ω) a b ↔ Open p ω a b := by
  rw [CutState.labels, initial_deleted, masked_open_iff, compl_empty, volumeOpen_univ]
  exact (opened_eq p ω a b).symm

private theorem directed_open (p : unitInterval) (ι : Direction) (ω : Labels) (a b : Sites) :
    Open 0 (CutState.labels (directedState ι) p ω) a b ↔
      off (Open 0 (CutState.labels initialState p ω)) (outgoing 0 ι) a b := by
  rw [CutState.labels, directed_deleted, deletedLabels_open_iff, off, initial_open]
  constructor
  · rintro ⟨hab, h, hω⟩
    exact ⟨⟨hab, hω⟩, fun he => h (mem_singleton_iff.mpr (Subtype.ext he))⟩
  · rintro ⟨⟨hab, hω⟩, h⟩
    exact ⟨hab, fun he => h (congrArg Subtype.val (mem_singleton_iff.mp he)), hω⟩

private theorem noCut_at_root (p : unitInterval) (ω : Labels) : NoCut p ω {0} 0 0 := by
  rw [noCut_iff, via_iff]
  exact ⟨⟨.refl, fun hn => hn.1 (mem_singleton _)⟩,
    fun ⟨_, hp, _⟩ => hp.2.2.2 Relation.ReflTransGen.refl⟩

private theorem initial_through (p : unitInterval) (x : Sites) :
    throughEvent p initialState x = ENNReal.ofReal (tau p x) := by
  calc
    _ = law {ω | Reach (Open p ω) 0 x} := by
      unfold throughEvent
      congr 1
      ext ω
      change Via 0 (CutState.labels initialState p ω) {0} 0 x ↔ Reach (Open p ω) 0 x
      rw [via_iff]
      exact ⟨fun h => h.1.mono (fun a b => (initial_open p ω a b).mp) _ _, fun h =>
        ⟨h.mono (fun a b => (initial_open p ω a b).mpr) _ _, fun ha => ha.1 (mem_singleton _)⟩⟩
    _ = _ := by simpa only [line, sub_zero] using measure_open_connection p 0 x

private theorem deletedTau_direction (p : ℝ) (ι : Direction) :
    deletedTau p 0 (step ι) 0 (step ι) = deletedTau p 0 eOne 0 eOne := by
  apply constant_on_neighbours (f := fun z => deletedTau p 0 z 0 z) _ _
    (by simpa only [zero_add] using step_adj 0 ι) eOne_adj
  · intro z
    simpa only [Equiv.neg_apply, neg_zero] using
      (deletedTau_equiv (Equiv.neg Sites) neg_adj p 0 z 0 z).symm
  · intro π z
    have h := (deletedTau_equiv (coordinatePerm π).toEquiv (coordinatePerm_adj π) p 0 z 0 z).symm
    change deletedTau p (coordinatePerm π 0) (coordinatePerm π z) (coordinatePerm π 0)
      (coordinatePerm π z) = _ at h
    simpa only [map_zero] using h

private theorem root_cut_eq (p : unitInterval) (ι : Direction) :
    {ω | cutAllowed p initialState (outgoing 0 ι) ω} =
      {ω : Labels | Reach (fun a b => spreadOpened ω p a b ∧ s(a, b) ≠ s(0, step ι)) 0 (step ι)}ᶜ := by
  ext ω
  have hr : ∀ a b, off (Open 0 (CutState.labels initialState p ω)) (outgoing 0 ι) a b ↔
      spreadOpened ω p a b ∧ s(a, b) ≠ s(0, step ι) := by
    intro a b
    rw [off, initial_open, root_edge]
    exact and_congr_left (fun _ => opened_eq p ω a b)
  change (edge (outgoing 0 ι) ∉ CutState.deleted initialState ∧
    NoCut 0 (CutState.labels initialState p ω) {0} 0 0 ∧
    head (outgoing 0 ι) ∉ C 0 (CutState.labels initialState p ω) (outgoing 0 ι) 0 ∪ ∅) ↔ _
  simp only [initial_deleted, notMem_empty, not_false_eq_true, noCut_at_root, true_and, union_empty,
    root_head, mem_compl_iff, mem_ofPred_eq]
  change (¬ Reach (off (Open 0 (CutState.labels initialState p ω)) (outgoing 0 ι)) 0 (step ι)) ↔ _
  exact not_congr ⟨fun h => h.mono (fun a b => (hr a b).mp) _ _,
    fun h => h.mono (fun a b => (hr a b).mpr) _ _⟩

private theorem root_cut_weight (p : unitInterval) (ι : Direction) :
    (p : ℝ) * (law {ω | cutAllowed p initialState (outgoing 0 ι) ω}).toReal = mu p := by
  have hmeas : MeasurableSet
      {ω : Labels | Reach (fun a b => spreadOpened ω p a b ∧ s(a, b) ≠ s(0, step ι)) 0 (step ι)} := by
    have h := (cutAllowed_measurable p initialState (outgoing 0 ι)).compl
    rwa [root_cut_eq, compl_compl] at h
  rw [root_cut_eq, ← Measure.real, measureReal_compl hmeas, probReal_univ]
  change (p : ℝ) * (1 - deletedTau p 0 (step ι) 0 (step ι)) = mu p
  rw [deletedTau_direction, mu]

private theorem mu_le_parameter (p : unitInterval) : mu p ≤ p := by
  unfold mu
  exact mul_le_of_le_one_right p.property.1 (sub_le_self _ measureReal_nonneg)

private theorem mu_pos_of_mem {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) : 0 < mu p := by
  let r : unitInterval := ⟨p, hp.1.le, hp.2.le.trans (spreadPc dd 1).2.2⟩
  let I := Finset.univ.image (fun κ : Direction => edge (outgoing 0 κ))
  let A : Set Labels := {ω | Reach
    (fun a b => spreadOpened ω p a b ∧ s(a, b) ≠ s(0, eOne)) 0 eOne}
  have hclosed : (markEvent I r)ᶜ ⊆ Aᶜ := by
    intro ω hω hreach
    rcases (show Reach (fun a b => spreadOpened ω p a b ∧ s(a, b) ≠ s(0, eOne)) 0 eOne
        from hreach).cases_head with he | ⟨y, hy, _⟩
    · exact (spreadGraph dd 1).ne_of_adj eOne_adj he
    · obtain ⟨κ, hκ⟩ := directionEquiv.surjective ⟨y, mem_unitSteps.mpr hy.1.1⟩
      have hstep : step (opposite κ) = y := by
        rw [step_opposite, ← signedStep_eq]
        exact congrArg Subtype.val hκ
      have hedge : (⟨s(0, y), hy.1.1⟩ : Bond) = edge (outgoing 0 (opposite κ)) :=
        Subtype.ext (by rw [root_edge, hstep])
      apply hω
      refine ⟨⟨s(0, y), hy.1.1⟩, Finset.mem_image.mpr ⟨opposite κ, Finset.mem_univ _, hedge.symm⟩, ?_⟩
      exact ((opened_eq r ω 0 y).mpr hy.1).choose_spec
  have hA : MeasurableSet A := by
    have h := (cutAllowed_measurable r initialState (outgoing 0 (0, false))).compl
    rw [root_cut_eq, compl_compl] at h
    exact h
  have hmark : MeasurableSet (markEvent I r) := by
    rw [show markEvent I r = ⋃ i ∈ I, {ω : Labels | ω i ≤ r} by
      ext ω
      simp [markEvent]]
    exact Finset.measurableSet_biUnion _ fun i _ => ((measurable_pi_apply i).le' measurable_const).setOf
  have hpos : 0 < law.real ((markEvent I r)ᶜ) := by
    rw [measureReal_compl hmark, probReal_univ, markEvent_real, sub_sub_cancel]
    exact pow_pos (sub_pos.mpr (hp.2.trans_le (spreadPc dd 1).2.2)) _
  have hc := hpos.trans_le (measureReal_mono hclosed)
  rw [measureReal_compl hA, probReal_univ] at hc
  exact mul_pos hp.1 hc

private theorem restrictedConnection_iff_avoids (p : unitInterval) (ι : Direction) (ω : Labels)
    (x : Sites) : ω ∈ restrictedConnection p (step ι) 0 x ↔
      avoids (Open 0 (CutState.labels (directedState ι) p ω)) {step ι} 0 x := by
  have h0 : (0 : Sites) ≠ step ι := by
    have h := (spreadGraph dd 1).ne_of_adj (outgoing 0 ι).property
    change (0 : Sites) ≠ 0 + step ι at h
    simpa only [zero_add] using h
  have hstep (a b : Sites) :
      (spreadOpened ω p a b ∧ a ≠ step ι ∧ b ≠ step ι) ↔
        (Open 0 (CutState.labels (directedState ι) p ω) a b ∧ a ≠ step ι ∧ b ≠ step ι) := by
    rw [directed_open, off, initial_open, root_edge]
    exact ⟨fun ⟨h, ha, hb⟩ => ⟨⟨(opened_eq p ω a b).mpr h, fun he => (Sym2.eq_iff.mp he).elim
      (fun he' => hb he'.2) (fun he' => ha he'.1)⟩, ha, hb⟩,
      fun ⟨h, ha, hb⟩ => ⟨(opened_eq p ω a b).mp h.1, ha, hb⟩⟩
  constructor
  · intro h
    change Reach (fun a b => spreadOpened ω p a b ∧ a ≠ step ι ∧ b ≠ step ι) 0 x at h
    refine ⟨h0, ?_, h.mono (fun a b => (hstep a b).mp) _ _⟩
    cases h with
    | refl => exact h0
    | tail _ he => exact he.2.2
  · exact fun h => h.2.2.mono (fun a b => (hstep a b).mpr) _ _

private theorem initial_cut_partition (p : unitInterval) (ι : Direction) (x : Sites) :
    ENNReal.ofReal (tau p x) = ENNReal.ofReal (restrictedTau p ι x) +
      throughEvent p (directedState ι) x + law
        (CutState.labels initialState p ⁻¹' CuttingEvent 0 {0} 0 x (outgoing 0 ι)) := by
  let e := outgoing 0 ι
  let L := CutState.labels initialState p
  let A : Set Labels := {ω | Reach (Open 0 (L ω)) 0 x}
  let B : Set Labels := {ω | x ∈ C 0 (L ω) e 0}
  let K := L ⁻¹' CuttingEvent 0 {0} 0 x e
  let R := restrictedConnection p (step ι) 0 x
  let V : Set Labels := {ω | Via 0 (CutState.labels (directedState ι) p ω) {step ι} 0 x}
  have hA : law A = ENNReal.ofReal (tau p x) := by
    rw [← initial_through p x, throughEvent]
    congr 1
    ext ω
    change Reach (Open 0 (L ω)) 0 x ↔ Via 0 (L ω) {0} 0 x
    rw [via_iff]
    exact (and_iff_left fun h => h.1 (mem_singleton _)).symm
  have hAK : A = B ∪ K := by
    ext ω
    change Reach (Open 0 (L ω)) 0 x ↔ x ∈ C 0 (L ω) e 0 ∨
      NoCut 0 (L ω) {0} 0 0 ∧ Pivot 0 (L ω) 0 x e
    refine ⟨fun h => ?_, fun h => h.elim (fun hB => hB.mono (fun _ _ h' => h'.1) _ _)
      (fun hK => Pivot.conn hK.2)⟩
    by_cases hx : x ∈ C 0 (L ω) e 0
    · exact Or.inl hx
    · refine Or.inr ⟨noCut_at_root 0 (L ω), pivot_of_conn .refl ?_ hx h⟩
      intro he
      have hStay (y : Sites) (hy : Reach (Open 0 (L ω)) 0 y) : y ∈ C 0 (L ω) e 0 := by
        induction hy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ha =>
          by_cases hab' : s(a, b) = (edge e).val
          · change s(a, b) = s(tail e, head e) at hab'
            rcases Sym2.eq_iff.mp hab' with hab' | hab'
            · exact hab'.2.symm ▸ he
            · exact hab'.2.symm ▸ (show tail e ∈ C 0 (L ω) e 0 from .refl)
          · exact Relation.ReflTransGen.tail ha ⟨hab, hab'⟩
      exact hx (hStay x h)
  have hBK : Disjoint B K := Set.disjoint_left.mpr fun _ hB hK => hK.2.2.2.2 hB
  have hmK : MeasurableSet K := (cutting_measurable 0 _ _ _ _).preimage
    (deletedLabels_measurable p _)
  have hR (ω : Labels) := restrictedConnection_iff_avoids p ι ω x
  have hBV : B = R ∪ V := by
    ext ω
    have hB : ω ∈ B ↔ Reach (Open 0 (CutState.labels (directedState ι) p ω)) 0 x :=
      ⟨fun h => h.mono (fun a b => (directed_open p ι ω a b).mpr) _ _,
        fun h => h.mono (fun a b => (directed_open p ι ω a b).mp) _ _⟩
    rw [hB, mem_union, hR, show ω ∈ V ↔ Via 0 (CutState.labels (directedState ι) p ω) {step ι} 0 x from Iff.rfl,
      via_iff]
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun hn => ⟨h, hn⟩), fun h =>
      h.elim (fun h' => h'.2.2.mono (fun _ _ h'' => h''.1) _ _) And.left⟩
  have hRV : Disjoint R V := Set.disjoint_left.mpr fun ω hR' hV =>
    ((via_iff 0 (CutState.labels (directedState ι) p ω) {step ι} 0 x).mp hV).2 ((hR ω).mp hR')
  have hmV : MeasurableSet V := (via_measurable 0 _ _ _).setOf.preimage (deletedLabels_measurable p _)
  rw [← hA, hAK, measure_union hBK hmK, hBV, measure_union hRV hmV]
  change law R + law V + law K = ENNReal.ofReal (law R).toReal + law V + law K
  rw [ENNReal.ofReal_toReal (measure_ne_top law R)]

private theorem root_cut_complement {p : unitInterval} (hτ : Summable (tau p))
    (ι : Direction) (x : Sites) :
    law (CutState.labels initialState p ⁻¹' CuttingEvent 0 {0} 0 x (outgoing 0 ι)) +
      cutAlong p (throughEvent p) initialState (outgoing 0 ι) x =
    ENNReal.ofReal (mu p) * ENNReal.ofReal (restrictedTau p (opposite ι) (x - step ι)) := by
  let e := outgoing 0 ι
  let H : Kernel := fun _ _ => restrictedLine p e x
  let P : Kernel := complementProbability p
  have hmeasure : law (CutState.labels initialState p ⁻¹' CuttingEvent 0 {0} 0 x e) =
      cutAlong p P initialState e x := by
    change law (CutState.labels initialState p ⁻¹'
      CuttingEvent 0 (CutState.through initialState) (CutState.start initialState) x e) = _
    rw [deleted_cut_eq_exterior hτ initialState e x]
    unfold cutAlong
    congr 1
    apply lintegral_congr
    intro ω
    by_cases h : cutAllowed p initialState e ω
    · simpa only [ite_eq_left h, P] using masked_exterior_eq p initialState
        (fun _ hb => hb.elim) e ω h.1 x
    · simp only [ite_eq_right h]
  rw [hmeasure, ← cutAlong_add hτ]
  have h : cutAlong p (P + throughEvent p) initialState e x = cutAlong p H initialState e x := by
    unfold cutAlong
    congr 1
    apply lintegral_congr
    intro ω
    by_cases h : cutAllowed p initialState e ω
    · have hTail : tail e ∈ CutState.through (CutState.afterCut initialState p e ω) :=
        Or.inl Relation.ReflTransGen.refl
      simp only [ite_eq_left h, Pi.add_apply, H, P]
      rw [add_comm]
      exact through_add_exterior_afterCut p initialState e ω x hTail
    · simp only [ite_eq_right h]
  rw [h, cutAlong_const, restrictedLine_outgoing]
  congr 1
  rw [← ENNReal.ofReal_toReal (measure_ne_top law {ω | cutAllowed p initialState e ω}),
    ← ENNReal.ofReal_mul p.property.1, root_cut_weight]

private theorem subcritical_parameter {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) : p ∈ Icc (0 : ℝ) 1 :=
  ⟨hp.1.le, hp.2.le.trans (spreadPc dd 1).2.2⟩

/-- [PROVED] The deleted-bond normalization is strictly between zero and one
throughout the open subcritical interval. -/
theorem mu_bounds_subcritical {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) : 0 < mu p ∧ mu p < 1 :=
  ⟨mu_pos_of_mem hp, (mu_le_parameter ⟨p, subcritical_parameter hp⟩).trans_lt
    (hp.2.trans_le (spreadPc dd 1).2.2)⟩

private theorem remainder_mass_ne_top {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (ι : Direction) : (∑' x, directedKernel p (remainderKernel p) n ι x) ≠ ⊤ :=
  directedKernel_mass_ne_top hτ (A := fun m => cutMassFactor p ^ (m + 1) * ENNReal.ofReal (chi p))
    (fun _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top (cutMassFactor_ne_top p)) ENNReal.ofReal_ne_top)
    (fun m => iterate_cutStep_mass_le hτ (throughEvent_mass_le hτ) (m + 1)) n ι

/-- [PROVED] At any fixed subcritical order, the four coefficient kernels and the
two signed remainders are absolutely summable in space. Each cut multiplies a
finite mass bound by at most the degree times the opening probability and
the susceptibility. -/
theorem percolationCoefficients_order_summable {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) (n : ℕ) :
    let c := percolationCoefficients p
    Summable (fun x => |c.xi n x|) ∧ Summable (fun x => |c.remainder n x|) ∧
      ∀ ι, Summable (fun x => |c.directedXi n ι x|) ∧ Summable (fun x => |c.directedRemainder n ι x|) ∧
        Summable (fun x => |c.psi n ι x|) ∧ ∀ κ, Summable (fun x => |c.pi n ι κ x|) := by
  let r : unitInterval := ⟨p, subcritical_parameter hp⟩
  have hτ : Summable (tau r) := subcritical_tau_summable hp
  have hpos := percolationCoefficients_pointwise r hτ (mu_bounds_subcritical hp).1 n
  have hxi : Summable (fun x => |(percolationCoefficients p).xi n x|) := by
    refine (ENNReal.summable_toReal (xiKernel_mass_ne_top hτ n initialState)).of_nonneg_of_le
      (fun _ => abs_nonneg _) fun x => ?_
    rw [abs_of_nonneg (hpos x).1]
    change (if n = 0 ∧ x = 0 then 0 else (xiKernel p n initialState x).toReal) ≤ _
    split <;> first | exact ENNReal.toReal_nonneg | exact le_rfl
  refine ⟨hxi, ?_, fun ι => ?_⟩
  · simpa only [percolationCoefficients, remainderKernel, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
      ENNReal.summable_toReal (iteratedThrough_mass_ne_top hτ (n + 1) initialState)
  · have hdir : Summable (fun x => |(percolationCoefficients p).directedXi n ι x|) := by
      simpa only [percolationCoefficients, abs_of_nonneg ENNReal.toReal_nonneg] using
        ENNReal.summable_toReal (directedXi_mass_ne_top hτ n ι)
    refine ⟨hdir, ?_, ?_, fun κ => ?_⟩
    · simpa only [percolationCoefficients, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        ENNReal.summable_toReal (remainder_mass_ne_top hτ n ι)
    · refine (hxi.mul_left (p / mu p)).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
      obtain ⟨_, h0, h, _⟩ := (hpos x).2 ι
      rwa [abs_of_nonneg h0, abs_of_nonneg (hpos x).1]
    · refine (hdir.mul_left p).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
      obtain ⟨h0, h⟩ := ((hpos x).2 ι).2.2.2 κ
      rwa [abs_of_nonneg h0, abs_of_nonneg ((hpos x).2 ι).1]

private def lastBondSummand (p : ℝ) (f : Direction → Sites → ℝ≥0∞) (x : Sites)
    (ky : Direction × Sites) : ℝ≥0∞ :=
  f ky.1 ky.2 * (ENNReal.ofReal p * ENNReal.ofReal (restrictedTau p ky.1 (x + step ky.1 - ky.2)))

private theorem restrictedTau_nonneg (p : ℝ) (κ : Direction) (z : Sites) :
    0 ≤ restrictedTau p κ z := measureReal_nonneg

private theorem restrictedTau_le_one (p : ℝ) (κ : Direction) (z : Sites) :
    restrictedTau p κ z ≤ 1 := measureReal_le_one

private theorem lastBondSummand_le (p : unitInterval) (f : Direction → Sites → ℝ≥0∞)
    (x : Sites) (ky : Direction × Sites) : lastBondSummand p f x ky ≤ f ky.1 ky.2 := by
  simpa only [lastBondSummand, mul_one] using mul_le_mul' (a := f ky.1 ky.2) le_rfl (mul_le_mul'
    (show ENNReal.ofReal (p : ℝ) ≤ 1 by simpa using ENNReal.ofReal_le_ofReal p.property.2)
    (show ENNReal.ofReal (restrictedTau p ky.1 (x + step ky.1 - ky.2)) ≤ 1 by
      simpa using ENNReal.ofReal_le_ofReal (restrictedTau_le_one p ky.1 (x + step ky.1 - ky.2))))

private theorem lastBondSum_inner_ne_top (p : unitInterval) {f : Direction → Sites → ℝ≥0∞}
    (hf : ∀ κ, (∑' y, f κ y) ≠ ⊤) (x : Sites) (κ : Direction) :
    (∑' y, lastBondSummand p f x (κ, y)) ≠ ⊤ :=
  ne_top_of_le_ne_top (hf κ) (ENNReal.tsum_le_tsum fun y => lastBondSummand_le p f x (κ, y))

private theorem lastBondSum_toReal (p : unitInterval) (f : Direction → Sites → ℝ≥0∞)
    (hf : ∀ κ, (∑' y, f κ y) ≠ ⊤) (x : Sites) :
    (∑' ky : Direction × Sites, lastBondSummand p f x ky).toReal =
      directedConvolution p (fun κ y => p * (f κ y).toReal) x := by
  rw [ENNReal.tsum_prod', tsum_fintype, directedConvolution,
    ENNReal.toReal_sum (fun κ _ => lastBondSum_inner_ne_top p hf x κ)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (lastBondSum_inner_ne_top p hf x κ)), conv]
  exact tsum_congr fun y => by
    simp only [lastBondSummand, ENNReal.toReal_mul, ENNReal.toReal_ofReal p.property.1,
      ENNReal.toReal_ofReal (restrictedTau_nonneg p κ _)]
    ring

private theorem psiKernel_mass_ne_top {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (s : CutState) (κ : Direction) : (∑' y, psiKernel p n κ s y) ≠ ⊤ :=
  ne_top_of_le_ne_top (xiKernel_mass_ne_top hτ n s)
    (ENNReal.tsum_le_tsum (fun y => psiKernel_le_xiKernel p n κ s y))

private theorem directedPsi_mass_ne_top {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (ι κ : Direction) : (∑' y, directedKernel p (fun m => psiKernel p m κ) n ι y) ≠ ⊤ :=
  ne_top_of_le_ne_top (directedXi_mass_ne_top hτ n ι)
    (ENNReal.tsum_le_tsum (directedKernel_mono p (fun m => psiKernel_le_xiKernel p m κ) n ι))

private theorem iteratedLastBond_toReal {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (s : CutState) (x : Sites) :
    ((cutStep (p : ℝ))^[n] (lastBondTerm p) s x).toReal = directedConvolution p
      (fun κ y => p * (psiKernel p n κ s y).toReal) x := by
  rw [congrFun (iteratedLastBond_eq hτ n x) s]
  exact lastBondSum_toReal p _ (psiKernel_mass_ne_top hτ n s) x

private theorem directedLastBond_toReal {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (ι : Direction) (x : Sites) :
    (directedKernel p (fun m => (cutStep (p : ℝ))^[m] (lastBondTerm p)) n ι x).toReal =
      directedConvolution p ((percolationCoefficients p).pi n ι) x := by
  rw [directedLastBond_eq hτ]
  exact lastBondSum_toReal p _ (directedPsi_mass_ne_top hτ n ι) x

private theorem directedLastBond_finite {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (ι : Direction) (x : Sites) :
    directedKernel p (fun m => (cutStep (p : ℝ))^[m] (lastBondTerm p)) n ι x ≠ ⊤ := by
  rw [directedLastBond_eq hτ, ENNReal.tsum_prod', tsum_fintype]
  exact ENNReal.sum_ne_top.mpr (fun κ _ => lastBondSum_inner_ne_top p (directedPsi_mass_ne_top hτ n ι) x κ)

/-! ## The directed and unrestricted finite identities -/

private theorem directed_extra_incident (ι : Direction) : ∀ b ∈ CutState.extraDeleted (directedState ι),
    CutState.start (directedState ι) ∈ b.val := by
  intro b hb
  change b ∈ ({edge (outgoing 0 ι)} : Set Bond) at hb
  rw [mem_singleton_iff.mp hb, root_edge]
  exact Sym2.mem_mk_left _ _

private theorem cutAlong_recursion {p : unitInterval} (hτ : Summable (tau p)) (n : ℕ)
    (s : CutState) (e : OrientedBond) (x : Sites) :
    cutAlong p ((cutStep (p : ℝ))^[n] (throughEvent p)) s e x +
      cutAlong p ((cutStep (p : ℝ))^[n + 1] (throughEvent p)) s e x =
    cutAlong p (xiKernel p n) s e x + cutAlong p ((cutStep (p : ℝ))^[n] (lastBondTerm p)) s e x := by
  rw [← cutAlong_add hτ, ← cutAlong_add hτ]
  unfold cutAlong
  congr 1
  apply lintegral_congr
  intro ω
  by_cases h : cutAllowed p s e ω
  · simp only [ite_eq_left h, Pi.add_apply]
    exact iterate_cut_recursion hτ n (CutState.afterCut s p e ω) (fun _ hb => hb.elim) x
  · simp only [ite_eq_right h]

private theorem directed_positive_recursion {p : unitInterval} (hτ : Summable (tau p))
    (n : ℕ) (ι : Direction) (x : Sites) :
    let U : ℕ → Kernel := fun m => (cutStep (p : ℝ))^[m] (throughEvent p)
    let B : ℕ → Kernel := fun m => (cutStep (p : ℝ))^[m] (lastBondTerm p)
    directedKernel p U (n + 1) ι x + directedKernel p U (n + 2) ι x =
      directedKernel p (xiKernel p) (n + 1) ι x + directedKernel p B (n + 1) ι x := by
  dsimp only
  simp only [directedKernel]
  rw [add_add_add_comm, iterate_cut_recursion hτ (n + 1) (directedState ι) (directed_extra_incident ι),
    cutAlong_recursion hτ n, add_add_add_comm]
  rfl

private theorem directed_zero_recursion {p : unitInterval} (hτ : Summable (tau p)) (ι : Direction)
    (x : Sites) :
    let A := ENNReal.ofReal (restrictedTau p ι x) + ENNReal.ofReal (mu p) *
      ENNReal.ofReal (restrictedTau p (opposite ι) (x - step ι))
    ENNReal.ofReal (tau p x) + cutStep p (throughEvent p) (directedState ι) x +
      cutAlong p (throughEvent p) initialState (outgoing 0 ι) x =
    A + (xiEvent p (directedState ι) x + lastBondTerm p (directedState ι) x) := by
  dsimp only
  calc
    _ = ENNReal.ofReal (restrictedTau p ι x) +
        (law (CutState.labels initialState p ⁻¹' CuttingEvent 0 {0} 0 x (outgoing 0 ι)) +
          cutAlong p (throughEvent p) initialState (outgoing 0 ι) x) +
        (throughEvent p (directedState ι) x + cutStep p (throughEvent p) (directedState ι) x) := by
      rw [initial_cut_partition]
      ac_rfl
    _ = _ := by
      rw [root_cut_complement hτ, firstCut_expansion hτ (directedState ι) (directed_extra_incident ι)]

private theorem directed_finite_identity {p : unitInterval} (hτ : Summable (tau p)) (hμ : 0 ≤ mu p)
    (M : ℕ) (hM : 1 ≤ M) (ι : Direction) (x : Sites) :
    let c := percolationCoefficients p
    tau p x = restrictedTau p ι x + mu p * restrictedTau p (opposite ι) (x - step ι) +
      (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n *
        (c.directedXi n ι x + directedConvolution p (c.pi n ι) x)) + c.directedRemainder M ι x := by
  let c := percolationCoefficients p
  let a₀ := tau p x - (restrictedTau p ι x + mu p * restrictedTau p (opposite ι) (x - step ι))
  let U : ℕ → Kernel := fun m => (cutStep (p : ℝ))^[m] (throughEvent p)
  let a : ℕ → ℝ
    | 0 => a₀
    | n + 1 => (directedKernel p U (n + 1) ι x).toReal
  let b n := c.directedXi n ι x + directedConvolution p (c.pi n ι) x
  have hR (n : ℕ) : directedKernel p U n ι x ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top (directedKernel_mass_ne_top hτ
      (A := fun m => cutMassFactor p ^ m * ENNReal.ofReal (chi p))
      (fun _ => ENNReal.mul_ne_top (ENNReal.pow_ne_top (cutMassFactor_ne_top p)) ENNReal.ofReal_ne_top)
      (iterate_cutStep_mass_le hτ (throughEvent_mass_le hτ)) n ι) x
  have hXi (n : ℕ) := ENNReal.ne_top_of_tsum_ne_top (directedXi_mass_ne_top hτ n ι) x
  have hRec (n : ℕ) : a n + a (n + 1) = b n := by
    cases n with
    | zero =>
      have h := congrArg ENNReal.toReal (directed_zero_recursion hτ ι x)
      have hAdd : (cutStep p (throughEvent p) (directedState ι) x +
          cutAlong p (throughEvent p) initialState (outgoing 0 ι) x) ≠ ⊤ := by
        simpa only [U, directedKernel, Function.iterate_zero_apply, Function.iterate_one] using hR 1
      have hξ : xiEvent p (directedState ι) x ≠ ⊤ := measure_ne_top law _
      have hB : lastBondTerm p (directedState ι) x ≠ ⊤ := by
        simpa only [directedKernel, add_zero, Function.iterate_zero_apply] using directedLastBond_finite hτ 0 ι x
      rw [add_assoc (ENNReal.ofReal (tau p x)),
        ENNReal.toReal_add ENNReal.ofReal_ne_top hAdd,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
          (ENNReal.add_ne_top.mpr ⟨hξ, hB⟩), ENNReal.toReal_add hξ hB,
        ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (tau_nonneg p x), ENNReal.toReal_ofReal hμ,
        ENNReal.toReal_ofReal (restrictedTau_nonneg p ι x),
        ENNReal.toReal_ofReal (restrictedTau_nonneg p (opposite ι) (x - step ι))] at h
      have hLast : (lastBondTerm p (directedState ι) x).toReal = directedConvolution p (c.pi 0 ι) x := by
        simpa only [directedKernel, add_zero, Function.iterate_zero_apply] using directedLastBond_toReal hτ 0 ι x
      change a₀ + (cutStep p (throughEvent p) (directedState ι) x +
        cutAlong p (throughEvent p) initialState (outgoing 0 ι) x).toReal =
        (xiEvent p (directedState ι) x + 0).toReal + directedConvolution p (c.pi 0 ι) x
      unfold a₀
      rw [add_zero]
      rw [← hLast]
      linear_combination h
    | succ n =>
      have h := congrArg ENNReal.toReal (directed_positive_recursion hτ n ι x)
      rw [ENNReal.toReal_add (hR (n + 1)) (hR (n + 2)),
        ENNReal.toReal_add (hXi (n + 1)) (directedLastBond_finite hτ (n + 1) ι x),
        directedLastBond_toReal hτ] at h
      exact h
  have h := alternating_recursion a b hRec M
  have hRem : (-1 : ℝ) ^ (M + 1) * a (M + 1) = c.directedRemainder M ι x := by
    cases M with
    | zero => omega
    | succ m => rfl
  rw [hRem] at h
  change a₀ = (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * b n) + c.directedRemainder M ι x at h
  unfold a₀ at h
  linear_combination h

private theorem summable_restricted_product (p : ℝ) (κ : Direction) (z : Sites)
    {f : Sites → ℝ} (hf : Summable (fun y => |f y|)) :
    Summable (fun y => restrictedTau p κ (z - y) * f y) := by
  apply Summable.of_abs
  refine hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun y => ?_
  rw [abs_mul, abs_of_nonneg (restrictedTau_nonneg p κ (z - y))]
  exact mul_le_of_le_one_left (abs_nonneg _) (restrictedTau_le_one p κ (z - y))

private theorem partialSum_directedConvolution (p : ℝ) (M : ℕ)
    {f : ℕ → Direction → Sites → ℝ} (hf : ∀ n κ, Summable (fun y => |f n κ y|)) (x : Sites) :
    (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * directedConvolution p (f n) x) =
      directedConvolution p (fun κ => partialSum M (fun n => f n κ)) x := by
  simp only [directedConvolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  let R (y : Sites) := restrictedTau p κ (x + step κ - y)
  change (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * ∑' y, R y * f n κ y) =
    ∑' y, R y * ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * f n κ y
  simp only [← tsum_mul_left, Finset.mul_sum]
  rw [← Summable.tsum_finsetSum (fun n _ =>
    (summable_restricted_product p κ (x + step κ) (hf n κ)).mul_left ((-1 : ℝ) ^ n))]
  exact tsum_congr fun y => Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _

private theorem xi_initial_normalized (p : unitInterval) (n : ℕ) (x : Sites) :
    (xiKernel p n initialState x).toReal = (if n = 0 then (if x = 0 then 1 else 0) else 0) +
      (percolationCoefficients p).xi n x := by
  by_cases hn : n = 0 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := hn
    change (law {ω : Labels | NoCut 0 (CutState.labels initialState p ω) {0} 0 0}).toReal = _
    rw [show {ω : Labels | NoCut 0 (CutState.labels initialState p ω) {0} 0 0} = univ by
        exact Set.eq_univ_of_forall (fun ω => noCut_at_root 0 (CutState.labels initialState p ω))]
    simp [percolationCoefficients]
  · simp only [percolationCoefficients, ite_eq_right hn]
    have h : (if n = 0 then (if x = 0 then (1 : ℝ) else 0) else 0) = 0 := by
      by_cases h : n = 0
      · simp [h, show x ≠ 0 from fun hx => hn ⟨h, hx⟩]
      · simp [h]
    simp only [h, zero_add]

private theorem psi_initial_normalized (p : unitInterval) (hμ : 0 < mu p) (n : ℕ) (κ : Direction)
    (y : Sites) :
    (p : ℝ) * (psiKernel p n κ initialState y).toReal =
      (if n = 0 ∧ y = 0 then mu p else 0) + mu p * (percolationCoefficients p).psi n κ y := by
  by_cases h : n = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    have he : incoming 0 κ = outgoing 0 (opposite κ) := by
      apply Subtype.ext
      change (0, 0 - step κ) = (0, 0 + step (opposite κ))
      rw [step_opposite, sub_eq_add_neg]
    simp only [psiKernel, Function.iterate_zero_apply, psiEvent, he, root_cut_weight,
      percolationCoefficients, and_self, ite_true, mul_zero, add_zero]
  · simp only [percolationCoefficients, ite_eq_right h, zero_add]
    field_simp

private theorem initialLastBond_toReal {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) pc)
    (hτ : Summable (tau p)) (n : ℕ) (x : Sites) :
    ((cutStep (p : ℝ))^[n] (lastBondTerm p) initialState x).toReal =
      (if n = 0 then mu p * ∑ κ, restrictedTau p κ (x + step κ) else 0) +
      mu p * directedConvolution p ((percolationCoefficients p).psi n) x := by
  have hμ := (mu_bounds_subcritical hp).1
  rw [iteratedLastBond_toReal hτ, directedConvolution, directedConvolution]
  rw [show (if n = 0 then mu p * ∑ κ, restrictedTau p κ (x + step κ) else 0) =
      ∑ κ, (if n = 0 then mu p * restrictedTau p κ (x + step κ) else 0) by
        by_cases hn : n = 0 <;> simp [hn, Finset.mul_sum], Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  unfold conv
  simp_rw [psi_initial_normalized p hμ, mul_add, mul_left_comm (restrictedTau p κ _) (mu p)]
  have h₁ : Summable (fun y => restrictedTau p κ (x + step κ - y) *
      (if n = 0 ∧ y = 0 then mu p else 0)) :=
    summable_of_ne_finset_zero (s := {0}) fun y hy => by
      simp [show y ≠ 0 from fun h => hy (Finset.mem_singleton.mpr h)]
  have h₂ := summable_restricted_product p κ (x + step κ)
    ((percolationCoefficients_order_summable hp n).2.2 κ).2.2.1
  rw [h₁.tsum_add (h₂.mul_left (mu p)), tsum_mul_left]
  congr 1
  rw [tsum_eq_single 0 (f := fun y => restrictedTau p κ (x + step κ - y) *
    (if n = 0 ∧ y = 0 then mu p else 0))]
  · by_cases hn : n = 0 <;> simp [hn, mul_comm]
  · intro y hy
    simp [hy]

private theorem alternating_origin (M : ℕ) (C : ℝ) :
    (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * (if n = 0 then C else 0)) = C := by
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ,
    ite_true, pow_zero, one_mul]

private theorem unrestricted_finite_identity {p : unitInterval} (hp : (p : ℝ) ∈ Ioo (0 : ℝ) pc)
    (hτ : Summable (tau p)) (M : ℕ) (x : Sites) :
    let c := percolationCoefficients p
    tau p x = (if x = 0 then 1 else 0) + partialSum M c.xi x + c.remainder M x +
      mu p * ((∑ κ, restrictedTau p κ (x + step κ)) +
        directedConvolution p (fun κ => partialSum M (fun n => c.psi n κ)) x) := by
  have h := (finite_cut_expansion hτ initialState (fun _ hb => hb.elim) M x).1
  simp only [initial_through, ENNReal.toReal_ofReal (tau_nonneg p x), xi_initial_normalized,
    initialLastBond_toReal hp hτ, mul_add, Finset.sum_add_distrib, alternating_origin,
    mul_left_comm ((-1 : ℝ) ^ _) (mu p), ← Finset.mul_sum] at h
  rw [partialSum_directedConvolution p M (fun n κ =>
    ((percolationCoefficients_order_summable hp n).2.2 κ).2.2.1)] at h
  dsimp only
  simp only [partialSum, percolationCoefficients] at h ⊢
  rw [h]
  ring

private theorem directed_remainder_le {p : unitInterval} (hτ : Summable (tau p)) (M : ℕ)
    (ι : Direction) (x : Sites) :
    |(percolationCoefficients p).directedRemainder M ι x| ≤
      directedConvolution p ((percolationCoefficients p).pi M ι) x := by
  rw [← directedLastBond_toReal hτ]
  simp only [percolationCoefficients, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.toReal_mono (directedLastBond_finite hτ M ι x) (directedKernel_mono p ?_ M ι x)
  intro m
  unfold remainderKernel
  rw [Function.iterate_succ_apply]
  exact ((cutStep_mono (p : ℝ)).iterate m) (cutStep_through_le p)

/-- [PROVED] The six event-defined kernels satisfy both normalized finite NoBLE
identities and both absolute remainder estimates of Fitzner–van der Hofstad v2,
Proposition 2.1 and §3.3, (3.45) and (3.52). -/
theorem percolationCoefficients_finiteExpansion {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) :
    (percolationCoefficients p).FiniteExpansion p := by
  let r : unitInterval := ⟨p, subcritical_parameter hp⟩
  have hτ : Summable (tau r) := subcritical_tau_summable hp
  have hμ := (mu_bounds_subcritical hp).1
  refine fun M hM => ⟨unrestricted_finite_identity (p := r) hp hτ M, fun ι x => ?_, fun x => ?_,
    directed_remainder_le hτ M⟩
  · have h := directed_finite_identity hτ hμ.le M hM ι x
    simp only [mul_add, Finset.sum_add_distrib] at h
    rw [partialSum_directedConvolution p M (fun n κ =>
      ((percolationCoefficients_order_summable hp n).2.2 ι).2.2.2 κ)] at h
    simp only [partialSum] at h ⊢
    linear_combination h
  · have h := (finite_cut_expansion hτ initialState (fun _ hb => hb.elim) M x).2
    dsimp only at h
    rw [initialLastBond_toReal hp hτ, ite_eq_right (by omega : M ≠ 0), zero_add] at h
    simpa only [percolationCoefficients, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg ENNReal.toReal_nonneg] using h

private theorem restrictedTau_le_tau (p : ℝ) (κ : Direction) (z : Sites) :
    restrictedTau p κ z ≤ tau p z :=
  measureReal_mono fun _ h => Relation.ReflTransGen.mono (fun _ _ h' => h'.1) _ _ h

private theorem sum_tau_shift (p : ℝ) (x : Sites) :
    (∑ κ, tau p (x + step κ)) = 20 * conv J (tau p) x := by
  calc
    _ = ∑ κ : Direction, tau p (x - (directionEquiv κ).val) := by
      refine Finset.sum_congr rfl fun κ _ => ?_
      change tau p (x + step κ) = tau p (x - signedStep κ)
      rw [signedStep_eq, sub_neg_eq_add]
    _ = ∑ t ∈ unitSteps dd, tau p (x - t) := by
      rw [Equiv.sum_comp directionEquiv (fun t => tau p (x - t.val)), Finset.univ_eq_attach]
      exact Finset.sum_attach (unitSteps dd) (fun t => tau p (x - t))
    _ = _ := by
      rw [conv_comm J (tau p), conv]
      simp_rw [mul_comm (tau p (_ - _)), J_support_sum]
      ring

/-- [PROVED] The leading restricted sum in the finite expansion is bounded by
the unrestricted open step convolved with the two-point function. -/
theorem percolationLeadingStep_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) (x : Sites) :
    mu p * (∑ κ, restrictedTau p κ (x + step κ)) ≤ 20 * p * conv J (tau p) x := by
  have hμ := (mu_bounds_subcritical hp).1.le
  have h : (∑ κ, restrictedTau p κ (x + step κ)) ≤ ∑ κ, tau p (x + step κ) :=
    Finset.sum_le_sum fun κ _ => restrictedTau_le_tau p κ _
  calc
    _ ≤ p * ∑ κ, tau p (x + step κ) :=
      (mul_le_mul_of_nonneg_left h hμ).trans (mul_le_mul_of_nonneg_right
        (mu_le_parameter ⟨p, subcritical_parameter hp⟩) (Finset.sum_nonneg fun κ _ => tau_nonneg p _))
    _ = _ := by rw [sum_tau_shift]; ring

private theorem directedConvolution_le_openStep {p : ℝ} (hτ : Summable (tau p))
    {f : Direction → Sites → ℝ} {g : Sites → ℝ} (hf : ∀ κ y, 0 ≤ f κ y)
    (hfg : ∀ κ y, f κ y ≤ g y) (hg₀ : ∀ y, 0 ≤ g y) (hg : Summable g) (x : Sites) :
    directedConvolution p f x ≤ conv (fun z => 20 * conv J (tau p) z) g x := by
  have hterm (κ : Direction) := summable_conv_term hτ hg (tau_nonneg p) hg₀ (x + step κ)
  have hle (κ : Direction) (y : Sites) :
      restrictedTau p κ (x + step κ - y) * f κ y ≤ tau p (x + step κ - y) * g y :=
    mul_le_mul (restrictedTau_le_tau p κ _) (hfg κ y) (hf κ y) (tau_nonneg p _)
  calc
    _ ≤ ∑ κ, ∑' y, tau p (x + step κ - y) * g y := Finset.sum_le_sum fun κ _ =>
      ((hterm κ).of_nonneg_of_le (fun y => mul_nonneg (restrictedTau_nonneg p κ _) (hf κ y))
        (hle κ)).tsum_le_tsum (hle κ) (hterm κ)
    _ = _ := by
      rw [← Summable.tsum_finsetSum (fun κ _ => hterm κ), conv]
      refine tsum_congr fun y => ?_
      rw [← Finset.sum_mul]
      simp_rw [add_sub_right_comm x, sum_tau_shift]

private theorem directedConvolution_mul (p a : ℝ) (f : Direction → Sites → ℝ) (x : Sites) :
    a * directedConvolution p f x = directedConvolution p (fun κ y => a * f κ y) x := by
  rw [directedConvolution, directedConvolution, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [conv, conv, ← tsum_mul_left]
  exact tsum_congr fun y => mul_left_comm _ _ _

/-- [PROVED] The two finite remainders are bounded by convolution of the last
positive coefficient with the unrestricted kernel `20 p J * τₚ`. -/
theorem percolationRemainders_le_openStep {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) {M : ℕ}
    (hM : 1 ≤ M) (x : Sites) :
    let c := percolationCoefficients p
    let K := fun z => 20 * p * conv J (tau p) z
    |c.remainder M x| ≤ conv K (c.xi M) x ∧
      ∀ ι, |c.directedRemainder M ι x| ≤ conv K (c.directedXi M ι) x := by
  let r : unitInterval := ⟨p, subcritical_parameter hp⟩
  let c := percolationCoefficients p
  have hμ := (mu_bounds_subcritical hp).1
  have hτ := subcritical_tau_summable hp
  have hpt (y : Sites) := percolationCoefficients_pointwise r hτ hμ M y
  have hf := (percolationCoefficients_finiteExpansion hp M hM).2.2
  have hmass := percolationCoefficients_order_summable hp M
  have hscale (g : Sites → ℝ) : conv (fun z => 20 * conv J (tau p) z) (fun y => p * g y) x =
      conv (fun z => 20 * p * conv J (tau p) z) g x := tsum_congr fun _ => by ring
  refine ⟨(hf.1 x).trans ?_, fun ι => (hf.2 ι x).trans ?_⟩
  · rw [directedConvolution_mul, ← hscale]
    apply directedConvolution_le_openStep hτ
    · exact fun κ y => mul_nonneg hμ.le ((hpt y).2 κ).2.1
    · intro κ y
      have h := mul_le_mul_of_nonneg_left ((hpt y).2 κ).2.2.1 hμ.le
      change mu p * c.psi M κ y ≤ mu p * (p / mu p * c.xi M y) at h
      have hscale' : mu p * (p / mu p) = p := by field_simp
      simpa only [← mul_assoc, hscale'] using h
    · exact fun y => mul_nonneg hp.1.le (hpt y).1
    · exact hmass.1.of_abs.mul_left p
  · rw [← hscale]
    apply directedConvolution_le_openStep hτ
    · exact fun κ y => (((hpt y).2 ι).2.2.2 κ).1
    · exact fun κ y => (((hpt y).2 ι).2.2.2 κ).2
    · exact fun y => mul_nonneg hp.1.le ((hpt y).2 ι).1
    · exact ((hmass.2.2 ι).1.of_abs).mul_left p

end MSF10.NoBLE
