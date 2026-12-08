import MSF10.NoBLENormalization
import MSF10.NoBLEConvergence

/-! Symmetry, moment bounds and the conditional Fourier equation for the subcritical NoBLE. -/

noncomputable section

namespace MSF10.NoBLE

open Filter Function MeasureTheory Set
open MSF.Highdim (spreadGraph SpreadBond SpreadWgt)
open WP2 (Site)
open scoped Classical ENNReal Matrix Topology

open private step opposite hasSummableMajorant partialSum directedConvolution signedFourier from MSF10.InputDefinitions
open private restrictedTau_summable from MSF10.NoBLEConvergence
open private Open Reach Via NoCut C Pivot edge head tail off within avoids via_iff noCut_iff
  noCut_measurable measure_open_connection line from MSF10.ClassicalLaceIdentity
open private law CutState CutState.mk CutState.start CutState.through CutState.isolated CutState.extraDeleted
  CutState.deleted CutState.labels CutState.afterCluster CutState.afterCut
  cutAlong cutStep cutAllowed xiEvent psiEvent xiKernel psiKernel directedKernel
  outgoing incoming initialState directedState step_opposite deletedLabels deletedLabels_measurable
  cutAlong_le deletedLabels_open
  from MSF10.NoBLEIdentification
open private cutAllowed_measurable subcritical_parameter incomingEquiv incomingEquiv_apply
  restrictedTau_nonneg from MSF10.NoBLENormalization
open private neg_adj from MSF10.PivotalIdentity
open private mapBond pullLabels pullLabels_preserving opened_pullLabels
  conv_nonneg summable_conv summable_conv_term character_norm character_add fourier_summable
  fourier_of_even from MSF10.OdeBlock
open private opened_eq from MSF10.ClassicalLacePivotal
open private HasMoment normsq_nonneg normsq_add_le conv_moment tau_moment moment_of_nonneg
  from MSF10.Continuation
open private tau_nonneg tau_param_mono from MSF10.Subcritical
open private pTwo_pos chi_start mem_some_bin from MSF10.Bins

private abbrev Sites := Site dd
private abbrev Bond := SpreadBond dd 1
private abbrev OrientedBond := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)
private abbrev Labels := SpreadWgt dd 1

private def reflectBond : Bond → Bond := mapBond (Equiv.neg Sites) neg_adj

private theorem reflectBond_involutive : Involutive reflectBond := by
  intro b
  apply Subtype.ext
  change Sym2.map Neg.neg (Sym2.map Neg.neg b.val) = b.val
  induction b.val using Sym2.inductionOn with
  | _ a z => simp

private def reflectOriented : OrientedBond ≃ OrientedBond :=
  Involutive.toPerm (f := fun e => ⟨(-tail e, -head e), (neg_adj _ _).mpr e.property⟩)
    fun _ => Subtype.ext (Prod.ext (neg_neg _) (neg_neg _))

@[local simp] private theorem reflectOriented_tail (e : OrientedBond) :
    tail (reflectOriented e) = -tail e := rfl

@[local simp] private theorem reflectOriented_head (e : OrientedBond) :
    head (reflectOriented e) = -head e := rfl

@[local simp] private theorem reflectOriented_edge (e : OrientedBond) :
    edge (reflectOriented e) = reflectBond (edge e) := rfl

private def reflectLabels : Labels ≃ᵐ Labels where
  toEquiv := Involutive.toPerm (f := pullLabels (Equiv.neg Sites) neg_adj) fun ω => by
    funext b
    exact congrArg ω (reflectBond_involutive b)
  measurable_toFun := (pullLabels_preserving (Equiv.neg Sites) neg_adj).measurable
  measurable_invFun := (pullLabels_preserving (Equiv.neg Sites) neg_adj).measurable

private theorem reflectLabels_preserving : MeasurePreserving reflectLabels law law :=
  pullLabels_preserving (Equiv.neg Sites) neg_adj

private def reflectState (s : CutState) : CutState :=
  CutState.mk (-CutState.start s) (Neg.neg ⁻¹' CutState.through s)
    (Neg.neg ⁻¹' CutState.isolated s) (reflectBond ⁻¹' CutState.extraDeleted s)

@[local simp] private theorem neg_preimage_singleton (z : Sites) :
    Neg.neg ⁻¹' ({z} : Set Sites) = {-z} := by
  ext x
  exact neg_eq_iff_eq_neg

private theorem reflectState_deleted (s : CutState) (b : Bond) :
    b ∈ CutState.deleted (reflectState s) ↔ reflectBond b ∈ CutState.deleted s := by
  have hExterior (b : Sym2 Sites) :
      (∀ z ∈ b, -z ∉ CutState.isolated s) ↔ (∀ z ∈ Sym2.map Neg.neg b, z ∉ CutState.isolated s) := by
    induction b using Sym2.inductionOn with
    | _ a z =>
      change (∀ y ∈ s(a, z), -y ∉ CutState.isolated s) ↔
        (∀ y ∈ s(-a, -z), y ∉ CutState.isolated s)
      simp only [Sym2.mem_iff, or_imp, forall_and, forall_eq]
  change (¬ ∀ z ∈ b.val, -z ∉ CutState.isolated s) ∨ reflectBond b ∈ CutState.extraDeleted s ↔
    (¬ ∀ z ∈ (reflectBond b).val, z ∉ CutState.isolated s) ∨ reflectBond b ∈ CutState.extraDeleted s
  exact or_congr (not_congr (hExterior b.val)) Iff.rfl

private theorem labels_reflect (p : ℝ) (s : CutState) (ω : Labels) :
    CutState.labels s p (reflectLabels ω) = reflectLabels (CutState.labels (reflectState s) p ω) := by
  funext b
  change (if b ∉ CutState.deleted s ∧ (ω (reflectBond b) : ℝ) ≤ p then (0 : unitInterval) else 1) =
    (if reflectBond b ∉ CutState.deleted (reflectState s) ∧ (ω (reflectBond b) : ℝ) ≤ p then 0 else 1)
  rw [reflectState_deleted, reflectBond_involutive]

private theorem open_reflect (p : unitInterval) (ω : Labels) (a b : Sites) :
    Open p (reflectLabels ω) a b ↔ Open p ω (-a) (-b) :=
  (opened_eq _ _ _ _).trans ((opened_pullLabels (Equiv.neg Sites) neg_adj _ _ _ _).trans
    (opened_eq _ _ _ _).symm)

private theorem reach_reflect {R Q : Sites → Sites → Prop}
    (h : ∀ a b, R a b ↔ Q (-a) (-b)) (a b : Sites) :
    Reach R a b ↔ Reach Q (-a) (-b) := by
  refine ⟨Relation.ReflTransGen.lift Neg.neg (fun x y => (h x y).mp) _ _, fun hab => ?_⟩
  have hback (x y : Sites) (hxy : Q x y) : R (-x) (-y) :=
    (h (-x) (-y)).mpr (by simpa only [neg_neg] using hxy)
  simpa only [Function.onFun, neg_neg] using Relation.ReflTransGen.lift Neg.neg hback _ _ hab

private theorem cluster_reflect (p : unitInterval) (ω : Labels) (e : OrientedBond) (a b : Sites) :
    b ∈ C p (reflectLabels ω) e a ↔ -b ∈ C p ω (reflectOriented e) (-a) := by
  change Reach (off (Open p (reflectLabels ω)) e) a b ↔
    Reach (off (Open p ω) (reflectOriented e)) (-a) (-b)
  apply reach_reflect
  intro x y
  refine and_congr (open_reflect p ω x y) (not_congr ?_)
  exact (Sym2.map.injective (neg_injective : Injective (Neg.neg : Sites → Sites))).eq_iff.symm

private theorem via_reflect (p : unitInterval) (ω : Labels) (A : Set Sites) (a b : Sites) :
    Via p (reflectLabels ω) A a b ↔ Via p ω (Neg.neg ⁻¹' A) (-a) (-b) := by
  simp only [via_iff, avoids, mem_preimage, neg_neg]
  refine and_congr (reach_reflect (open_reflect p ω) a b) (not_congr (and_congr_right fun _ =>
    and_congr_right fun _ => ?_))
  apply reach_reflect
  intro x y
  simp only [within, mem_compl_iff, mem_preimage, neg_neg, open_reflect]

private theorem pivot_reflect (p : unitInterval) (ω : Labels) (e : OrientedBond) (a b : Sites) :
    Pivot p (reflectLabels ω) a b e ↔ Pivot p ω (-a) (-b) (reflectOriented e) := by
  simp only [Pivot, reflectOriented_tail, reflectOriented_head, open_reflect, cluster_reflect]

private theorem noCut_reflect (p : unitInterval) (ω : Labels) (A : Set Sites) (a b : Sites) :
    NoCut p (reflectLabels ω) A a b ↔ NoCut p ω (Neg.neg ⁻¹' A) (-a) (-b) := by
  simp only [noCut_iff, via_reflect, pivot_reflect]
  refine and_congr_right fun _ => not_congr ?_
  exact reflectOriented.exists_congr (fun _ => Iff.rfl)

private theorem reflectState_afterCut (p : ℝ) (s : CutState) (e : OrientedBond) (ω : Labels) :
    reflectState (CutState.afterCut s p e (reflectLabels ω)) =
      CutState.afterCut (reflectState s) p (reflectOriented e) ω := by
  have hCluster : (Neg.neg ⁻¹' C 0 (CutState.labels s p (reflectLabels ω)) e (CutState.start s) :
      Set Sites) = C 0 (CutState.labels (reflectState s) p ω) (reflectOriented e) (-CutState.start s) := by
    ext z
    simp only [mem_preimage, labels_reflect, cluster_reflect, neg_neg]
  change CutState.mk (-head e)
    (Neg.neg ⁻¹' (C 0 (CutState.labels s p (reflectLabels ω)) e (CutState.start s) ∪
      CutState.isolated s)) (Neg.neg ⁻¹' {tail e}) (reflectBond ⁻¹' ∅) =
    CutState.mk (-head e) (C 0 (CutState.labels (reflectState s) p ω) (reflectOriented e)
      (-CutState.start s) ∪ Neg.neg ⁻¹' CutState.isolated s) {-tail e} ∅
  rw [preimage_union, hCluster, neg_preimage_singleton, preimage_empty]

private theorem cutAllowed_reflect (p : ℝ) (s : CutState) (e : OrientedBond) (ω : Labels) :
    cutAllowed p s e (reflectLabels ω) ↔ cutAllowed p (reflectState s) (reflectOriented e) ω := by
  have hThrough :
      -head e ∈ CutState.through (reflectState (CutState.afterCut s p e (reflectLabels ω))) ↔
        head e ∈ CutState.through (CutState.afterCut s p e (reflectLabels ω)) := by
    simp [reflectState]
  rw [reflectState_afterCut] at hThrough
  simp only [cutAllowed, reflectOriented_edge, reflectOriented_tail, reflectOriented_head,
    reflectState_deleted, labels_reflect, noCut_reflect, hThrough]
  rw [reflectBond_involutive]
  rfl

private theorem reflect_initial : reflectState initialState = initialState := by
  simp [reflectState, initialState]

private theorem reflect_outgoing (x : Sites) (ι : Direction) :
    reflectOriented (outgoing x ι) = outgoing (-x) (opposite ι) := by
  apply Subtype.ext
  change (-x, -(x + step ι)) = (-x, -x + step (opposite ι))
  rw [step_opposite, neg_add]

private theorem reflect_incoming (x : Sites) (κ : Direction) :
    reflectOriented (incoming x κ) = incoming (-x) (opposite κ) := by
  apply Subtype.ext
  change (-x, -(x - step κ)) = (-x, -x - step (opposite κ))
  exact Prod.ext rfl (by rw [step_opposite]; abel_nf)

private theorem reflect_directed (ι : Direction) :
    reflectState (directedState ι) = directedState (opposite ι) := by
  have he := congrArg edge (reflect_outgoing 0 ι)
  simp only [reflectOriented_edge, neg_zero] at he
  have hBond : reflectBond ⁻¹' {edge (outgoing 0 ι)} = {edge (outgoing 0 (opposite ι))} := by
    ext b
    simp only [mem_preimage, mem_singleton_iff, ← he]
    exact reflectBond_involutive.eq_iff
  simp [reflectState, directedState, step_opposite, hBond]

private theorem cutAlong_reflect (p : ℝ) {K L : CutState → Sites → ℝ≥0∞}
    (h : ∀ s x, L (reflectState s) (-x) = K s x) (s : CutState) (e : OrientedBond) (x : Sites) :
    cutAlong p L (reflectState s) (reflectOriented e) (-x) = cutAlong p K s e x := by
  unfold cutAlong
  congr 1
  calc
    _ = ∫⁻ ω, (if cutAllowed p s e (reflectLabels ω) then
          K (CutState.afterCut s p e (reflectLabels ω)) x else 0) ∂law := by
      apply lintegral_congr
      intro ω
      rw [cutAllowed_reflect, ← reflectState_afterCut, h]
    _ = _ := (MeasurePreserving.lintegral_map_equiv
      (fun ω => if cutAllowed p s e ω then K (CutState.afterCut s p e ω) x else 0)
      reflectLabels reflectLabels_preserving).symm

private theorem iterate_cutStep_reflect (p : ℝ) {K L : CutState → Sites → ℝ≥0∞}
    (h : ∀ s x, L (reflectState s) (-x) = K s x) (n : ℕ) (s : CutState) (x : Sites) :
    (cutStep p)^[n] L (reflectState s) (-x) = (cutStep p)^[n] K s x := by
  induction n generalizing s x with
  | zero => exact h s x
  | succ n ih =>
    simp only [Function.iterate_succ_apply', cutStep]
    rw [← reflectOriented.tsum_eq]
    exact tsum_congr fun e => cutAlong_reflect p ih s e x

private theorem xiEvent_reflect (p : ℝ) (s : CutState) (x : Sites) :
    xiEvent p (reflectState s) (-x) = xiEvent p s x := by
  let E := {ω | NoCut 0 (CutState.labels s p ω) (CutState.through s) (CutState.start s) x}
  have hE : MeasurableSet E := (noCut_measurable 0 _ _ _).setOf.preimage (deletedLabels_measurable p _)
  have hpre : reflectLabels ⁻¹' E =
      {ω | NoCut 0 (CutState.labels (reflectState s) p ω)
        (CutState.through (reflectState s)) (CutState.start (reflectState s)) (-x)} := by
    ext ω
    change NoCut 0 (CutState.labels s p (reflectLabels ω)) (CutState.through s) (CutState.start s) x ↔ _
    rw [labels_reflect, noCut_reflect]
    rfl
  have hmeasure := reflectLabels_preserving.measure_preimage hE.nullMeasurableSet
  rw [hpre] at hmeasure
  exact hmeasure

private theorem psiEvent_reflect (p : unitInterval) (κ : Direction) (s : CutState) (x : Sites) :
    psiEvent p (opposite κ) (reflectState s) (-x) = psiEvent p κ s x := by
  have hpre : reflectLabels ⁻¹' {ω | cutAllowed p s (incoming x κ) ω} =
      {ω | cutAllowed p (reflectState s) (incoming (-x) (opposite κ)) ω} := by
    ext ω
    change cutAllowed p s (incoming x κ) (reflectLabels ω) ↔
      cutAllowed p (reflectState s) (incoming (-x) (opposite κ)) ω
    rw [cutAllowed_reflect, reflect_incoming]
  have hmeasure := reflectLabels_preserving.measure_preimage
    (cutAllowed_measurable p s (incoming x κ)).nullMeasurableSet
  rw [hpre] at hmeasure
  exact hmeasure

private theorem directedKernel_reflect (p : ℝ) {K L : ℕ → CutState → Sites → ℝ≥0∞}
    (h : ∀ n s x, L n (reflectState s) (-x) = K n s x) (n : ℕ) (ι : Direction) (x : Sites) :
    directedKernel p L n (opposite ι) (-x) = directedKernel p K n ι x := by
  simp only [directedKernel, ← reflect_directed, h]
  cases n with
  | zero => rfl
  | succ n =>
    rw [show outgoing 0 (opposite ι) = reflectOriented (outgoing 0 ι) by rw [reflect_outgoing, neg_zero]]
    exact congrArg (_ + ·) (by
      simpa only [reflect_initial] using cutAlong_reflect p (h n) initialState (outgoing 0 ι) x)

/-- [PROVED] Reflection of the label law preserves the cut recursion and reverses the
directions of the terminal and initial bonds. These are the reflection identities
used by `Coefficients.PositiveBounds`. -/
theorem percolationCoefficients_reflection {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) (n : ℕ) (x : Sites) :
    let c := percolationCoefficients p
    c.xi n (-x) = c.xi n x ∧ ∀ ι,
      c.directedXi n (opposite ι) (-x) = c.directedXi n ι x ∧
      c.psi n (opposite ι) (-x) = c.psi n ι x ∧
      ∀ κ, c.pi n (opposite ι) (opposite κ) (-x) = c.pi n ι κ x := by
  let r : unitInterval := ⟨p, subcritical_parameter hp⟩
  have hXi (n s x) : xiKernel p n (reflectState s) (-x) = xiKernel p n s x :=
    iterate_cutStep_reflect p (xiEvent_reflect p) n s x
  have hPsi (κ n s x) : psiKernel p n (opposite κ) (reflectState s) (-x) = psiKernel p n κ s x :=
    iterate_cutStep_reflect p (psiEvent_reflect r κ) n s x
  have hXi₀ := hXi n initialState x
  have hPsi₀ (κ) := hPsi κ n initialState x
  simp only [reflect_initial] at hXi₀ hPsi₀
  simp only [percolationCoefficients, neg_eq_zero, hXi₀, hPsi₀,
    directedKernel_reflect p hXi, directedKernel_reflect p (hPsi _), implies_true, and_self]

private theorem moment_about {f : Sites → ℝ} (hf : HasMoment f) (z : Sites) :
    Summable (fun x => normsq (x - z) * |f x|) := by
  refine ((hf.2.add (hf.1.mul_left (normsq (-z)))).mul_left 2).of_nonneg_of_le
    (fun x => mul_nonneg (normsq_nonneg _) (abs_nonneg _)) fun x => ?_
  simpa only [sub_eq_add_neg, add_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right (normsq_add_le x (-z)) (abs_nonneg (f x))

private theorem moment_translate {f : Sites → ℝ} (hf : HasMoment f) (z : Sites) :
    HasMoment (fun x => f (x + z)) := by
  refine ⟨(Equiv.addRight z).summable_iff.mpr hf.1, ?_⟩
  refine ((Equiv.addRight z).summable_iff.mpr (moment_about hf z)).congr fun x => ?_
  change normsq (x + z - z) * |f (x + z)| = _
  rw [add_sub_cancel_right]

private def xiRowBound (p : ℝ) : ℕ → Sites → ℝ
  | 0 => tau p
  | n + 1 => fun x => p * ∑ κ : Direction, conv (xiRowBound p n) (tau p) (x + step κ)

private theorem xiRowBound_moment {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) (n : ℕ) :
    HasMoment (xiRowBound p n) ∧ ∀ x, 0 ≤ xiRowBound p n x := by
  induction n with
  | zero => exact ⟨tau_moment ⟨hp.1.le, hp.2⟩, tau_nonneg p⟩
  | succ n ih =>
    let f := conv (xiRowBound p n) (tau p)
    have hf₀ := conv_nonneg ih.2 (tau_nonneg p)
    have hf : HasMoment f := conv_moment ih.1 (tau_moment ⟨hp.1.le, hp.2⟩) ih.2 (tau_nonneg p)
    have hs (κ : Direction) := moment_of_nonneg (moment_translate hf (step κ)) (fun x => hf₀ _)
    have hn (x) : 0 ≤ xiRowBound p (n + 1) x :=
      mul_nonneg hp.1.le (Finset.sum_nonneg fun κ _ => hf₀ _)
    refine ⟨?_, hn⟩
    change Summable (fun x => |xiRowBound p (n + 1) x|) ∧
      Summable (fun x => normsq x * |xiRowBound p (n + 1) x|)
    simp only [abs_of_nonneg (hn _)]
    refine ⟨(summable_sum (s := Finset.univ) fun κ _ => (hs κ).1).mul_left p, ?_⟩
    refine ((summable_sum (s := Finset.univ) fun κ _ => (hs κ).2).mul_left p).congr fun x => ?_
    change p * (∑ κ, normsq x * f (x + step κ)) = normsq x * (p * ∑ κ, f (x + step κ))
    rw [← Finset.mul_sum, mul_left_comm]

private theorem cutAlong_le_of_displacement {p : unitInterval} {K : CutState → Sites → ℝ≥0∞}
    {f : Sites → ℝ}
    (hK : ∀ s x, K s x ≤ ENNReal.ofReal (f (x - CutState.start s)))
    (s : CutState) (e : OrientedBond) (x : Sites) :
    cutAlong p K s e x ≤ ENNReal.ofReal ((p : ℝ) * (tau p (tail e - CutState.start s) * f (x - head e))) := by
  have h := cutAlong_le (p := p) (K := fun _ _ => ENNReal.ofReal (f (x - head e)))
    (fun _ _ => le_rfl) s e x
  rw [ENNReal.ofReal_mul p.property.1, ENNReal.ofReal_mul (tau_nonneg _ _)]
  refine le_trans ?_ h
  unfold cutAlong
  refine mul_le_mul' le_rfl (lintegral_mono fun ω => ?_)
  split
  · exact hK _ _
  · exact le_rfl

private theorem xiKernel_succ (p : ℝ) (n : ℕ) :
    xiKernel p (n + 1) = cutStep p (xiKernel p n) := Function.iterate_succ_apply' _ _ _

private theorem xiKernel_le_rowBound {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) (n : ℕ)
    (s : CutState) (x : Sites) :
    xiKernel p n s x ≤ ENNReal.ofReal (xiRowBound p n (x - CutState.start s)) := by
  let r : unitInterval := ⟨p, subcritical_parameter hp⟩
  induction n generalizing s x with
  | zero =>
    change xiEvent p s x ≤ line r (x - CutState.start s)
    rw [← measure_open_connection]
    exact measure_mono fun _ h => h.1.1.mono (deletedLabels_open r _ _) _ _
  | succ n ih =>
    let f := xiRowBound p n
    obtain ⟨hf, hf₀⟩ := xiRowBound_moment hp n
    rw [xiKernel_succ]
    have hf' := (moment_of_nonneg hf hf₀).1
    have hτ := subcritical_tau_summable hp
    refine (ENNReal.tsum_le_tsum (fun e => cutAlong_le_of_displacement (p := r) ih s e x)).trans_eq ?_
    rw [← incomingEquiv.tsum_eq, ENNReal.tsum_prod', tsum_fintype]
    simp only [incomingEquiv_apply, xiRowBound]
    rw [ENNReal.ofReal_mul hp.1.le, ENNReal.ofReal_sum_of_nonneg (fun κ _ => conv_nonneg hf₀ (tau_nonneg p) _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro κ _
    change (∑' y : Sites, ENNReal.ofReal (p * (tau p (y - CutState.start s) * f (x - (y - step κ))))) =
      ENNReal.ofReal p * ENNReal.ofReal (conv f (tau p) (x - CutState.start s + step κ))
    simp only [ENNReal.ofReal_mul hp.1.le, ENNReal.tsum_mul_left]
    congr 1
    change (∑' y : Sites, ENNReal.ofReal (tau p (y - CutState.start s) * f (x - (y - step κ)))) =
      ENNReal.ofReal (conv f (tau p) (x - CutState.start s + step κ))
    rw [← (Equiv.addRight (CutState.start s)).tsum_eq, conv,
      ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf₀ _) (tau_nonneg _ _))
      (summable_conv_term hf' hτ hf₀ (tau_nonneg p) (x - CutState.start s + step κ))]
    apply tsum_congr
    intro y
    change ENNReal.ofReal (tau p (y + CutState.start s - CutState.start s) *
        f (x - (y + CutState.start s - step κ))) =
      ENNReal.ofReal (f (x - CutState.start s + step κ - y) * tau p y)
    rw [add_sub_cancel_right, mul_comm]
    congr 2
    abel_nf

/-- [PROVED] At a single subcritical parameter, the mass and both choices of
second moment are finite at each order. The upper bound iterates an unrestricted
two-point line and a single bond at each cut. -/
theorem percolationCoefficients_order_moments {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (n : ℕ) (z : Sites) :
    let c := percolationCoefficients p
    Summable (fun x => normsq (x - z) * c.xi n x) ∧
      ∀ ι, Summable (fun x => normsq (x - z) * c.directedXi n ι x) := by
  let r : unitInterval := ⟨p, subcritical_parameter hp⟩
  have hnonneg := percolationCoefficients_pointwise r (subcritical_tau_summable hp)
    (mu_bounds_subcritical hp).1 n
  obtain ⟨hm, hm₀⟩ := xiRowBound_moment hp n
  have hbound := moment_about hm z
  simp only [abs_of_nonneg (hm₀ _)] at hbound
  refine ⟨hbound.of_nonneg_of_le (fun x => mul_nonneg (normsq_nonneg _) (hnonneg x).1) ?_,
    fun ι => (hbound.mul_right 2).of_nonneg_of_le
      (fun x => mul_nonneg (normsq_nonneg _) ((hnonneg x).2 ι).1) ?_⟩
  · intro x
    refine mul_le_mul_of_nonneg_left ?_ (normsq_nonneg _)
    change (if n = 0 ∧ x = 0 then 0 else (xiKernel p n initialState x).toReal) ≤ _
    split
    · exact hm₀ x
    · simpa only [ENNReal.toReal_ofReal (hm₀ x)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (show xiKernel p n initialState x ≤ ENNReal.ofReal (xiRowBound p n x) by
            simpa only [show CutState.start initialState = 0 from rfl, sub_zero] using
              xiKernel_le_rowBound hp n initialState x)
  · intro x
    have hd : directedKernel p (xiKernel p) n ι x ≤ ENNReal.ofReal (xiRowBound p n x * 2) := by
      have hfirst : xiKernel p n (directedState ι) x ≤ ENNReal.ofReal (xiRowBound p n x) := by
        simpa only [show CutState.start (directedState ι) = 0 from rfl, sub_zero] using
          xiKernel_le_rowBound hp n (directedState ι) x
      rw [mul_two, ENNReal.ofReal_add (hm₀ x) (hm₀ x)]
      refine add_le_add hfirst ?_
      cases n with
      | zero => exact bot_le
      | succ n =>
        refine (ENNReal.le_tsum (f := fun e => cutAlong p (xiKernel p n) initialState e x)
          (outgoing 0 ι)).trans ?_
        change cutStep p (xiKernel p n) initialState x ≤ _
        simpa only [xiKernel_succ, show CutState.start initialState = 0 from rfl, sub_zero] using
          xiKernel_le_rowBound hp (n + 1) initialState x
    change normsq (x - z) * (directedKernel p (xiKernel p) n ι x).toReal ≤ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (normsq_nonneg _)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (hm₀ x) (by norm_num : (0 : ℝ) ≤ 2))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hd

private theorem hasSummableMajorant_iff {f : ℕ → Sites → ℝ} {w : Sites → ℝ}
    (h₀ : ∀ n x, 0 ≤ w x * f n x) (hrows : ∀ n, Summable (fun x => w x * f n x)) :
    hasSummableMajorant f w ↔ Summable (fun n => ∑' x, w x * f n x) := by
  constructor
  · rintro ⟨β, hβ, hb⟩
    exact hβ.of_nonneg_of_le (fun n => tsum_nonneg (h₀ n)) fun n => (hb n).2.2
  · intro h
    exact ⟨_, h, fun n => ⟨tsum_nonneg (h₀ n), hrows n, le_rfl⟩⟩

/-- [PROVED] For the event-defined coefficients, the remaining positive estimates are
the five mass and moment series over order and the smallness bound on the total
directed mass. -/
theorem percolationCoefficients_positiveBounds_iff {p I : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) :
    let c := percolationCoefficients p
    c.PositiveBounds p I ↔
      0 ≤ I ∧ 20 * p * I / (1 - mu p) < 1 ∧
      Summable (fun n => ∑' x, c.xi n x) ∧
      Summable (fun n => ∑' x, normsq x * c.xi n x) ∧
      ∀ ι, Summable (fun n => ∑' x, c.directedXi n ι x) ∧
        Summable (fun n => ∑' x, normsq x * c.directedXi n ι x) ∧
        Summable (fun n => ∑' x, normsq (x - step ι) * c.directedXi n ι x) ∧
        (∑' n, ∑' x, c.directedXi n ι x) ≤ I := by
  let r : unitInterval := ⟨p, subcritical_parameter hp⟩
  let c := percolationCoefficients p
  obtain ⟨hμ, hμ₁⟩ := mu_bounds_subcritical hp
  have hnonneg := percolationCoefficients_pointwise r (subcritical_tau_summable hp) hμ
  have hXi (n x) : 0 ≤ c.xi n x := (hnonneg n x).1
  have hDir (ι n x) : 0 ≤ c.directedXi n ι x := ((hnonneg n x).2 ι).1
  have hmass n := percolationCoefficients_order_summable hp n
  have hmom n z := percolationCoefficients_order_moments hp n z
  have hXiMass := hasSummableMajorant_iff
    (f := c.xi) (w := fun _ => 1) (fun n x => by simpa only [one_mul] using hXi n x)
    (fun n => by
      have h : Summable (fun x => |c.xi n x|) := (hmass n).1
      simpa only [one_mul, abs_of_nonneg (hXi n _)] using h)
  have hDirMass (ι) := hasSummableMajorant_iff
    (f := fun n => c.directedXi n ι) (w := fun _ => 1) (fun n x => by simpa only [one_mul] using hDir ι n x)
    (fun n => by
      have h : Summable (fun x => |c.directedXi n ι x|) := ((hmass n).2.2 ι).1
      simpa only [one_mul, abs_of_nonneg (hDir ι n _)] using h)
  have hXiMoment := hasSummableMajorant_iff (f := c.xi) (w := normsq)
    (fun n x => mul_nonneg (normsq_nonneg x) (hXi n x))
    (fun n => by simpa only [sub_zero] using (hmom n 0).1)
  have hDirMoment (ι) := hasSummableMajorant_iff (f := fun n => c.directedXi n ι) (w := normsq)
    (fun n x => mul_nonneg (normsq_nonneg x) (hDir ι n x))
    (fun n => by simpa only [sub_zero] using (hmom n 0).2 ι)
  have hDirShifted (ι) := hasSummableMajorant_iff
    (f := fun n => c.directedXi n ι) (w := fun x => normsq (x - step ι))
    (fun n x => mul_nonneg (normsq_nonneg _) (hDir ι n x)) (fun n => (hmom n (step ι)).2 ι)
  constructor
  · rintro ⟨_, _, hI, hsmall, _, _, hxi, hxi₂, hdir⟩
    refine ⟨hI, hsmall, ?_, hXiMoment.mp hxi₂, fun ι => ?_⟩
    · simpa only [one_mul] using hXiMass.mp hxi
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hdir ι
      exact ⟨by simpa only [one_mul] using (hDirMass ι).mp h₁,
        (hDirMoment ι).mp h₂, (hDirShifted ι).mp h₃, h₄⟩
  · rintro ⟨hI, hsmall, hxi, hxi₂, hdir⟩
    refine ⟨hμ, hμ₁, hI, hsmall, percolationCoefficients_reflection hp, hnonneg,
      hXiMass.mpr ?_, hXiMoment.mpr hxi₂, fun ι => ?_⟩
    · simpa only [one_mul] using hxi
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hdir ι
      exact ⟨(hDirMass ι).mpr (by simpa only [one_mul] using h₁),
        (hDirMoment ι).mpr h₂, (hDirShifted ι).mpr h₃, h₄⟩

/-- [PROVED] The factor in the unrestricted cut mass bound exceeds one throughout
the continuation range. -/
theorem cutMassFactor_gt_one {p : ℝ} (hp : p ∈ Ico pTwo pc) : 1 < 20 * p * chi p := by
  have hτ := subcritical_tau_summable ⟨pTwo_pos.trans_le hp.1, hp.2⟩
  have hχ : (15359 : ℝ) / 100 < chi p :=
    chi_start.trans_le (pTwo_subcritical_proved.1.tsum_le_tsum (tau_param_mono hp.1) hτ)
  calc
    _ < 20 * pTwo * ((15359 : ℝ) / 100) := by norm_num [pTwo]
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left hp.1 (by norm_num)) hχ.le (by norm_num) (by linarith [hp.1, pTwo_pos])

/-- [PROVED] Claim 16 covers the subcritical continuation interval by the five
rational bins intersected with that interval. -/
theorem subcriticalBins_cover (h : claim16) :
    (⋃ row : Fin 5, Icc (binEndpoint row.val) (binEndpoint (row.val + 1)) ∩ Ico pTwo pc) =
      Ico pTwo pc := by
  have hpc : pc < binEndpoint 5 := by
    rw [binEndpoint_five]
    exact (critical_window_of_claim16 h).2
  ext p
  rw [mem_iUnion]
  refine ⟨fun ⟨_, hp⟩ => hp.2, fun hp => ?_⟩
  obtain ⟨row, _, hrow⟩ := mem_some_bin (n := 5) (by decide) (by decide)
    ⟨hp.1, (hp.2.trans hpc).le⟩
  exact ⟨row, hrow, hp⟩

/-! ## Passage to the Fourier equation -/

private abbrev fourierOfReal (f : Sites → ℝ) (k : Frequency) : ℂ :=
  fourier (fun x => (f x : ℂ)) k

private theorem summable_fourier_terms {f : Sites → ℝ} (hf : Summable (fun x => |f x|))
    (k : Frequency) : Summable (fun x => (f x : ℂ) * character k x) :=
  (fourier_summable (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hf) k).of_norm

private theorem fourierOfReal_norm_le {f : Sites → ℝ} (hf : Summable (fun x => |f x|))
    (k : Frequency) : ‖fourierOfReal f k‖ ≤ ∑' x, |f x| := by
  apply (norm_tsum_le_tsum_norm (summable_fourier_terms hf k).norm).trans_eq
  exact tsum_congr fun x => by
    rw [norm_mul, character_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem fourierOfReal_add {f g : Sites → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) (k : Frequency) :
    fourierOfReal (fun x => f x + g x) k = fourierOfReal f k + fourierOfReal g k := by
  simp only [fourierOfReal, fourier, Complex.ofReal_add, add_mul,
    (summable_fourier_terms hf k).tsum_add (summable_fourier_terms hg k)]

private theorem fourierOfReal_mul (a : ℝ) (f : Sites → ℝ) (k : Frequency) :
    fourierOfReal (fun x => a * f x) k = (a : ℂ) * fourierOfReal f k := by
  simp only [fourierOfReal, fourier, Complex.ofReal_mul, mul_assoc, tsum_mul_left]

private theorem abs_summable_finset_sum {α : Type*} (s : Finset α) {f : α → Sites → ℝ}
    (hf : ∀ i ∈ s, Summable (fun x => |f i x|)) :
    Summable (fun x => |∑ i ∈ s, f i x|) := by
  refine (summable_sum hf).of_nonneg_of_le (fun _ => abs_nonneg _) fun x => ?_
  simpa only [Real.norm_eq_abs] using norm_sum_le s (fun i => f i x)

private theorem fourierOfReal_finset_sum {α : Type*} (s : Finset α) {f : α → Sites → ℝ}
    (hf : ∀ i ∈ s, Summable (fun x => |f i x|)) (k : Frequency) :
    fourierOfReal (fun x => ∑ i ∈ s, f i x) k = ∑ i ∈ s, fourierOfReal (f i) k := by
  simp only [fourierOfReal, fourier, Complex.ofReal_sum, Finset.sum_mul]
  exact Summable.tsum_finsetSum fun i hi => summable_fourier_terms (hf i hi) k

private theorem fourierOfReal_translate (f : Sites → ℝ) (z : Sites) (k : Frequency) :
    fourierOfReal (fun x => f (x + z)) k = character k (-z) * fourierOfReal f k := by
  change (∑' x, (f (x + z) : ℂ) * character k x) = _
  rw [← (Equiv.addRight (-z)).tsum_eq]
  change (∑' x, (f (x + -z + z) : ℂ) * character k (x + -z)) =
    character k (-z) * ∑' x, (f x : ℂ) * character k x
  simp only [neg_add_cancel_right, character_add, ← mul_assoc, tsum_mul_right, mul_comm]

private theorem abs_summable_conv {f g : Sites → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) :
    Summable (fun x => |conv f g x|) := by
  refine (summable_conv hf hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).of_nonneg_of_le
    (fun _ => abs_nonneg _) fun x => ?_
  have hs : Summable (fun y => ‖f (x - y) * g y‖) := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      summable_conv_term hf hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) x
  simpa only [conv, Real.norm_eq_abs, abs_mul] using norm_tsum_le_tsum_norm hs

private theorem fourierOfReal_directedConvolution {p : ℝ} (hτ : Summable (tau p))
    {f : Direction → Sites → ℝ} (hf : ∀ κ, Summable (fun x => |f κ x|)) (k : Frequency) :
    Summable (fun x => |directedConvolution p f x|) ∧
      fourierOfReal (directedConvolution p f) k =
        ∑ κ, (character k (-step κ) * fourierOfReal (restrictedTau p κ) k) * fourierOfReal (f κ) k := by
  have hres (κ) : Summable (fun x => |restrictedTau p κ x|) := by
    simpa only [abs_of_nonneg (restrictedTau_nonneg p κ _)] using restrictedTau_summable hτ κ
  have hconv (κ : Direction) : Summable (fun x => |conv (restrictedTau p κ) (f κ) (x + step κ)|) :=
    (Equiv.addRight (step κ)).summable_iff.mpr (abs_summable_conv (hres κ) (hf κ))
  refine ⟨abs_summable_finset_sum Finset.univ (fun κ _ => hconv κ), ?_⟩
  change fourierOfReal (fun x => ∑ κ, conv (restrictedTau p κ) (f κ) (x + step κ)) k = _
  rw [fourierOfReal_finset_sum Finset.univ (fun κ _ => hconv κ)]
  exact Finset.sum_congr rfl fun κ _ => by
    have hc : fourierOfReal (conv (restrictedTau p κ) (f κ)) k =
        fourierOfReal (restrictedTau p κ) k * fourierOfReal (f κ) k :=
      fourierConvolution_proved _ _ (hres κ) (hf κ) k
    rw [fourierOfReal_translate, hc, mul_assoc]

private theorem partialSum_fourier {f : ℕ → Sites → ℝ} (hf : ∀ n, Summable (fun x => |f n x|))
    (k : Frequency) (M : ℕ) :
    Summable (fun x => |partialSum M f x|) ∧
      fourierOfReal (partialSum M f) k = ∑ n ∈ Finset.range (M + 1), (-1 : ℂ) ^ n * fourierOfReal (f n) k := by
  have hs (n : ℕ) : Summable (fun x => |(-1 : ℝ) ^ n * f n x|) := by
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hf n
  refine ⟨abs_summable_finset_sum _ (fun n _ => hs n), ?_⟩
  change fourierOfReal (fun x => ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * f n x) k = _
  rw [fourierOfReal_finset_sum _ (fun n _ => hs n)]
  simp only [fourierOfReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

private theorem norm_signedFourier_terms (f : ℕ → Sites → ℝ) (n : ℕ) (k : Frequency) :
    ‖(-1 : ℂ) ^ n * fourierOfReal (f n) k‖ = ‖fourierOfReal (f n) k‖ := by
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

private theorem signedFourier_abs_summable {f : ℕ → Sites → ℝ}
    (hf : Summable (fun nx : ℕ × Sites => |f nx.1 nx.2|)) (k : Frequency) :
    Summable (fun n => ‖(-1 : ℂ) ^ n * fourierOfReal (f n) k‖) := by
  obtain ⟨hrow, hsum⟩ := (summable_prod_of_nonneg (fun nx : ℕ × Sites => abs_nonneg (f nx.1 nx.2))).mp hf
  refine hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_signedFourier_terms]
  exact fourierOfReal_norm_le (hrow n) k

private theorem signedFourier_norm_le {f : ℕ → Sites → ℝ}
    (hf : Summable (fun nx : ℕ × Sites => |f nx.1 nx.2|)) (k : Frequency) :
    ‖signedFourier f k‖ ≤ ∑' n, ∑' x, |f n x| := by
  obtain ⟨hrow, hsum⟩ := (summable_prod_of_nonneg (fun nx : ℕ × Sites => abs_nonneg (f nx.1 nx.2))).mp hf
  have hs := signedFourier_abs_summable (f := f) hf k
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => ?_) hsum)
  rw [norm_signedFourier_terms f n k]
  exact fourierOfReal_norm_le (hrow n) k

private theorem partialSum_fourier_tendsto {f : ℕ → Sites → ℝ}
    (hf : Summable (fun nx : ℕ × Sites => |f nx.1 nx.2|)) (k : Frequency) :
    Tendsto (fun M => fourierOfReal (partialSum M f) k) atTop (𝓝 (signedFourier f k)) := by
  have hrow := ((summable_prod_of_nonneg (fun nx : ℕ × Sites => abs_nonneg (f nx.1 nx.2))).mp hf).1
  refine (((signedFourier_abs_summable hf k).of_norm.hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)).congr fun M => ?_
  exact (partialSum_fourier hrow k M).2.symm

private theorem partialSum_fourier_sum_tendsto (f : Direction → ℕ → Sites → ℝ)
    (hf : ∀ κ, Summable (fun nx : ℕ × Sites => |f κ nx.1 nx.2|)) (k : Frequency) (v : Direction → ℂ) :
    Tendsto (fun M => ∑ κ, v κ * fourierOfReal (partialSum M (f κ)) k) atTop
      (𝓝 (∑ κ, v κ * signedFourier (f κ) k)) :=
  tendsto_finsetSum Finset.univ fun κ _ => (partialSum_fourier_tendsto (hf κ) k).const_mul (v κ)

private theorem remainder_fourier_tendsto {f : ℕ → Sites → ℝ}
    (hf : ∀ M ≥ 1, Summable (fun x => |f M x|)) (k : Frequency)
    (h : Tendsto (fun M => ∑' x, |f M x|) atTop (𝓝 0)) :
    Tendsto (fun M => fourierOfReal (f M) k) atTop (𝓝 0) :=
  squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun M hM => fourierOfReal_norm_le (hf M hM) k⟩) h

private theorem abs_summable_add {f g : Sites → ℝ}
    (hf : Summable (fun x => |f x|)) (hg : Summable (fun x => |g x|)) :
    Summable (fun x => |f x + g x|) :=
  (hf.add hg).of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_add_le _ _)

private theorem abs_summable_mul (a : ℝ) {f : Sites → ℝ} (hf : Summable (fun x => |f x|)) :
    Summable (fun x => |a * f x|) := by simpa only [abs_mul] using hf.mul_left |a|

private def originDelta (x : Sites) : ℝ := if x = 0 then 1 else 0

private theorem originDelta_abs_summable : Summable (fun x => |originDelta x|) :=
  summable_of_ne_finset_zero (s := {0}) (by simp +contextual [originDelta])

private theorem fourierOfReal_originDelta (k : Frequency) :
    fourierOfReal originDelta k = 1 := by
  have hterm (x : Sites) : (originDelta x : ℂ) * character k x = if x = 0 then 1 else 0 := by
    by_cases h : x = 0 <;> simp [h, originDelta, character, phase]
  simp only [fourierOfReal, fourier, hterm, tsum_ite_eq]

private def directionMatrix (k : Frequency) (a : ℝ) (P : Matrix Direction Direction ℂ) :
    Matrix Direction Direction ℂ :=
  fun ι κ => (if ι = κ then character k (step ι) else 0) + (if κ = opposite ι then (a : ℂ) else 0) +
    P ι κ

private theorem directionMatrix_mulVec (k : Frequency) (a : ℝ) (P : Matrix Direction Direction ℂ)
    (v : Direction → ℂ) (ι : Direction) :
    (directionMatrix k a P).mulVec v ι =
      character k (step ι) * v ι + (a : ℂ) * v (opposite ι) + ∑ κ, P ι κ * v κ := by
  simp [directionMatrix, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem directionMatrix_isUnit (k : Frequency) {a b : ℝ} (ha : 0 ≤ a) (hsmall : a + 20 * b < 1)
    {P : Matrix Direction Direction ℂ} (hP : ∀ ι κ, ‖P ι κ‖ ≤ b) :
    IsUnit (directionMatrix k a P) := by
  let A := directionMatrix k a P
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw => sub_eq_zero.mp ?_
  let u := v - w
  have hz : A.mulVec u = 0 := by
    change A.mulVec (v - w) = _
    rw [Matrix.mulVec_sub, hvw, sub_self]
  obtain ⟨ι, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖u j‖) Finset.univ_nonempty
  have hnorm (κ : Direction) := hmax κ (Finset.mem_univ _)
  have he : character k (step ι) * u ι + (a : ℂ) * u (opposite ι) + ∑ κ, P ι κ * u κ = 0 := by
    simpa only [A, directionMatrix_mulVec, Pi.zero_apply] using congrFun hz ι
  have he' : character k (step ι) * u ι = -((a : ℂ) * u (opposite ι) + ∑ κ, P ι κ * u κ) :=
    by linear_combination he
  have hcard : Fintype.card Direction = 20 := by decide
  have hle : ‖u ι‖ ≤ (a + 20 * b) * ‖u ι‖ := calc
    _ = ‖(a : ℂ) * u (opposite ι) + ∑ κ, P ι κ * u κ‖ := by
      simpa only [norm_neg, norm_mul, character_norm, one_mul] using congrArg (fun z : ℂ => ‖z‖) he'
    _ ≤ ‖(a : ℂ) * u (opposite ι)‖ + ‖∑ κ, P ι κ * u κ‖ := norm_add_le _ _
    _ ≤ a * ‖u ι‖ + ∑ κ : Direction, b * ‖u ι‖ := by
      refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ => ?_))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hnorm _) ha
      · rw [norm_mul]
        exact mul_le_mul (hP ι κ) (hnorm κ) (norm_nonneg _) ((norm_nonneg _).trans (hP ι κ))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; push_cast; ring
  have hzmax : ‖u ι‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hpos
    exact (not_lt_of_ge hle) (by nlinarith only [mul_pos (sub_pos.mpr hsmall) hpos])
  funext κ
  exact norm_eq_zero.mp (le_antisymm ((hnorm κ).trans_eq hzmax) (norm_nonneg _))

private theorem signedFourier_pi_bound {p I : ℝ} (hp : 0 ≤ p) {c : Coefficients}
    (h : c.PositiveBounds p I) (k : Frequency) (ι κ : Direction) :
    ‖signedFourier (fun n => c.pi n ι κ) k‖ ≤ p * I := by
  let f (n : ℕ) (x : Sites) := c.pi n ι κ x
  let g (n : ℕ) (x : Sites) := c.directedXi n ι x
  have hmass := h.summable_mass
  have hf : Summable (fun nx : ℕ × Sites => |f nx.1 nx.2|) := (hmass.2 ι).2.2 κ
  obtain ⟨_, _, _, _, _, hpoint, _, _, hdir⟩ := h
  have hπ n x : 0 ≤ f n x ∧ f n x ≤ p * g n x := ((hpoint n x).2 ι).2.2.2 κ
  have hg₀ n x : 0 ≤ g n x := ((hpoint n x).2 ι).1
  have hg : Summable (fun nx : ℕ × Sites => g nx.1 nx.2) :=
    (hmass.2 ι).1.congr fun nx => abs_of_nonneg (hg₀ nx.1 nx.2)
  obtain ⟨hfRows, hfSum⟩ := (summable_prod_of_nonneg (fun nx : ℕ × Sites => abs_nonneg (f nx.1 nx.2))).mp hf
  obtain ⟨hrows, hsum⟩ := (summable_prod_of_nonneg (fun nx : ℕ × Sites => hg₀ nx.1 nx.2)).mp hg
  have hle (n : ℕ) : (∑' x, |f n x|) ≤ p * ∑' x, g n x := calc
    _ ≤ ∑' x, p * g n x := (hfRows n).tsum_le_tsum
      (fun x => (abs_of_nonneg (hπ n x).1).trans_le (hπ n x).2) ((hrows n).mul_left p)
    _ = _ := tsum_mul_left
  calc
    ‖signedFourier f k‖ ≤ ∑' n, ∑' x, |f n x| := signedFourier_norm_le (f := f) hf k
    _ ≤ ∑' n, p * ∑' x, g n x := hfSum.tsum_le_tsum hle (hsum.mul_left p)
    _ = p * ∑' n, ∑' x, g n x := tsum_mul_left
    _ ≤ p * I := mul_le_mul_of_nonneg_left (hdir ι).2.2.2 hp

set_option maxHeartbeats 400000 in
private theorem limit_fourier_equations {p I : ℝ} {c : Coefficients} (hτ : Summable (tau p))
    (hfin : c.FiniteExpansion p) (hpos : c.PositiveBounds p I) (k : Frequency) :
    let t := fourierOfReal (tau p) k
    let v := fun κ => character k (-step κ) * fourierOfReal (restrictedTau p κ) k
    (t = 1 + signedFourier c.xi k + (mu p : ℂ) * ((∑ κ, v κ) +
      ∑ κ, v κ * signedFourier (fun n => c.psi n κ) k)) ∧
      ∀ ι, t = fourierOfReal (restrictedTau p ι) k + (mu p : ℂ) * v (opposite ι) +
        (∑ κ, v κ * signedFourier (fun n => c.pi n ι κ) k) + signedFourier (fun n => c.directedXi n ι) k := by
  let t := fourierOfReal (tau p) k
  let v := fun κ => character k (-step κ) * fourierOfReal (restrictedTau p κ) k
  have hmass := hpos.summable_mass
  obtain ⟨hRsum, hR, hDirR⟩ := hfin.remainders_vanish hpos hτ
  have hrow {f : ℕ → Sites → ℝ} (hf : Summable (fun nx : ℕ × Sites => |f nx.1 nx.2|)) :
      ∀ n : ℕ, Summable (fun x => |f n x|) :=
    ((summable_prod_of_nonneg (fun nx : ℕ × Sites => abs_nonneg (f nx.1 nx.2))).mp hf).1
  have hre (κ : Direction) : Summable (fun x => |restrictedTau p κ x|) := by
    simpa only [abs_of_nonneg (restrictedTau_nonneg p κ _)] using restrictedTau_summable hτ κ
  have hreShift (κ : Direction) :
      Summable (fun x => |restrictedTau p κ (x + step κ)|) :=
    (Equiv.addRight (step κ)).summable_iff.mpr (hre κ)
  let leading (x : Sites) := ∑ κ, restrictedTau p κ (x + step κ)
  have hlSum : Summable (fun x => |leading x|) :=
    abs_summable_finset_sum Finset.univ (fun κ _ => hreShift κ)
  have hl : fourierOfReal leading k = ∑ κ, v κ := by
    change fourierOfReal (fun x => ∑ κ, restrictedTau p κ (x + step κ)) k = _
    rw [fourierOfReal_finset_sum Finset.univ (fun κ _ => hreShift κ)]
    exact Finset.sum_congr rfl fun κ _ => fourierOfReal_translate _ _ _
  constructor
  · have hψ := partialSum_fourier_sum_tendsto (fun κ n => c.psi n κ) (fun κ => (hmass.2 κ).2.1) k v
    have hlim := ((partialSum_fourier_tendsto (f := c.xi) hmass.1 k).const_add 1).add
      ((hψ.const_add (∑ κ, v κ)).const_mul (mu p : ℂ))
    have hlim' := hlim.add (remainder_fourier_tendsto (fun M hM => (hRsum M hM).1) k hR)
    simp only [add_zero] at hlim'
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hξ := (partialSum_fourier (hrow (f := c.xi) hmass.1) k M).1
    have hrem := (hRsum M hM).1
    let ψ (κ : Direction) := partialSum M (fun n => c.psi n κ)
    let dc := directedConvolution p ψ
    have hψSum (κ : Direction) : Summable (fun x => |ψ κ x|) :=
      (partialSum_fourier (hrow (f := fun n => c.psi n κ) (hmass.2 κ).2.1) k M).1
    obtain ⟨hdcSum, hdc⟩ := fourierOfReal_directedConvolution (f := ψ) hτ hψSum k
    change Summable (fun x => |dc x|) at hdcSum
    change fourierOfReal dc k = ∑ κ, v κ * fourierOfReal (ψ κ) k at hdc
    have he := congrArg (fun f => fourierOfReal f k) (funext (hfin M hM).1)
    change t = fourierOfReal (fun x =>
      originDelta x + partialSum M c.xi x + c.remainder M x + mu p * (leading x + dc x)) k at he
    rw [fourierOfReal_add (abs_summable_add (abs_summable_add originDelta_abs_summable hξ) hrem)
      (abs_summable_mul (mu p) (abs_summable_add hlSum hdcSum)),
      fourierOfReal_add (abs_summable_add originDelta_abs_summable hξ) hrem,
      fourierOfReal_add originDelta_abs_summable hξ, fourierOfReal_originDelta,
      fourierOfReal_mul, fourierOfReal_add hlSum hdcSum, hl, hdc] at he
    exact he.trans (add_right_comm _ _ _)
  · intro ι
    let shifted (x : Sites) := restrictedTau p (opposite ι) (x - step ι)
    have hsSum : Summable (fun x => |shifted x|) :=
      (Equiv.addRight (-step ι)).summable_iff.mpr (hre (opposite ι))
    have hs : fourierOfReal shifted k = v (opposite ι) := by
      simp only [shifted, sub_eq_add_neg, fourierOfReal_translate, v, step_opposite, neg_neg]
    have hπ := partialSum_fourier_sum_tendsto (fun κ n => c.pi n ι κ) (hmass.2 ι).2.2 k v
    have hlim := (hπ.const_add
        (fourierOfReal (restrictedTau p ι) k + (mu p : ℂ) * v (opposite ι))).add
        (partialSum_fourier_tendsto (f := fun n => c.directedXi n ι) (hmass.2 ι).1 k)
    have hlim' := hlim.add (remainder_fourier_tendsto (fun M hM => (hRsum M hM).2 ι) k (hDirR ι))
    simp only [add_zero] at hlim'
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    have hξ := (partialSum_fourier (hrow (f := fun n => c.directedXi n ι) (hmass.2 ι).1) k M).1
    have hrem := (hRsum M hM).2 ι
    let π (κ : Direction) := partialSum M (fun n => c.pi n ι κ)
    let dc := directedConvolution p π
    have hπSum (κ : Direction) : Summable (fun x => |π κ x|) :=
      (partialSum_fourier (hrow (f := fun n => c.pi n ι κ) ((hmass.2 ι).2.2 κ)) k M).1
    obtain ⟨hdcSum, hdc⟩ := fourierOfReal_directedConvolution (f := π) hτ hπSum k
    change Summable (fun x => |dc x|) at hdcSum
    change fourierOfReal dc k = ∑ κ, v κ * fourierOfReal (π κ) k at hdc
    have hres := abs_summable_mul (mu p) hsSum
    have he := congrArg (fun f => fourierOfReal f k) (funext ((hfin M hM).2.1 ι))
    change t = fourierOfReal (fun x => restrictedTau p ι x + mu p * shifted x + dc x +
      partialSum M (fun n => c.directedXi n ι) x + c.directedRemainder M ι x) k at he
    rw [fourierOfReal_add (abs_summable_add (abs_summable_add (abs_summable_add (hre ι) hres) hdcSum) hξ) hrem,
      fourierOfReal_add (abs_summable_add (abs_summable_add (hre ι) hres) hdcSum) hξ,
      fourierOfReal_add (abs_summable_add (hre ι) hres) hdcSum,
      fourierOfReal_add (hre ι) hres, fourierOfReal_mul, hs, hdc] at he
    exact he

/-- [PROVED] The positive mass bound permits inversion of the direction matrix.
The normalized finite identities, absolute coefficient summability and remainder
decay then give the limiting Fourier equation of Fitzner–van der Hofstad v2,
Proposition 2.1 and (2.26)–(2.29). -/
theorem percolationCoefficients_symbols_equation {p I : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (hpos : (percolationCoefficients p).PositiveBounds p I) (k : Frequency) :
    let s := (percolationCoefficients p).symbols p k
    (1 - s.1) * fourier (fun x => (tau p x : ℂ)) k = s.2 := by
  let c := percolationCoefficients p
  let t := fourierOfReal (tau p) k
  let v := fun κ => character k (-step κ) * fourierOfReal (restrictedTau p κ) k
  let P : Matrix Direction Direction ℂ := fun ι κ => signedFourier (fun n => c.pi n ι κ) k
  let A := directionMatrix k (mu p) P
  let Ψ := fun κ => 1 + signedFourier (fun n => c.psi n κ) k
  let Ξ := fun ι => signedFourier (fun n => c.directedXi n ι) k
  let w := Ψ ᵥ* A⁻¹
  obtain ⟨hμ, hμ₁⟩ := mu_bounds_subcritical hp
  have hq : mu p + 20 * (p * I) < 1 := by
    have h := (div_lt_iff₀ (sub_pos.mpr hμ₁)).mp hpos.2.2.2.1
    linarith only [h, show 20 * (p * I) = 20 * p * I by ring]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (directionMatrix_isUnit k hμ.le hq (signedFourier_pi_bound hp.1.le hpos k))
  obtain ⟨hτEq, hDirEq⟩ := limit_fourier_equations (subcritical_tau_summable hp)
    (percolationCoefficients_finiteExpansion hp) hpos k
  have hAv : A *ᵥ v = fun ι => t - Ξ ι := by
    funext ι
    have hχ : character k (step ι) * character k (-step ι) = 1 := by
      rw [← character_add, add_neg_cancel]
      simp [character, phase]
    rw [directionMatrix_mulVec, show character k (step ι) * v ι =
      fourierOfReal (restrictedTau p ι) k by rw [show v ι = _ from rfl, ← mul_assoc, hχ, one_mul]]
    have he := hDirEq ι
    change t = fourierOfReal (restrictedTau p ι) k + (mu p : ℂ) * v (opposite ι) +
      (∑ κ, v κ * P ι κ) + Ξ ι at he
    simp only [mul_comm (v _) (P _ _)] at he
    linear_combination -he
  have hw : w ᵥ* A = Ψ := by
    rw [show w = Ψ ᵥ* A⁻¹ from rfl, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hdet, Matrix.vecMul_one]
  have hsum : Ψ ⬝ᵥ v = t * (∑ ι, w ι) - ∑ ι, w ι * Ξ ι := by
    rw [← hw, ← Matrix.dotProduct_mulVec, hAv, dotProduct]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_comm _ t, ← Finset.mul_sum]
  have hτ' : t = 1 + signedFourier c.xi k + (mu p : ℂ) * (Ψ ⬝ᵥ v) := by
    rw [dotProduct]
    simp only [Ψ, add_mul, one_mul, Finset.sum_add_distrib, mul_comm (signedFourier _ _) (v _)]
    exact hτEq
  change (1 - (mu p : ℂ) * ∑ ι, w ι) * t =
    1 + signedFourier c.xi k - (mu p : ℂ) * ∑ ι, w ι * Ξ ι
  rw [hsum] at hτ'
  linear_combination hτ'

/-- [PROVED] Data with the event-defined NoBLE symbols satisfy the subcritical
Fourier equation under the positive bounds. -/
theorem percolationCoefficients_fourierEquationAt {p I : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (hpos : (percolationCoefficients p).PositiveBounds p I) {data : QuotientData}
    (hsymbols : ∀ k ∈ torusBox, (data.F k : ℂ) = ((percolationCoefficients p).symbols p k).1 ∧
      (data.Φ k : ℂ) = ((percolationCoefficients p).symbols p k).2) :
    data.FourierEquationAt p := by
  intro k hk
  have h := percolationCoefficients_symbols_equation hp hpos k
  dsimp only at h
  obtain ⟨hF, hΦ⟩ := hsymbols k hk
  rw [← hF, ← hΦ, fourier_of_even (tau_even p)] at h
  have he : (1 - data.F k) * fourierReal (tau p) k = data.Φ k := by exact_mod_cast h
  refine ⟨he, fun hne => ?_⟩
  have hd : 1 - data.F k ≠ 0 := fun hz => hne (by simpa only [hz, zero_mul] using he.symm)
  exact (eq_div_iff hd).mpr (by rw [mul_comm]; exact he)

end MSF10.NoBLE
