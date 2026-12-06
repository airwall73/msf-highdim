import MSF.Highdim.ProofForestLower

/-! Boundary labels at completion, Lemma 27 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site)
open scoped BigOperators Classical ENNReal

open private completionRecord completionRecordInfo completionStep completionThreshold ordinaryPrimNext
  ordinaryPrimSites ordinaryWinner prefixFrontier from MSF.Highdim.StatementsB
open private completionCandidate completionStep_eq_some_iff completionThreshold_le_iff
  measurable_affine_label measurable_completionRecord measurable_countable_branch
  measurable_recordedThreshold ordinaryEligible ordinaryPrimNext_exists ordinaryPrimNext_minimizes
  ordinaryPrimSites_mono recordedComparison recordedSites recordedSites_eq recordedThreshold
  recordedThreshold_eq spreadLaw_ae_injective spreadLaw_coordinate_ae spreadLaw_probability
  spreadWeight_eq_label from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

variable {d R : ℕ} {o : Site d} {ℓ : ℝ} {m lambdaP n : ℕ}

private def eligibleBond {P : Finset (Site d)} {f : Site d × Site d}
    (hf : ordinaryEligible R P f) : SpreadBond d R :=
  ⟨s(f.1, f.2), hf.2.2⟩

private theorem eligibleBond_weight {P : Finset (Site d)} {f : Site d × Site d}
    (ω : SpreadWgt d R) (hf : ordinaryEligible R P f) :
    spreadWeight ω f.1 f.2 = (ω (eligibleBond hf) : ℝ) := spreadWeight_eq_label ω hf.2.2

private theorem eligibleBond_eq {P : Finset (Site d)} {f g : Site d × Site d}
    (hf : ordinaryEligible R P f) (hg : ordinaryEligible R P g)
    (h : eligibleBond hf = eligibleBond hg) : f = g := by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h | h
  · exact Prod.ext h.1 h.2
  · exact (hg.2.1 (h.1 ▸ hf.1)).elim

private theorem eligibleBond_frontier {P : Finset (Site d)} {f : Site d × Site d}
    (hf : ordinaryEligible R P f) : prefixFrontier (eligibleBond hf) P :=
  ⟨⟨f.1, Sym2.mem_mk_left _ _, hf.1⟩, ⟨f.2, Sym2.mem_mk_right _ _, hf.2.1⟩⟩

private theorem frontier_eligible {P : Finset (Site d)} {e : SpreadBond d R}
    (he : prefixFrontier e P) : ∃ f, ∃ hf : ordinaryEligible R P f, eligibleBond hf = e := by
  obtain ⟨⟨u, hu, huP⟩, v, hv, hvP⟩ := he
  have huv : u ≠ v := fun h => hvP (h ▸ huP)
  have hPair := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
  have ha : spreadAdj R u v := by
    simpa only [hPair, SimpleGraph.mem_edgeSet, spreadGraph] using e.property
  exact ⟨(u, v), ⟨huP, hvP, ha⟩, Subtype.ext hPair.symm⟩

private theorem frontier_of_earlier {P Q : Finset (Site d)} {e : SpreadBond d R}
    (hPQ : P ⊆ Q) (hFront : prefixFrontier e P) (hOut : ∃ x ∈ e.val, x ∉ Q) :
    prefixFrontier e Q :=
  ⟨hFront.1.imp fun _ h => ⟨h.1, hPQ h.2⟩, hOut⟩

private theorem winner_bond_internal {ω : SpreadWgt d R} {j : ℕ} {f : Site d × Site d}
    (hj : j < n) (hf : ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) = some f) :
    ∀ x ∈ (eligibleBond (ordinaryPrimNext_minimizes hf).1).val, x ∈ ordinaryPrimSites ω {o} n := by
  have hSubset := ordinaryPrimSites_mono ω {o} (Nat.succ_le_of_lt hj)
  intro x hx
  apply hSubset
  rw [ordinaryPrimSites, hf]
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact Finset.mem_insert_of_mem (ordinaryPrimNext_minimizes hf).1.1
  · exact Finset.mem_insert_self _ _

private theorem winner_label {ω : SpreadWgt d R} {j : ℕ} {f : Site d × Site d}
    (hf : ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) = some f) :
    (ordinaryWinner ω o j).2 = (ω (eligibleBond (ordinaryPrimNext_minimizes hf).1) : ℝ) := by
  rw [ordinaryWinner, hf]
  exact spreadWeight_eq_label ω (ordinaryPrimNext_minimizes hf).1.2.2

/-- The cutoff of a tested edge lies strictly below its actual label on a successful record. -/
private theorem completionThreshold_lt_label {ω : SpreadWgt d R} {e : SpreadBond d R}
    (hStep : completionStep ω o ℓ m lambdaP = some n) (hDistinct : Function.Injective ω)
    (hPos : 0 < ω e) (hOut : ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n) :
    completionThreshold ω o n e < ω e := by
  have hPosReal : (0 : ℝ) < (ω e : ℝ) := hPos
  by_cases hFront : prefixFrontier e (ordinaryPrimSites ω {o} n)
  · rw [← recordedThreshold_eq hStep, recordedThreshold, recordedSites_eq hStep le_rfl,
      ite_eq_left hFront]
    change max 0 (min 1 _) < (ω e : ℝ)
    refine max_lt hPos (min_lt_of_right_lt ?_)
    rw [Finset.sup'_lt_iff]
    rintro (j | j) hj
    · exact ((completionStep_eq_some_iff ..).mp hStep).1.2.2.2 e hFront
    · have hj' : j < n := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj)
      rw [recordedComparison, recordedSites_eq hStep hj'.le]
      by_cases he : prefixFrontier e (ordinaryPrimSites ω {o} j)
      · obtain ⟨g, hg, rfl⟩ := frontier_eligible he
        obtain ⟨f, hf⟩ := ordinaryPrimNext_exists (ω := ω) ⟨g, hg⟩
        have hNe : eligibleBond (ordinaryPrimNext_minimizes hf).1 ≠ eligibleBond hg := by
          rintro heq
          obtain ⟨x, hx, hxOut⟩ := hOut
          exact hxOut (winner_bond_internal hj' hf x (heq.symm ▸ hx))
        have hMin := (ordinaryPrimNext_minimizes hf).2 g hg
        rw [eligibleBond_weight ω hg, eligibleBond_weight ω (ordinaryPrimNext_minimizes hf).1] at hMin
        have hLt := lt_of_le_of_ne hMin (fun h => hNe (hDistinct (Subtype.ext h)))
        simpa only [ite_eq_left he, completionRecord, hStep, ite_eq_left hj', winner_label hf] using hLt
      · simpa only [ite_eq_right he] using hPosReal
  · simpa only [completionThreshold, ite_eq_right hFront] using hPos

private theorem ordinaryPrimNext_of_strict_minimum {ω : SpreadWgt d R} {P : Finset (Site d)}
    {f : Site d × Site d} (hf : ordinaryEligible R P f)
    (hMin : ∀ g, ordinaryEligible R P g → g ≠ f →
      spreadWeight ω f.1 f.2 < spreadWeight ω g.1 g.2) : ordinaryPrimNext ω P = some f := by
  obtain ⟨g, hg⟩ := ordinaryPrimNext_exists (ω := ω) ⟨f, hf⟩
  have hEq : g = f := by
    by_contra hNe
    exact ((ordinaryPrimNext_minimizes hg).2 f hf).not_gt
      (hMin g (ordinaryPrimNext_minimizes hg).1 hNe)
  exact hEq ▸ hg

/-- Keeping the unused labels above their cutoffs preserves the winners and the stopping time. -/
private theorem completionRecord_eq_of_above {ω η : SpreadWgt d R} {E : Set (SpreadBond d R)}
    (hStep : completionStep ω o ℓ m lambdaP = some n)
    (hOut : ∀ e ∈ E, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n)
    (hDistinct : Set.InjOn ω Eᶜ) (hEq : Set.EqOn ω η Eᶜ)
    (hAbove : ∀ e ∈ E, completionThreshold ω o n e < η e) :
    completionStep η o ℓ m lambdaP = some n ∧
    completionRecord ω o ℓ m lambdaP = completionRecord η o ℓ m lambdaP := by
  have hWinnerOutside {j : ℕ} (hj : j < n) {f : Site d × Site d}
      (hf : ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) = some f) :
      eligibleBond (ordinaryPrimNext_minimizes hf).1 ∉ E := by
    intro he
    obtain ⟨x, hx, hxOut⟩ := hOut _ he
    exact hxOut (winner_bond_internal hj hf x hx)
  have hNext (j : ℕ) (hj : j < n) :
      ordinaryPrimNext η (ordinaryPrimSites ω {o} j) =
        ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) := by
    cases hf : ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) with
    | none =>
        cases hg : ordinaryPrimNext η (ordinaryPrimSites ω {o} j) with
        | none => rfl
        | some g =>
            obtain ⟨f, hf'⟩ := ordinaryPrimNext_exists (ω := ω)
              ⟨g, (ordinaryPrimNext_minimizes hg).1⟩
            rw [hf] at hf'
            contradiction
    | some f =>
        have hfElig := (ordinaryPrimNext_minimizes hf).1
        have hfOut := hWinnerOutside hj hf
        apply ordinaryPrimNext_of_strict_minimum hfElig
        intro g hg hNe
        rw [eligibleBond_weight η hfElig, eligibleBond_weight η hg, ← hEq hfOut]
        by_cases hgE : eligibleBond hg ∈ E
        · have hFront := eligibleBond_frontier hg
          have hFinal := frontier_of_earlier (ordinaryPrimSites_mono ω {o} hj.le) hFront
            (hOut _ hgE)
          have hLower := (completionThreshold_le_iff
            (completionThreshold ω o n (eligibleBond hg)).property.1 (eligibleBond hg)).mp le_rfl
          rw [← winner_label hf]
          exact (hLower hFinal).2 j hj hFront |>.trans_lt (hAbove _ hgE)
        · rw [← hEq (show eligibleBond hg ∈ Eᶜ from hgE)]
          have hMin := (ordinaryPrimNext_minimizes hf).2 g hg
          rw [eligibleBond_weight ω hfElig, eligibleBond_weight ω hg] at hMin
          exact lt_of_le_of_ne hMin (fun h => hNe (eligibleBond_eq hfElig hg
            (hDistinct hfOut hgE (Subtype.ext h))).symm)
  have hSites (j : ℕ) (hj : j ≤ n) : ordinaryPrimSites η {o} j = ordinaryPrimSites ω {o} j := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [ordinaryPrimSites, ordinaryPrimSites, ih (Nat.le_of_succ_le hj), hNext j hj]
  obtain ⟨hFinal, hEarlier⟩ := (completionStep_eq_some_iff ..).mp hStep
  have hFinal' : completionCandidate η o ℓ m lambdaP n := by
    unfold completionCandidate
    rw [hSites n le_rfl]
    refine ⟨hFinal.1, hFinal.2.1, hFinal.2.2.1, fun e he => ?_⟩
    by_cases hE : e ∈ E
    · have hLower := (completionThreshold_le_iff (completionThreshold ω o n e).property.1 e).mp le_rfl
      exact (hLower he).1.trans_lt (hAbove e hE)
    · exact hEq (show e ∈ Eᶜ from hE) ▸ hFinal.2.2.2 e he
  have hEarlier' (j : ℕ) (hj : j < n) (h : completionCandidate η o ℓ m lambdaP j) : False := by
    apply hEarlier j hj
    unfold completionCandidate at h ⊢
    rw [hSites j hj.le] at h
    refine ⟨h.1, h.2.1, h.2.2.1, fun e he => ?_⟩
    obtain ⟨g, hg, rfl⟩ := frontier_eligible he
    obtain ⟨f, hf⟩ := ordinaryPrimNext_exists (ω := ω) ⟨g, hg⟩
    have hfElig := (ordinaryPrimNext_minimizes hf).1
    have hClosed := h.2.2.2 (eligibleBond hfElig) (eligibleBond_frontier hfElig)
    rw [← hEq (hWinnerOutside hj hf)] at hClosed
    have hMin := (ordinaryPrimNext_minimizes hf).2 g hg
    rw [eligibleBond_weight ω hfElig, eligibleBond_weight ω hg] at hMin
    exact hClosed.trans_le hMin
  have hStep' := (completionStep_eq_some_iff η o ℓ m lambdaP n).mpr ⟨hFinal', hEarlier'⟩
  refine ⟨hStep', ?_⟩
  rw [completionRecord, hStep, completionRecord, hStep']
  apply congrArg (Prod.mk (n + 1))
  funext j
  by_cases hj : j < n
  · rw [ite_eq_left hj, ite_eq_left hj, ordinaryWinner, ordinaryWinner, hSites j hj.le, hNext j hj]
    cases hf : ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) with
    | none => simp [spreadWeight, spreadAdj]
    | some f =>
        simp only [Option.getD_some]
        have hfElig := (ordinaryPrimNext_minimizes hf).1
        rw [eligibleBond_weight ω hfElig, eligibleBond_weight η hfElig, hEq (hWinnerOutside hj hf)]
  · rw [ite_eq_right hj, ite_eq_right hj]

private def completionCut (o : Site d) (ℓ : ℝ) (m lambdaP : ℕ)
    (ω : SpreadWgt d R) (e : SpreadBond d R) : unitInterval :=
  completionThreshold ω o ((completionStep ω o ℓ m lambdaP).getD 0) e

private theorem completionCut_eq_recorded (ω : SpreadWgt d R) (e : SpreadBond d R) :
    completionCut o ℓ m lambdaP ω e =
      recordedThreshold o (completionRecord ω o ℓ m lambdaP)
        ((completionRecord ω o ℓ m lambdaP).1 - 1) e := by
  cases h : completionStep ω o ℓ m lambdaP with
  | none =>
      by_cases he : prefixFrontier e {o} <;>
        simp [completionCut, h, completionRecord, recordedThreshold, recordedSites,
          recordedComparison, completionThreshold, ordinaryPrimSites, he,
          Set.projIcc_of_mem zero_le_one (spreadPc d R).property]
  | some n =>
      have hCount : (completionRecord ω o ℓ m lambdaP).1 - 1 = n := by simp [completionRecord, h]
      simpa only [completionCut, h, Option.getD_some, hCount] using (recordedThreshold_eq h e).symm

private theorem completionCut_congr {ω η : SpreadWgt d R}
    (h : completionRecord ω o ℓ m lambdaP = completionRecord η o ℓ m lambdaP) :
    completionCut o ℓ m lambdaP ω = completionCut o ℓ m lambdaP η := by
  funext e
  rw [completionCut_eq_recorded, completionCut_eq_recorded, h]

private theorem measurable_completionCut (e : SpreadBond d R) :
    Measurable (fun ω : SpreadWgt d R => completionCut o ℓ m lambdaP ω e) := by
  have hRecord := measurable_completionRecord (R := R) o ℓ m lambdaP
  simp_rw [completionCut_eq_recorded]
  exact measurable_countable_branch (index := fun ω => (completionRecord ω o ℓ m lambdaP).1)
    (f := fun k ω => recordedThreshold o (completionRecord ω o ℓ m lambdaP) (k - 1) e)
    (fun k => (hRecord.fst.eq_const k).setOf)
    (fun k => (measurable_recordedThreshold o (k - 1) e).comp hRecord)

private def replaceLabels (es : Finset (SpreadBond d R)) (ω fresh : SpreadWgt d R) :
    SpreadWgt d R := fun e => if e ∈ es then fresh e else ω e

private theorem replaceLabels_measurePreserving (es : Finset (SpreadBond d R)) :
    MeasurePreserving (fun p : SpreadWgt d R × SpreadWgt d R => replaceLabels es p.1 p.2)
      ((spreadLaw d R).prod (spreadLaw d R)) (spreadLaw d R) := by
  let f (p : SpreadWgt d R × SpreadWgt d R) := replaceLabels es p.1 p.2
  have hf : Measurable f := measurable_pi_iff.mpr fun e => by
    change Measurable (fun p : SpreadWgt d R × SpreadWgt d R => if e ∈ es then p.2 e else p.1 e)
    by_cases he : e ∈ es
    · simp only [ite_eq_left he]
      exact (measurable_pi_apply e).comp measurable_snd
    · simp only [ite_eq_right he]
      exact (measurable_pi_apply e).comp measurable_fst
  refine ⟨hf, ?_⟩
  unfold spreadLaw
  apply Measure.eq_infinitePi
  intro I B hB
  have hPre : f ⁻¹' Set.pi (↑I) B =
      Set.pi (↑(I.filter fun e => e ∉ es)) B ×ˢ Set.pi (↑(I.filter fun e => e ∈ es)) B := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun e he => by simpa [f, replaceLabels, he.2] using h e he.1,
        fun e he => by simpa [f, replaceLabels, he.2] using h e he.1⟩
    · rintro ⟨h₁, h₂⟩ e he
      by_cases h : e ∈ es
      · simpa [f, replaceLabels, h] using h₂ e ⟨he, h⟩
      · simpa [f, replaceLabels, h] using h₁ e ⟨he, h⟩
  rw [Measure.map_apply hf (.pi I.countable_toSet fun e _ => hB e), hPre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun e _ => hB e), Measure.infinitePi_pi _ (fun e _ => hB e)]
  exact Finset.prod_filter_not_mul_prod_filter I (fun e => e ∈ es) _

private def truncatedLabelLaw (s : unitInterval) : Measure unitInterval :=
  (volume : Measure unitInterval).map (Icc.convexComb s 1)

private theorem measurable_truncatedLabelLaw {B : Set unitInterval} (hB : MeasurableSet B) :
    Measurable (fun s => truncatedLabelLaw s B) := by
  have hJoint : Measurable (fun p : unitInterval × unitInterval => Icc.convexComb p.1 1 p.2) :=
    measurable_affine_label measurable_fst measurable_snd
  simp_rw [truncatedLabelLaw, Measure.map_apply (Icc.continuous_convexComb _ _).measurable hB]
  exact measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) (hJoint hB)

/-- The affine image of the unit uniform, multiplied by the length of the allowed interval. -/
private theorem volume_restrict_above (s : unitInterval) :
    (volume : Measure unitInterval).restrict (Ioi s) =
      ENNReal.ofReal (1 - (s : ℝ)) • truncatedLabelLaw s := by
  by_cases hTop : s = 1
  · subst s
    have hEmpty : Ioi (1 : unitInterval) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => not_lt_of_ge x.property.2 hx
    simp [hEmpty]
  have hs : 0 < 1 - (s : ℝ) := sub_pos.mpr (lt_of_le_of_ne s.property.2
    (fun h => hTop (Subtype.ext h)))
  apply Measure.ext_of_Iic
  intro t
  have hInter : Iic t ∩ Ioi s = Ioc s t := by ext x; simp [and_comm]
  rw [Measure.restrict_apply measurableSet_Iic, hInter, unitInterval.volume_Ioc,
    Measure.smul_apply, smul_eq_mul, truncatedLabelLaw,
    Measure.map_apply (Icc.continuous_convexComb _ _).measurable measurableSet_Iic]
  by_cases hst : s ≤ t
  · have hDiff : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hst
    let u : unitInterval := ⟨((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ)), div_nonneg hDiff hs.le,
      (div_le_one hs).mpr (sub_le_sub_right t.property.2 _)⟩
    have hPre : (Icc.convexComb s 1) ⁻¹' Iic t = Iic u := by
      ext x
      change (↑(Icc.convexComb s 1 x) : ℝ) ≤ (t : ℝ) ↔
        (x : ℝ) ≤ ((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))
      rw [Icc.coe_convexComb, le_div_iff₀ hs]
      change (1 - (x : ℝ)) * (s : ℝ) + (x : ℝ) * 1 ≤ (t : ℝ) ↔
        (x : ℝ) * (1 - (s : ℝ)) ≤ (t : ℝ) - (s : ℝ)
      constructor <;> intro h <;> linarith only [h]
    rw [hPre, unitInterval.volume_Iic, ← ENNReal.ofReal_mul hs.le]
    congr 1
    exact (mul_div_cancel₀ _ hs.ne').symm
  · have hPre : (Icc.convexComb s 1) ⁻¹' Iic t = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hst
        ((Icc.le_convexComb (x := s) (y := 1) s.property.2 x).trans hx)
    rw [hPre, measure_empty, mul_zero, ENNReal.ofReal_eq_zero]
    exact sub_nonpos.mpr (le_of_not_ge hst)

private theorem volume_above_inter {B : Set unitInterval} (hB : MeasurableSet B) (s : unitInterval) :
    (volume : Measure unitInterval) (Ioi s ∩ B) =
      (volume : Measure unitInterval) (Ioi s) * truncatedLabelLaw s B := by
  rw [Set.inter_comm, ← Measure.restrict_apply hB, volume_restrict_above,
    Measure.smul_apply, smul_eq_mul, unitInterval.volume_Ioi]

private theorem spreadLaw_ae_distinct_interior :
    ∀ᵐ ω ∂spreadLaw d R, Function.Injective ω ∧ ∀ e, 0 < ω e ∧ ω e < 1 := by
  have hInterior : ∀ᵐ u ∂(volume : Measure unitInterval), 0 < u ∧ u < 1 := by
    filter_upwards [(volume : Measure unitInterval).ae_ne 0,
      (volume : Measure unitInterval).ae_ne 1] with u hZero hOne
    exact ⟨lt_of_le_of_ne u.property.1 hZero.symm, lt_of_le_of_ne u.property.2 hOne⟩
  exact (spreadLaw_ae_injective (d := d) (R := R)).and
    (spreadLaw_coordinate_ae _ hInterior)

/-- With the outside coordinates fixed, raising the tested labels to one identifies
the record throughout the allowed rectangle for those labels. -/
private theorem completion_section {es : Finset (SpreadBond d R)} {H : Set (SpreadWgt d R)}
    (hH : MeasurableSet[completionRecordInfo R o ℓ m lambdaP] H)
    (hSuccess : ∀ ω ∈ H, ∃ n, completionStep ω o ℓ m lambdaP = some n ∧
      ∀ e ∈ es, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n)
    (ω fresh : SpreadWgt d R)
    (hGood : Function.Injective (replaceLabels es ω fresh) ∧
      ∀ e, 0 < replaceLabels es ω fresh e ∧ replaceLabels es ω fresh e < 1) :
    let η := replaceLabels es ω fresh
    let top := replaceLabels es ω fun _ => 1
    (η ∈ H ↔ top ∈ H ∧ fresh ∈ Set.pi (↑es) (fun e => Ioi (completionCut o ℓ m lambdaP top e))) ∧
      (η ∈ H → completionCut o ℓ m lambdaP η = completionCut o ℓ m lambdaP top) := by
  let η := replaceLabels es ω fresh
  let top := replaceLabels es ω fun _ => 1
  change (η ∈ H ↔ top ∈ H ∧ fresh ∈ Set.pi (↑es) (fun e => Ioi (completionCut o ℓ m lambdaP top e))) ∧
    (η ∈ H → completionCut o ℓ m lambdaP η = completionCut o ℓ m lambdaP top)
  have hStable {a b : SpreadWgt d R}
      (hr : completionRecord a o ℓ m lambdaP = completionRecord b o ℓ m lambdaP) :
      a ∈ H ↔ b ∈ H := by
    obtain ⟨F, _, hF⟩ := MeasurableSpace.measurableSet_comap.mp hH
    rw [← hF]
    simp only [Set.mem_preimage, hr]
  have hEq : Set.EqOn η top (↑es : Set (SpreadBond d R))ᶜ := by
    intro e he
    have he' : e ∉ es := he
    simp only [η, top, replaceLabels, ite_eq_right he']
  have hFresh (e : SpreadBond d R) (he : e ∈ es) : η e = fresh e := by
    simp only [η, replaceLabels, ite_eq_left he]
  have hTop (e : SpreadBond d R) (he : e ∈ es) : top e = 1 := by
    simp only [top, replaceLabels, ite_eq_left he]
  have hRaise (hη : η ∈ H) :
      completionRecord η o ℓ m lambdaP = completionRecord top o ℓ m lambdaP ∧
      ∀ e ∈ es, completionCut o ℓ m lambdaP η e < η e := by
    obtain ⟨n, hStep, hOut⟩ := hSuccess η hη
    have hLt e (he : e ∈ es) := completionThreshold_lt_label hStep hGood.1
      (hGood.2 e).1 (hOut e he)
    have hAbove : ∀ e ∈ (↑es : Set (SpreadBond d R)), completionThreshold η o n e < top e := by
      intro e he
      rw [hTop e he]
      exact (hLt e he).trans (hGood.2 e).2
    exact ⟨(completionRecord_eq_of_above hStep hOut hGood.1.injOn hEq hAbove).2,
      fun e he => by simpa only [completionCut, hStep, Option.getD_some] using hLt e he⟩
  refine ⟨⟨?_, ?_⟩, fun hη => completionCut_congr (hRaise hη).1⟩
  · intro hη
    obtain ⟨hRecord, hAbove⟩ := hRaise hη
    refine ⟨(hStable hRecord).mp hη, fun e he => ?_⟩
    change completionCut o ℓ m lambdaP top e < fresh e
    rw [← completionCut_congr hRecord, ← hFresh e he]
    exact hAbove e he
  · rintro ⟨hSuccessTop, hRect⟩
    obtain ⟨n, hStep, hOut⟩ := hSuccess top hSuccessTop
    have hDistinct : Set.InjOn top (↑es : Set (SpreadBond d R))ᶜ :=
      fun _ hx _ hy h => hGood.1 ((hEq hx).trans (h.trans (hEq hy).symm))
    have hAbove : ∀ e ∈ (↑es : Set (SpreadBond d R)), completionThreshold top o n e < η e := by
      intro e he
      have h := hRect e he
      change completionCut o ℓ m lambdaP top e < fresh e at h
      simpa only [completionCut, hStep, Option.getD_some, hFresh e he] using h
    exact (hStable (completionRecord_eq_of_above hStep hOut hDistinct hEq.symm hAbove).2).mp
      hSuccessTop

private def completionRectangleMass (es : Finset (SpreadBond d R))
    (B : SpreadBond d R → Set unitInterval) (cut : SpreadWgt d R) : ℝ≥0∞ :=
  ∏ e ∈ es, truncatedLabelLaw (cut e) (B e)

private theorem measurable_completionRectangleMass {es : Finset (SpreadBond d R)}
    {B : SpreadBond d R → Set unitInterval} (hB : ∀ e ∈ es, MeasurableSet (B e)) :
    Measurable (fun ω => completionRectangleMass es B (completionCut o ℓ m lambdaP ω)) :=
  Finset.measurable_prod es fun e he =>
    (measurable_truncatedLabelLaw (hB e he)).comp (measurable_completionCut e)

/-- Compute the two sides of the rectangle identity with the complementary labels fixed. -/
private theorem completion_section_mass {es : Finset (SpreadBond d R)}
    {B : SpreadBond d R → Set unitInterval} {H : Set (SpreadWgt d R)}
    (hB : ∀ e ∈ es, MeasurableSet (B e))
    (hH : MeasurableSet[completionRecordInfo R o ℓ m lambdaP] H)
    (hSuccess : ∀ ω ∈ H, ∃ n, completionStep ω o ℓ m lambdaP = some n ∧
      ∀ e ∈ es, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n)
    (ω : SpreadWgt d R)
    (hGood : ∀ᵐ fresh ∂spreadLaw d R, Function.Injective (replaceLabels es ω fresh) ∧
      ∀ e, 0 < replaceLabels es ω fresh e ∧ replaceLabels es ω fresh e < 1) :
    spreadLaw d R (replaceLabels es ω ⁻¹' (H ∩ Set.pi (↑es) B)) =
      ∫⁻ fresh, H.indicator (fun η => completionRectangleMass es B (completionCut o ℓ m lambdaP η))
        (replaceLabels es ω fresh) ∂spreadLaw d R := by
  let μ := spreadLaw d R
  let top := replaceLabels es ω fun _ => 1
  let cut := completionCut o ℓ m lambdaP top
  let A := Set.pi (↑es) (fun e => Ioi (cut e))
  let C := if top ∈ H then A else ∅
  have hA : MeasurableSet A := .pi es.countable_toSet fun _ _ => measurableSet_Ioi
  have hC : MeasurableSet C := by
    by_cases h : top ∈ H <;> simp [C, h, hA]
  have hClass : ∀ᵐ fresh ∂μ,
      (replaceLabels es ω fresh ∈ H ↔ top ∈ H ∧ fresh ∈ A) ∧
      (replaceLabels es ω fresh ∈ H → completionCut o ℓ m lambdaP (replaceLabels es ω fresh) = cut) :=
    hGood.mono fun fresh h => completion_section hH hSuccess ω fresh h
  have hSection : replaceLabels es ω ⁻¹' H =ᵐ[μ] C := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hClass] with fresh hf
    change replaceLabels es ω fresh ∈ H ↔ fresh ∈ C
    rw [hf.1]
    by_cases h : top ∈ H <;> simp [C, h]
  have hPi : replaceLabels es ω ⁻¹' Set.pi (↑es) B = Set.pi (↑es) B := by
    ext fresh
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    exact forall_congr' fun e => forall_congr' fun he => by simp only [replaceLabels, ite_eq_left he]
  have hMass : (fun fresh => H.indicator
        (fun η => completionRectangleMass es B (completionCut o ℓ m lambdaP η))
        (replaceLabels es ω fresh)) =ᵐ[μ] C.indicator (fun _ => completionRectangleMass es B cut) := by
    filter_upwards [hClass, eventuallyEqSet_iff.mp hSection] with fresh hf hMem
    by_cases h : replaceLabels es ω fresh ∈ H
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hMem.mp h), hf.2 h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hc => h (hMem.mpr hc))]
  change μ _ = ∫⁻ fresh, _ ∂μ
  rw [Set.preimage_inter, hPi, measure_congr (ae_eq_set_inter hSection .rfl),
    lintegral_congr_ae hMass, lintegral_indicator_const hC]
  by_cases h : top ∈ H
  · simp only [C, ite_eq_left h, A]
    rw [← Set.pi_inter_distrib]
    unfold μ spreadLaw
    rw [Measure.infinitePi_pi _ (fun e he => measurableSet_Ioi.inter (hB e he)),
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioi), completionRectangleMass,
      mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e he => volume_above_inter (hB e he) (cut e)
  · simp [C, h]

private theorem completedLaw_lintegral {es : Finset (SpreadBond d R)}
    {B : SpreadBond d R → Set unitInterval} {H : Set (SpreadWgt d R)}
    (hB : ∀ e ∈ es, MeasurableSet (B e))
    (hH : MeasurableSet[completionRecordInfo R o ℓ m lambdaP] H)
    (hSuccess : ∀ ω ∈ H, ∃ n, completionStep ω o ℓ m lambdaP = some n ∧
      ∀ e ∈ es, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n) :
    spreadLaw d R (H ∩ Set.pi (↑es) B) =
      ∫⁻ ω in H, completionRectangleMass es B (completionCut o ℓ m lambdaP ω) ∂spreadLaw d R := by
  let μ := spreadLaw d R
  let replace (z : SpreadWgt d R × SpreadWgt d R) := replaceLabels es z.1 z.2
  let mass (ω : SpreadWgt d R) := completionRectangleMass es B (completionCut o ℓ m lambdaP ω)
  have hMass : Measurable mass := measurable_completionRectangleMass hB
  have hHm := (measurable_completionRecord (R := R) o ℓ m lambdaP).comap_le H hH
  have hTest : MeasurableSet (H ∩ Set.pi (↑es) B) := hHm.inter (.pi es.countable_toSet hB)
  have hReplace : MeasurePreserving replace (μ.prod μ) μ := replaceLabels_measurePreserving es
  have hSections : ∀ᵐ ω ∂μ, ∀ᵐ fresh ∂μ, Function.Injective (replaceLabels es ω fresh) ∧
      ∀ e, 0 < replaceLabels es ω fresh e ∧ replaceLabels es ω fresh e < 1 :=
    Measure.ae_ae_of_ae_prod (hReplace.quasiMeasurePreserving.tendsto_ae spreadLaw_ae_distinct_interior)
  calc
    μ (H ∩ Set.pi (↑es) B) = (μ.prod μ) (replace ⁻¹' (H ∩ Set.pi (↑es) B)) := by
      rw [← Measure.map_apply hReplace.measurable hTest, hReplace.map_eq]
    _ = ∫⁻ ω, μ (replaceLabels es ω ⁻¹' (H ∩ Set.pi (↑es) B)) ∂μ :=
      Measure.prod_apply (hReplace.measurable hTest)
    _ = ∫⁻ ω, ∫⁻ fresh, H.indicator mass (replace (ω, fresh)) ∂μ ∂μ :=
      lintegral_congr_ae (hSections.mono fun ω hω => completion_section_mass hB hH hSuccess ω hω)
    _ = ∫⁻ z, H.indicator mass (replace z) ∂μ.prod μ :=
      (lintegral_prod _ ((hMass.indicator hHm).comp hReplace.measurable).aemeasurable).symm
    _ = ∫⁻ ω in H, mass ω ∂μ := by
      rw [hReplace.lintegral_comp (hMass.indicator hHm), lintegral_indicator hHm]

/-- The rectangle law uses the product labels and the successful-record condition. -/
theorem completedLaw_on_record {es : Finset (SpreadBond d R)}
    {B : SpreadBond d R → Set unitInterval} {H : Set (SpreadWgt d R)}
    (hB : ∀ e ∈ es, MeasurableSet (B e))
    (hH : MeasurableSet[completionRecordInfo R o ℓ m lambdaP] H)
    (hSuccess : ∀ ω ∈ H, ∃ n, completionStep ω o ℓ m lambdaP = some n ∧
      ∀ e ∈ es, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n) :
    let threshold := fun ω e => completionThreshold ω o ((completionStep ω o ℓ m lambdaP).getD 0) e
    (spreadLaw d R).real (H ∩ {ω | ∀ e ∈ es, ω e ∈ B e}) =
      (∫ ω in H, ∏ e ∈ es, ((volume : Measure unitInterval).map
        (Icc.convexComb (threshold ω e) 1)).real (B e) ∂spreadLaw d R) := by
  have hMass := measurable_completionRectangleMass (o := o) (ℓ := ℓ) (m := m) (lambdaP := lambdaP) hB
  have hFinite : ∀ᵐ ω ∂(spreadLaw d R).restrict H,
      completionRectangleMass es B (completionCut o ℓ m lambdaP ω) < ∞ := by
    refine ae_of_all _ fun ω => lt_top_iff_ne_top.mpr ?_
    unfold completionRectangleMass
    exact ENNReal.prod_ne_top fun e _ => by unfold truncatedLabelLaw; exact measure_ne_top _ _
  change (spreadLaw d R (H ∩ Set.pi (↑es) B)).toReal = _
  rw [completedLaw_lintegral hB hH hSuccess, ← integral_toReal hMass.aemeasurable hFinite]
  simp only [completionRectangleMass, ENNReal.toReal_prod, truncatedLabelLaw, completionCut, Measure.real]

/-- The full statement of Lemma 27. -/
theorem completedLaw_proved : paperLemCompletedLaw := by
  intro d R _ o ℓ _ m lambdaP _ _ es B hB H hH hSuccess
  exact completedLaw_on_record hB hH hSuccess

/-- On the final frontier, a level above criticality bounds the cutoff exactly when it
bounds the winning labels that were compared to the bond. -/
theorem completionThreshold_le_pc_add_iff {ω : SpreadWgt d R} {e : SpreadBond d R} {β b : ℝ}
    (he : prefixFrontier e (ordinaryPrimSites ω {o} n)) (hβb : 0 ≤ β * b) :
    (completionThreshold ω o n e : ℝ) ≤ (spreadPc d R : ℝ) + β * b ↔
      ∀ j < n, prefixFrontier e (ordinaryPrimSites ω {o} j) →
        (ordinaryWinner ω o j).2 ≤ (spreadPc d R : ℝ) + β * b := by
  have hPc : (spreadPc d R : ℝ) ≤ (spreadPc d R : ℝ) + β * b := le_add_of_nonneg_right hβb
  rw [completionThreshold_le_iff ((spreadPc d R).property.1.trans hPc) e, imp_iff_right he]
  exact ⟨And.right, fun h => ⟨hPc, h⟩⟩

end MSF.Highdim
