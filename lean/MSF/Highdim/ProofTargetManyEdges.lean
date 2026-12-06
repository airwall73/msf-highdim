import MSF.Highdim.ProofClusterTests
import MSF.Highdim.ProofWeakEscape

/-! The many-edges estimate for the exposed target, manuscript lines 1673–1701. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site)
open scoped BigOperators Classical

open private edgesBetween prefixSites prefixTargetEdgeCount from MSF.Highdim.StatementsA
open private ordinaryPrimNext weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private visited_card_le weakExit_ae_injective from MSF.Highdim.ProofClusterTests
open private mem_weakPrimVisited_iff from MSF.Highdim.ProofDyadicDensity
open private contact_of_open_step measurable_contact measurable_visited priorSites visited_mono
  weakExit_real_inter from MSF.Highdim.ProofExploration
open private cubeBonds ordinaryPrimNext_exists ordinaryPrimNext_minimizes
  from MSF.Highdim.ProofForestLower
open private incidentEdge weakMarginal weakMarginal_probability
  weakWeight_incident from MSF.Highdim.ProofPropPoint
open private endpointBonds endpointBonds_card mem_endpointBonds from MSF.Highdim.ProofWeakEscape

attribute [local instance] weakExitLaw_isProbabilityMeasure weakMarginal_probability

variable {d R : ℕ} {D : Finset (Site d)}

private theorem target_mono (ω : WeakExitWgt R D) {a b : ℝ} (hab : a ≤ b) :
    S_b ω a ⊆ S_b ω b := by
  rintro x (hx | ⟨hx, y, hy, hPath⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨hx, y, hy, hPath.mono
      (fun _ _ he => ⟨he.1, he.2.1, he.2.2.trans (add_le_add le_rfl hab)⟩) x y⟩

private theorem prefix_avoids_target {ω : WeakExitWgt R D} {o : D} {n : ℕ} {b : ℝ}
    (hn : 1 ≤ n) (hMass : n ≤ X_b ω o b) :
    ∀ x ∈ prefixSites ω o n, x ∉ S_b ω b := by
  intro x hx hContact
  let j := n - 1
  obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o x j).mp hx
  have hSubset : V_b ω o b ⊆ (priorSites ω o j : Set (Site d)) := by
    rintro z ⟨t, ht, hBefore⟩
    have htj : t < j := lt_of_not_ge fun hjt => hBefore i (hi.trans hjt) x hAt hContact
    cases h : j with
    | zero => omega
    | succ k =>
      exact (mem_weakPrimVisited_iff ω o z k).mpr ⟨t, by omega, ht⟩
  have hPrior (k : ℕ) : (priorSites ω o k).card ≤ k := by
    cases k with
    | zero => simp [priorSites]
    | succ k => exact visited_card_le ω o k
  have hCard := (Set.ncard_le_ncard hSubset (priorSites ω o j).finite_toSet).trans
    (by simpa only [Set.ncard_coe_finset] using hPrior j)
  change X_b ω o b ≤ j at hCard
  dsimp only [j] at hCard
  omega

private theorem weakNext_eq_ordinary (ω : WeakExitWgt R D) {P : Finset (Site d)}
    (hPD : P ⊆ D) : weakPrimNext ω P = ordinaryPrimNext (weakExitExtend ω) P := by
  simp only [weakPrimNext, ordinaryPrimNext, hPD, true_and]

private def halveLabel (v : unitInterval) : unitInterval :=
  ⟨(v : ℝ) / 2, by constructor <;> linarith [v.property.1, v.property.2]⟩

/-- While an internal edge is available, giving every other edge label one
implements the comparisons of invasion restricted to `W`. -/
private def freezeOutside (W : Finset (Site d)) (ω : WeakExitWgt R D) : WeakExitWgt R D :=
  fun e => if e.val ∈ cubeBonds R (W : Set (Site d)) then halveLabel (ω e) else 1

private theorem measurable_freezeOutside (W : Finset (Site d)) :
    Measurable (freezeOutside (R := R) (D := D) W) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e.val ∈ cubeBonds R (W : Set (Site d))
  · simp only [freezeOutside, ite_eq_left he]
    exact (((continuous_apply e).subtype_val.div_const 2).subtype_mk _).measurable
  · simp only [freezeOutside, ite_eq_right he]
    exact measurable_const

private theorem frozen_weight (W : Finset (Site d)) (ω : WeakExitWgt R D)
    {u v : Site d} (hu : u ∈ D) (ha : spreadAdj R u v) :
    spreadWeight (weakExitExtend (freezeOutside W ω)) u v =
      if u ∈ W ∧ v ∈ W then spreadWeight (weakExitExtend ω) u v / 2 else 1 := by
  have hEnds : (incidentEdge hu ha).val ∈ cubeBonds R (W : Set (Site d)) ↔ u ∈ W ∧ v ∈ W := by
    change (∀ x ∈ s(u, v), x ∈ W) ↔ _
    refine ⟨fun h => ⟨h u (Sym2.mem_mk_left _ _), h v (Sym2.mem_mk_right _ _)⟩, ?_⟩
    intro h x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact h.1
    · exact h.2
  rw [weakWeight_incident _ hu ha, weakWeight_incident ω hu ha]
  by_cases h : u ∈ W ∧ v ∈ W
  · simp [freezeOutside, hEnds.mpr h, h, halveLabel]
  · simp [freezeOutside, hEnds.not.mpr h, h]

private theorem frozenNext_eq {ω : WeakExitWgt R D} {W P : Finset (Site d)}
    (hInj : Function.Injective ω) (hPW : P ⊆ W) (hWD : W ⊆ D)
    (hStay : ∀ e, weakPrimNext ω P = some e → e.2 ∈ W) :
    weakPrimNext (freezeOutside W ω) P = weakPrimNext ω P := by
  have hPD := hPW.trans hWD
  rw [weakNext_eq_ordinary _ hPD, weakNext_eq_ordinary _ hPD]
  cases he : ordinaryPrimNext (weakExitExtend ω) P with
  | none =>
    cases hf : ordinaryPrimNext (weakExitExtend (freezeOutside W ω)) P with
    | none => rfl
    | some f =>
      obtain ⟨e, h⟩ := ordinaryPrimNext_exists (ω := weakExitExtend ω)
        ⟨f, (ordinaryPrimNext_minimizes hf).1⟩
      rw [he] at h
      contradiction
  | some e =>
    have heMin := ordinaryPrimNext_minimizes he
    obtain ⟨f, hf⟩ := ordinaryPrimNext_exists (ω := weakExitExtend (freezeOutside W ω))
      ⟨e, heMin.1⟩
    have hfMin := ordinaryPrimNext_minimizes hf
    have heD := hPD heMin.1.1
    have hfD := hPD hfMin.1.1
    have heAdj := heMin.1.2.2
    have hfAdj := hfMin.1.2.2
    have heW : e.1 ∈ W ∧ e.2 ∈ W :=
      ⟨hPW heMin.1.1, hStay e ((weakNext_eq_ordinary ω hPD).trans he)⟩
    have hCompare := hfMin.2 e heMin.1
    rw [frozen_weight W ω hfD hfAdj, frozen_weight W ω heD heAdj,
      ite_eq_left heW] at hCompare
    have hfW : f.1 ∈ W ∧ f.2 ∈ W := by
      by_contra hOut
      rw [ite_eq_right hOut, weakWeight_incident ω heD heAdj] at hCompare
      linarith only [hCompare, (ω (incidentEdge heD heAdj)).property.2]
    rw [ite_eq_left hfW] at hCompare
    have hw := le_antisymm (heMin.2 f hfMin.1) (by linarith only [hCompare])
    rw [weakWeight_incident ω heD heAdj, weakWeight_incident ω hfD hfAdj] at hw
    have hBond := congrArg (fun i : IncidentBond R D => i.val.val) (hInj (Subtype.ext hw))
    have hEq : e = f := by
      rcases Sym2.eq_iff.mp hBond with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Prod.ext h₁ h₂
      · exact (hfMin.1.2.1 (h₁ ▸ heMin.1.1)).elim
    rw [hf, hEq]

private theorem replay_frozen_prefix {ω : WeakExitWgt R D} {o : D} {W : Finset (Site d)}
    (hInj : Function.Injective ω) (hWD : W ⊆ D) {j : ℕ} (hW : weakPrimVisited ω o j ⊆ W) :
    weakPrimVisited (freezeOutside W ω) o j = weakPrimVisited ω o j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hPrev := (visited_mono ω o (Nat.le_succ j)).trans hW
    have hNext : weakPrimNext (freezeOutside W ω) (weakPrimVisited ω o j) =
        weakPrimNext ω (weakPrimVisited ω o j) := by
      apply frozenNext_eq hInj hPrev hWD
      intro e he
      apply hW
      rw [weakPrimVisited, he]
      exact Finset.mem_insert_self _ _
    rw [weakPrimVisited, weakPrimVisited, ih hPrev, hNext]

private def contactBonds (R : ℕ) (D U W : Finset (Site d)) : Finset (IncidentBond R D) :=
  (endpointBonds R U W).preimage Subtype.val Subtype.val_injective.injOn

private theorem contactBonds_card {U W : Finset (Site d)} (hUD : U ⊆ D) (hUW : U ⊆ W) :
    (contactBonds R D U W).card = (edgesBetween R (U : Set (Site d)) (W : Set (Site d))ᶜ).ncard := by
  rw [contactBonds, Finset.card_preimage, Finset.filter_true_of_mem, endpointBonds_card hUW]
  intro e he
  obtain ⟨u, hu, v, _, ha, rfl⟩ := mem_endpointBonds.mp he
  exact ⟨incidentEdge (hUD hu) ha, rfl⟩

private def upperTail (t : ℝ) : Set unitInterval := {u | t < (u : ℝ)}

private theorem measurableSet_upperTail (t : ℝ) : MeasurableSet (upperTail t) :=
  measurableSet_lt measurable_const continuous_subtype_val.measurable

private def closedContacts (I : Finset (IncidentBond R D)) (t : ℝ) : Set (WeakExitWgt R D) :=
  (I : Set (IncidentBond R D)).pi fun _ => upperTail t

private theorem measurable_closedContacts (I : Finset (IncidentBond R D)) (t : ℝ) :
    MeasurableSet (closedContacts I t) :=
  .pi I.countable_toSet fun _ _ => measurableSet_upperTail t

private theorem closedContacts_anti (I : Finset (IncidentBond R D)) {q p : ℝ} (hqp : q ≤ p) :
    closedContacts I p ⊆ closedContacts I q := fun _ h i hi => hqp.trans_lt (h i hi)

private theorem closedContacts_of_target {ω : WeakExitWgt R D} {U W : Finset (Site d)}
    (hUD : U ⊆ D) {a b : ℝ} (hab : a ≤ b)
    (hTarget : S_b ω a = (W : Set (Site d))ᶜ) (hAvoid : ∀ u ∈ U, u ∉ S_b ω b) :
    ω ∈ closedContacts (contactBonds R D U W) ((spreadPc d R : ℝ) + b) := by
  intro e he
  obtain ⟨u, hu, v, hv, ha, hBond⟩ := mem_endpointBonds.mp (Finset.mem_preimage.mp he)
  have heq : e = incidentEdge (hUD hu) ha := Subtype.ext hBond
  have hvTarget : v ∈ S_b ω b := target_mono ω hab (hTarget.symm ▸ hv)
  change (spreadPc d R : ℝ) + b < (ω e : ℝ)
  rw [heq, ← weakWeight_incident ω (hUD hu) ha]
  by_contra! hopen
  exact hAvoid u hu (contact_of_open_step (hUD hu) ⟨ha, hopen⟩ hvTarget)

private theorem uniform_upperTail {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (volume : Measure unitInterval).real (upperTail t) = 1 - t := by
  let u : unitInterval := ⟨t, ht, ht₁⟩
  change (volume : Measure unitInterval).real (Ioi u) = 1 - (u : ℝ)
  rw [Measure.real, unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr ht₁)]

private theorem weakMarginal_upperTail (e : IncidentBond R D) {t : ℝ}
    (hpc : (spreadPc d R : ℝ) < 1) (ht : (spreadPc d R : ℝ) ≤ t) (ht₁ : t ≤ 1) :
    (weakMarginal e).real (upperTail t) =
      (1 - t) / (if ∃ x ∈ e.val.val, x ∉ D then 1 - (spreadPc d R : ℝ) else 1) := by
  by_cases he : ∃ x ∈ e.val.val, x ∉ D
  · let pc := (spreadPc d R : ℝ)
    have hDen : 0 < 1 - pc := sub_pos.mpr hpc
    have hPreimage : (Icc.convexComb (spreadPc d R) 1) ⁻¹' (upperTail t) =
        upperTail ((t - pc) / (1 - pc)) := by
      ext v
      change t < (1 - (v : ℝ)) * pc + (v : ℝ) * 1 ↔ (t - pc) / (1 - pc) < (v : ℝ)
      rw [div_lt_iff₀ hDen]
      constructor <;> intro h <;> linarith only [h]
    simp only [weakMarginal, ite_eq_left he]
    rw [map_measureReal_apply (Icc.continuous_convexComb (spreadPc d R) 1).measurable
      (measurableSet_upperTail t), hPreimage,
      uniform_upperTail (div_nonneg (sub_nonneg.mpr ht) hDen.le)
        ((div_le_one hDen).mpr (by linarith only [ht₁]))]
    change 1 - (t - pc) / (1 - pc) = (1 - t) / (1 - pc)
    field_simp [hDen.ne']
    ring
  · simp only [weakMarginal, ite_eq_right he, div_one]
    exact uniform_upperTail ((spreadPc d R).property.1.trans ht) ht₁

private theorem closedContacts_real (I : Finset (IncidentBond R D)) (t : ℝ) :
    (weakExitLaw R D).real (closedContacts I t) =
      ∏ e ∈ I, (weakMarginal e).real (upperTail t) := by
  change (Measure.infinitePi weakMarginal).real (Set.pi (I : Set (IncidentBond R D))
    (fun _ => upperTail t)) = _
  rw [Measure.real, Measure.infinitePi_pi _ (fun _ _ => measurableSet_upperTail t),
    ENNReal.toReal_prod]
  rfl

private theorem closedContacts_scale (I : Finset (IncidentBond R D)) {q p : ℝ}
    (hpcq : (spreadPc d R : ℝ) ≤ q) (hqp : q ≤ p) (hp : p < 1) :
    (weakExitLaw R D).real (closedContacts I p) =
      (weakExitLaw R D).real (closedContacts I q) * ((1 - p) / (1 - q)) ^ I.card := by
  have hq := hqp.trans_lt hp
  have hpc := hpcq.trans_lt hq
  rw [closedContacts_real, closedContacts_real, Finset.prod_mul_pow_card]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [weakMarginal_upperTail e hpc (hpcq.trans hqp) hp.le,
    weakMarginal_upperTail e hpc hpcq hq.le]
  split <;> field_simp [(sub_pos.mpr hpc).ne', (sub_pos.mpr hq).ne']

private def targetHistory (o : D) (n : ℕ) (a : ℝ) (W U : Finset (Site d)) :
    Set (WeakExitWgt R D) :=
  {ω | S_b ω a = (W : Set (Site d))ᶜ ∧ weakPrimVisited (freezeOutside W ω) o (n - 1) = U}

private theorem measurable_targetHistory (o : D) (n : ℕ) (a : ℝ) (W U : Finset (Site d)) :
    MeasurableSet (targetHistory (R := R) o n a W U) := by
  have hTarget : Measurable (fun ω : WeakExitWgt R D => S_b ω a = (W : Set (Site d))ᶜ) := by
    simp_rw [Set.ext_iff]
    exact .forall fun x => (measurable_contact a x).iff measurable_const
  exact (hTarget.and (((measurable_visited o (n - 1)).comp (measurable_freezeOutside W)).eq_const U)).setOf

private def eraseContacts (I : Finset (IncidentBond R D)) (ω : WeakExitWgt R D) : WeakExitWgt R D :=
  fun e => if e ∈ I then 1 else ω e

private theorem measurable_eraseContacts (I : Finset (IncidentBond R D)) : Measurable (eraseContacts I) := by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he : e ∈ I
  · simp only [eraseContacts, ite_eq_left he]
    exact measurable_const
  · simp only [eraseContacts, ite_eq_right he]
    exact measurable_pi_apply e

private theorem target_eraseContacts {I : Finset (IncidentBond R D)} {a : ℝ} {ω : WeakExitWgt R D}
    (hq : (spreadPc d R : ℝ) + a < 1) (hClosed : ω ∈ closedContacts I ((spreadPc d R : ℝ) + a)) :
    S_b (eraseContacts I ω) a = S_b ω a := by
  let q := (spreadPc d R : ℝ) + a
  have hSteps : (fun u v => u ∈ D ∧ spreadOpened (weakExitExtend (eraseContacts I ω)) q u v) =
      (fun u v => u ∈ D ∧ spreadOpened (weakExitExtend ω) q u v) := by
    funext u v
    apply propext
    refine and_congr_right fun hu => ?_
    by_cases ha : spreadAdj R u v
    · let e := incidentEdge hu ha
      simp only [spreadOpened, ha, true_and, weakWeight_incident _ hu ha]
      change (eraseContacts I ω e : ℝ) ≤ q ↔ (ω e : ℝ) ≤ q
      by_cases he : e ∈ I
      · simp only [eraseContacts, ite_eq_left he]
        exact iff_of_false hq.not_ge (hClosed e he).not_ge
      · simp only [eraseContacts, ite_eq_right he]
    · simp [spreadOpened, ha]
  change ((D : Set (Site d))ᶜ ∪ _) = _
  unfold S_b
  rw [show (spreadPc d R : ℝ) + a = q from rfl, hSteps]

/-- On a fixed target and deleted prefix, the candidate labels are tested
only against the lower level. Raising that level multiplies their tails. -/
private theorem targetHistory_closedContacts (o : D) (n : ℕ) {W U : Finset (Site d)}
    (hWD : W ⊆ D) (hUW : U ⊆ W) {a p : ℝ} (ha : 0 ≤ a) (hqp : (spreadPc d R : ℝ) + a ≤ p)
    (hp : p < 1) :
    let I := contactBonds R D U W
    let B := targetHistory o n a W U
    (weakExitLaw R D).real (B ∩ closedContacts I p) =
      (weakExitLaw R D).real B * ((1 - p) / (1 - ((spreadPc d R : ℝ) + a))) ^ I.card := by
  intro I B
  let q := (spreadPc d R : ℝ) + a
  let μ := weakExitLaw R D
  let J : Set (SpreadBond d R) := ↑(endpointBonds R U W)
  let A := eraseContacts I ⁻¹' B
  have hq : q < 1 := hqp.trans_lt hp
  have hMeas : MeasurableSet A := measurable_eraseContacts I (measurable_targetHistory o n a W U)
  have hFactor (t : ℝ) : μ.real (A ∩ closedContacts I t) =
      μ.real A * μ.real (closedContacts I t) := by
    refine weakExit_real_inter (E := Jᶜ) (F := J) disjoint_compl_left hMeas
      (measurable_closedContacts I t) ?_ ?_
    · intro ω η hEq hA
      have hErase : eraseContacts I ω = eraseContacts I η := by
        funext e
        by_cases he : e ∈ I
        · simp only [eraseContacts, ite_eq_left he]
        · have hOutside : e.val ∉ J := fun h => he (Finset.mem_preimage.mpr h)
          simpa only [eraseContacts, ite_eq_right he] using hEq hOutside
      change eraseContacts I η ∈ B
      rw [← hErase]
      exact hA
    · intro ω η hEq hClosed e he
      change t < (η e : ℝ)
      rw [← hEq (show e.val ∈ J from Finset.mem_preimage.mp he)]
      exact hClosed e he
  have hFreeze (ω : WeakExitWgt R D) : freezeOutside W (eraseContacts I ω) = freezeOutside W ω := by
    funext e
    by_cases he : e.val ∈ cubeBonds R (W : Set (Site d))
    · have heI : e ∉ I := by
        intro heI
        obtain ⟨u, _, v, hv, ha, hBond⟩ := mem_endpointBonds.mp (Finset.mem_preimage.mp heI)
        rw [hBond] at he
        exact hv (he v (Sym2.mem_mk_right u v))
      simp only [freezeOutside, ite_eq_left he, eraseContacts, ite_eq_right heI]
    · simp only [freezeOutside, ite_eq_right he]
  have hSame (t : ℝ) (hqt : q ≤ t) : A ∩ closedContacts I t = B ∩ closedContacts I t := by
    ext ω
    refine and_congr_left fun hClosed => ?_
    change (S_b (eraseContacts I ω) a = _ ∧ weakPrimVisited (freezeOutside W (eraseContacts I ω)) o _ = _) ↔
      (S_b ω a = _ ∧ weakPrimVisited (freezeOutside W ω) o _ = _)
    rw [target_eraseContacts hq (closedContacts_anti I hqt hClosed), hFreeze ω]
  have hBaseClosed : B ⊆ closedContacts I q := by
    rintro ω ⟨hTarget, _⟩
    exact closedContacts_of_target (hUW.trans hWD) le_rfl hTarget
      (fun u hu => hTarget.symm ▸ (show u ∉ (W : Set (Site d))ᶜ from fun h => h (hUW hu)))
  change μ.real (B ∩ closedContacts I p) = μ.real B * ((1 - p) / (1 - q)) ^ I.card
  rw [← hSame p hqp, hFactor p, closedContacts_scale I (le_add_of_nonneg_right ha) hqp hp,
    ← mul_assoc, ← hFactor q, hSame q le_rfl, inter_eq_left.mpr hBaseClosed]

/-- Result 14 of the manuscript. -/
theorem targetManyEdges_proved : paperLemTargetManyEdges := by
  intro d R mf armMax c_cube absorbCoeff cut D o b hb hbMax n m hn _hm
  let q := (spreadPc d R : ℝ) + b / 2
  let p := (spreadPc d R : ℝ) + b
  let r := (1 - p) / (1 - q)
  let μ := weakExitLaw R D
  have hHalf : b / 2 ≤ b := by linarith
  have hqp : q ≤ p := add_le_add le_rfl hHalf
  have hp : p < 1 := by dsimp only [p]; linarith [cut.b_max_bounds.2.2]
  have hDen : 0 < 1 - q := sub_pos.mpr (hqp.trans_lt hp)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hp.le) hDen.le
  have hr₁ : r ≤ 1 := (div_le_one hDen).mpr (sub_le_sub_left hqp 1)
  let contacts (s : Finset (Site d) × Finset (Site d)) := contactBonds R D s.2 s.1
  let strata := (D.powerset ×ˢ D.powerset).filter fun s => s.2 ⊆ s.1 ∧ m ≤ (contacts s).card
  let B (s : Finset (Site d) × Finset (Site d)) := targetHistory (R := R) o n (b / 2) s.1 s.2
  let A (s : Finset (Site d) × Finset (Site d)) := B s ∩ closedContacts (contacts s) p
  let E : Set (WeakExitWgt R D) := {ω | n ≤ X_b ω o b ∧ m ≤ prefixTargetEdgeCount ω o b n}
  have hCover : E ≤ᵐ[μ] (⋃ s ∈ strata, A s) := by
    filter_upwards [weakExit_ae_injective mf D] with ω hInj hω
    let W := D.filter fun u => u ∉ S_b ω (b / 2)
    let U := prefixSites ω o n
    have hWD : W ⊆ D := Finset.filter_subset _ _
    have hTarget : S_b ω (b / 2) = (W : Set (Site d))ᶜ := by
      ext u
      change u ∈ S_b ω (b / 2) ↔ u ∉ W
      constructor
      · exact fun hu hW => (Finset.mem_filter.mp hW).2 hu
      · intro hu
        by_contra hNot
        exact hu (Finset.mem_filter.mpr ⟨by
          by_contra hOutside
          exact hNot (Or.inl hOutside), hNot⟩)
    have hAvoid := prefix_avoids_target hn hω.1
    have hUW : U ⊆ W := by
      intro u hu
      by_contra hNot
      exact hAvoid u hu (target_mono ω hHalf (hTarget.symm ▸ hNot))
    have hUD := hUW.trans hWD
    have hCount : (contacts (W, U)).card = prefixTargetEdgeCount ω o b n := by
      rw [show contacts (W, U) = contactBonds R D U W from rfl, contactBonds_card hUD hUW,
        prefixTargetEdgeCount, hTarget]
    have hs : (W, U) ∈ strata := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hWD, Finset.mem_powerset.mpr hUD⟩,
        hUW, hCount ▸ hω.2⟩
    exact mem_iUnion₂.mpr ⟨(W, U), hs, ⟨hTarget, replay_frozen_prefix hInj hWD hUW⟩,
      closedContacts_of_target hUD hHalf hTarget hAvoid⟩
  have hDis : (strata : Set (Finset (Site d) × Finset (Site d))).PairwiseDisjoint B := by
    apply Set.pairwiseDisjoint_iff.mpr
    rintro ⟨W, U⟩ _ ⟨W', U'⟩ _ ⟨ω, hω, hω'⟩
    obtain rfl : W = W' := Finset.coe_injective (compl_injective (hω.1.symm.trans hω'.1))
    obtain rfl : U = U' := hω.2.symm.trans hω'.2
    rfl
  have hBound s (hs : s ∈ strata) : μ.real (A s) ≤ μ.real (B s) * r ^ m := by
    obtain ⟨hPower, hUW, hCount⟩ := Finset.mem_filter.mp hs
    have hWD := Finset.mem_powerset.mp (Finset.mem_product.mp hPower).1
    exact (targetHistory_closedContacts o n hWD hUW (by positivity) hqp hp).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr₁ hCount) measureReal_nonneg)
  change μ.real E ≤ r ^ m
  calc
    _ ≤ μ.real (⋃ s ∈ strata, A s) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hCover)
    _ ≤ ∑ s ∈ strata, μ.real (A s) := measureReal_biUnion_finset_le strata A
    _ ≤ ∑ s ∈ strata, μ.real (B s) * r ^ m := Finset.sum_le_sum hBound
    _ = μ.real (⋃ s ∈ strata, B s) * r ^ m := by
      rw [← Finset.sum_mul, measureReal_biUnion_finset hDis (fun s _ => measurable_targetHistory o n _ s.1 s.2)]
    _ ≤ r ^ m := mul_le_of_le_one_left (pow_nonneg hr m) measureReal_le_one

end MSF.Highdim
