import MSF10.ClassicalLaceWitnesses

/-! The BK comparison of the positive pivotal terms with the critical ladder majorant. -/

noncomputable section

namespace MSF10.ClassicalLace

open Function MeasureTheory Set
open MSF.Highdim (spreadGraph spreadLaw SpreadWgt)
open WP2 (Site)
open scoped Classical ENNReal

open private viaVertices noCuttingProbability pivotalStep from MSF10.ClassicalLacePivotal
open private NoCut Cluster witness from MSF10.ClassicalLaceWitnesses
open private noCut_measurable off_measurable positiveTerm bondSum bondSum_eq_econv
  lastBondKernel tail head from MSF10.ClassicalLaceIdentity
open private armsOn_prob_le deletedBondSet_diag deletedTau_eq connection_eq_connectionOn_univ
  from MSF10.PivotalIdentity
open private line triangle ladderTail incomingTriangle_mass zerothDiagram_mass ladderTail_mass
  from MSF10.ClassicalLaceDiagrams
open private criticalProbability from MSF10.ClassicalLaceSeries
open private criticalLadderBlock criticalLadderMass from MSF10.Statements
open private tau_param_mono tau_nonneg unitSteps mem_unitSteps from MSF10.Subcritical
open private connection_eq_tau econv conv_comm J_nonneg from MSF10.OdeBlock
open private spreadLaw_probability measurable_reachable from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

private abbrev Sites := Site dd
private abbrev Ends := Sites × Sites
private abbrev Bonds := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)
private abbrev Labels := SpreadWgt dd 1
private abbrev μ := spreadLaw dd 1

private theorem line_swap (a b : Sites) : line (a - b) = line (b - a) := by
  apply congrArg ENNReal.ofReal
  rw [← neg_sub b a, tau_even]

private def witnesses (p : unitInterval) (L : List Ends) : Set Labels := {ω | witness p ω L}

private theorem bk_le_critical (p : unitInterval) (hp : (p : ℝ) ≤ pc) (L : List Ends) :
    μ (witnesses p L) ≤ (L.map fun ab => line (ab.2 - ab.1)).prod := by
  have hτ (a b : Sites) : deletedTau (p : ℝ) 0 0 a b = tau p (b - a) := by
    rw [deletedTau_eq, deletedBondSet_diag, ← connection_eq_connectionOn_univ, connection_eq_tau]
  have h := armsOn_prob_le 0 0 p.property L
  simp_rw [deletedBondSet_diag, hτ] at h
  apply (le_of_eq_of_le (ENNReal.ofReal_toReal (measure_ne_top μ (witnesses p L))).symm
    (ENNReal.ofReal_le_ofReal h)).trans
  clear h
  induction L with
  | nil => simp
  | cons ab L ih =>
    simp only [List.map_cons, List.prod_cons, ENNReal.ofReal_mul (tau_nonneg p _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (tau_param_mono hp _)) ih

private theorem measure_le_sum {ι : Type*} [Countable ι] {E : Set Labels} {W : ι → Set Labels}
    (h : E ⊆ ⋃ j, W j) : μ E ≤ ∑' j, μ (W j) :=
  (measure_mono h).trans (measure_iUnion_le W)

private def boundary (A : Set Sites) (a : Sites) (D : Ends → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' c : Ends, if c.1 ∈ A then line (c.2 - a) * D c else 0

private def attachEvent (p : unitInterval) (A : Set Sites) (a : Sites) (e : Bonds) (z : Sites) :
    Set Labels := {ω | NoCut p ω A a (tail e) ∧ z ∈ Cluster p ω e a}

private theorem attachEvent_measurable (p : unitInterval) (A : Set Sites) (a : Sites) (e : Bonds)
    (z : Sites) : MeasurableSet (attachEvent p A a e z) :=
  ((noCut_measurable p A a (tail e)).and (measurable_reachable (off_measurable p e) a z)).setOf

private theorem terminal_prob_le (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (A : Set Sites) (a x : Sites) :
    noCuttingProbability p A a x ≤ boundary A a (fun c => triangle c.1 c.2 x) := by
  let W (c : Ends) := {ω | c.1 ∈ A ∧ ω ∈ witnesses p [(a,c.2), (c.2,c.1), (c.2,x), (c.1,x)]}
  refine (measure_le_sum (W := W) ?_).trans (ENNReal.tsum_le_tsum fun c => ?_)
  · intro ω hω
    obtain ⟨z, hz, t, ht⟩ := terminal_witness hω
    exact mem_iUnion.mpr ⟨(z,t), hz, ht⟩
  · by_cases hc : c.1 ∈ A
    · simpa [W, hc, triangle, line_swap c.1 c.2, mul_assoc, mul_comm, mul_left_comm] using
        bk_le_critical p hp [(a,c.2), (c.2,c.1), (c.2,x), (c.1,x)]
    · simp [W, hc]

private theorem initial_prob_le (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (a : Sites) (e : Bonds) (x : Sites) :
    μ (attachEvent p univ a e x) ≤ ∑' w, triangle a w (tail e) * line (x - w) := by
  let W (w : Sites) := witnesses p [(a,tail e), (a,w), (w,tail e), (w,x)]
  refine (measure_le_sum (W := W) ?_).trans (ENNReal.tsum_le_tsum fun w => ?_)
  · intro ω hω
    obtain ⟨w, hw⟩ := initial_witness hω.1 hω.2
    exact mem_iUnion.mpr ⟨w, hw⟩
  · simpa [W, triangle, mul_assoc, mul_comm, mul_left_comm] using
      bk_le_critical p hp [(a,tail e), (a,w), (w,tail e), (w,x)]

private def firstArms (a u w x : Sites) (c : Ends) : List Ends :=
  [(a,c.2), (c.2,c.1), (c.2,w), (c.1,u), (w,u), (w,x)]

private def secondArms (a u w x z t : Sites) : List Ends :=
  [(a,w), (w,t), (t,z), (t,u), (z,u), (w,x)]

private theorem middle_prob_le (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (A : Set Sites) (a : Sites) (e : Bonds) (x : Sites) :
    μ (attachEvent p A a e x) ≤ ∑' w : Sites,
      boundary A a (fun c => BCHSS.B2 pc c.1 c.2 w (tail e)) * line (x - w) := by
  let u := tail e
  let W₁ (w : Sites) (c : Ends) := witnesses p (firstArms a u w x c)
  let W₂ (w : Sites) (z : Sites) := ⋃ t, witnesses p (secondArms a u w x z t)
  let W (w : Sites) (c : Ends) := {ω | c.1 ∈ A ∧ (ω ∈ W₁ w c ∨ c.2 = w ∧ ω ∈ W₂ w c.1)}
  have hsub : attachEvent p A a e x ⊆ ⋃ w, ⋃ c, W w c := by
    intro ω hω
    obtain ⟨z, hz, t, w, h₁ | h₂⟩ := middle_witness hω.1 hω.2
    · exact mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨(z,t), hz, Or.inl h₁⟩⟩
    · exact mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨(z,w), hz, Or.inr ⟨rfl, mem_iUnion.mpr ⟨t,h₂⟩⟩⟩⟩
  refine (measure_le_sum hsub).trans (ENNReal.tsum_le_tsum fun w => ?_)
  refine (measure_iUnion_le (W w)).trans ?_
  rw [boundary, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases hz : c.1 ∈ A
  · let Q := fun v : Bool => line (c.2 - a) * BCHSS.B2Type pc v c.1 c.2 w u * line (x - w)
    have h₁ : μ (W₁ w c) ≤ Q false := by
      simpa [W₁, firstArms, Q, BCHSS.B2Type, line_swap c.1 c.2, mul_assoc, mul_comm, mul_left_comm] using
        bk_le_critical p hp (firstArms a u w x c)
    have h₂ : μ {ω | c.2 = w ∧ ω ∈ W₂ w c.1} ≤ Q true := by
      by_cases hw : c.2 = w
      · simp only [hw, true_and, ofPred_mem_eq, W₂]
        refine (measure_iUnion_le (fun t => witnesses p (secondArms a u w x c.1 t))).trans ?_
        refine (ENNReal.tsum_le_tsum fun t => bk_le_critical p hp (secondArms a u w x c.1 t)).trans_eq ?_
        simp only [Q, BCHSS.B2Type, hw, ite_true, secondArms, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun t => by simp only [line, mul_assoc, mul_comm, mul_left_comm]
      · simp [hw]
    have hW : W w c = W₁ w c ∪ {ω | c.2 = w ∧ ω ∈ W₂ w c.1} := by
      ext ω
      simp [W, hz]
    rw [hW, ite_eq_left hz]
    refine ((measure_union_le _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
    simp [Q, BCHSS.B2, mul_add, add_mul, u]
  · simp [W, hz]

private abbrev criticalWeight : ℝ≥0∞ := ENNReal.ofReal pc

private theorem criticalLastBond_eq (z : Sites) :
    lastBondKernel criticalProbability z = ENNReal.ofReal (20 * pc * conv J (tau pc) z) := by
  have hsum : Summable (fun d => tau pc (z - d) * J d) := by
    apply summable_of_ne_finset_zero (s := unitSteps dd)
    intro d hd
    have hn : ¬ MSF.Highdim.spreadAdj 1 (0 : Sites) d := fun h => hd (mem_unitSteps.mpr h)
    simp [J, hn]
  have hconv : econv line (ENNReal.ofReal ∘ J) z = ENNReal.ofReal (conv (tau pc) J z) := by
    simp only [econv, conv, Function.comp_apply]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (tau_nonneg pc _) (J_nonneg _)) hsum]
    exact tsum_congr fun _ => (ENNReal.ofReal_mul (tau_nonneg pc _)).symm
  have hp : 0 ≤ pc := criticalProbability.property.1
  rw [show conv J (tau pc) = conv (tau pc) J from conv_comm J _,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num) hp), ← hconv]
  simp only [lastBondKernel, econv, Function.comp_apply, ← ENNReal.tsum_mul_left]
  change (∑' d : ↥(unitSteps dd), criticalWeight * line (z - d.val)) = _
  have hsum' : (∑' d : ↥(unitSteps dd), criticalWeight * line (z - d.val)) =
      ∑' d : Sites, (↑(unitSteps dd) : Set Sites).indicator (fun u => criticalWeight * line (z - u)) d :=
    tsum_subtype (↑(unitSteps dd) : Set Sites) (fun d => criticalWeight * line (z - d))
  rw [hsum']
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ unitSteps dd
  · have hAdj : MSF.Highdim.spreadAdj 1 (0 : Sites) d := mem_unitSteps.mp hd
    have hJ : J d = 1 / 20 := by simp [J, hAdj]
    rw [Set.indicator_of_mem (show d ∈ (↑(unitSteps dd) : Set Sites) from hd), hJ,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20)]
    have hc : ENNReal.ofReal 20 * ENNReal.ofReal (1 / 20) = 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 20)]
      norm_num
    calc
      _ = (ENNReal.ofReal 20 * ENNReal.ofReal (1 / 20)) * (criticalWeight * line (z - d)) := by
        rw [hc, one_mul]
      _ = _ := by simp only [criticalWeight]; ac_rfl
  · have hn : ¬ MSF.Highdim.spreadAdj 1 (0 : Sites) d := fun h => hd (mem_unitSteps.mpr h)
    rw [Set.indicator_of_notMem (show d ∉ (↑(unitSteps dd) : Set Sites) from hd),
      show J d = 0 by simp [J, hn], ENNReal.ofReal_zero, mul_zero, mul_zero]

private theorem weighted_bonds (F : Sites → ℝ≥0∞) (x : Sites) :
    (∑' e : Bonds, criticalWeight * F (tail e) * line (x - head e)) =
      ∑' u : Sites, F u * ENNReal.ofReal (20 * pc * conv J (tau pc) (x - u)) := by
  change bondSum criticalProbability (fun _ _ => F) univ 0 x = _
  rw [bondSum_eq_econv, econv]
  exact tsum_congr fun u => by rw [criticalLastBond_eq, mul_comm]

private theorem integrate_attach {p : unitInterval} {F : Set Sites → Sites → Sites → ℝ≥0∞}
    {D : Ends → ℝ≥0∞} (A : Set Sites) (a x : Sites) (e : Bonds)
    (hF : ∀ S b, F S b x ≤ boundary S b D) :
    (∫⁻ ω, (if NoCut p ω A a (tail e) then F (Cluster p ω e a) (head e) x else 0) ∂μ) ≤
      ∑' c : Ends, μ (attachEvent p A a e c.1) * (line (c.2 - head e) * D c) := by
  let W (c : Ends) := attachEvent p A a e c.1
  let K (c : Ends) := line (c.2 - head e) * D c
  calc
    _ ≤ ∫⁻ ω, ∑' c : Ends, (W c).indicator (fun _ => K c) ω ∂μ := by
      apply lintegral_mono
      intro ω
      change (if NoCut p ω A a (tail e) then F (Cluster p ω e a) (head e) x else 0) ≤ _
      by_cases h : NoCut p ω A a (tail e)
      · rw [ite_eq_left h]
        refine (hF _ _).trans (ENNReal.tsum_le_tsum fun c => ?_)
        simp [W, attachEvent, K, h, Set.indicator]
      · rw [ite_eq_right h]
        exact zero_le
    _ = _ := by
      have hMeas (c : Ends) : AEMeasurable ((W c).indicator (fun _ => K c)) μ :=
        (measurable_const.indicator (attachEvent_measurable p A a e c.1)).aemeasurable
      rw [lintegral_tsum hMeas]
      exact tsum_congr fun c => (lintegral_indicator_const (attachEvent_measurable p A a e c.1) _).trans (mul_comm _ _)

private def stepSummand (K D : Ends → ℝ≥0∞) (e : Bonds) : ℝ≥0∞ :=
  criticalWeight * ∑' c : Ends,
    (∑' w : Sites, K (w, tail e) * line (c.1 - w)) * (line (c.2 - head e) * D c)

private theorem stepSummand_le {p : unitInterval} (hp : (p : ℝ) ≤ pc)
    {F : Set Sites → Sites → Sites → ℝ≥0∞} {D : Ends → ℝ≥0∞} {K : Ends → ℝ≥0∞}
    (A : Set Sites) (a x : Sites) (e : Bonds) (hF : ∀ S b, F S b x ≤ boundary S b D)
    (hK : ∀ z, μ (attachEvent p A a e z) ≤ ∑' w : Sites, K (w, tail e) * line (z - w)) :
    ENNReal.ofReal (p : ℝ) *
      (∫⁻ ω, (if NoCut p ω A a (tail e) then F (Cluster p ω e a) (head e) x else 0) ∂μ) ≤
      stepSummand K D e :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal hp) ((integrate_attach A a x e hF).trans
    (ENNReal.tsum_le_tsum fun c => mul_le_mul' (hK c.1) le_rfl))

private theorem tsum_stepSummand (K D : Ends → ℝ≥0∞) :
    (∑' e : Bonds, stepSummand K D e) =
      ∑' b : Ends, K b * ∑' c : Ends, BCHSS.B1 pc b.1 b.2 c.1 c.2 * D c := by
  unfold stepSummand
  calc
    _ = ∑' c : Ends, ∑' w : Sites, ∑' e : Bonds,
        (criticalWeight * K (w, tail e) * line (c.2 - head e)) * (line (c.1 - w) * D c) := by
      simp only [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun c => ?_
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun w => tsum_congr fun e => by ac_rfl
    _ = ∑' c : Ends, ∑' w : Sites, ∑' u : Sites, K (w,u) * (BCHSS.B1 pc w u c.1 c.2 * D c) := by
      refine tsum_congr fun c => tsum_congr fun w => ?_
      rw [ENNReal.tsum_mul_right, weighted_bonds (fun u => K (w,u)) c.2, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun u => by simp only [BCHSS.B1, line]; ac_rfl
    _ = _ := by
      calc
        _ = ∑' c : Ends, ∑' b : Ends, K b * (BCHSS.B1 pc b.1 b.2 c.1 c.2 * D c) :=
          tsum_congr fun _ => ENNReal.tsum_prod'.symm
        _ = ∑' b : Ends, ∑' c : Ends, K b * (BCHSS.B1 pc b.1 b.2 c.1 c.2 * D c) :=
          ENNReal.tsum_comm
        _ = _ := by simp only [ENNReal.tsum_mul_left]

private theorem step_le {p : unitInterval} (hp : (p : ℝ) ≤ pc)
    {F : Set Sites → Sites → Sites → ℝ≥0∞} {D : Ends → ℝ≥0∞} {K : Ends → ℝ≥0∞}
    (A : Set Sites) (a x : Sites) (hF : ∀ S b, F S b x ≤ boundary S b D)
    (hK : ∀ (e : Bonds) (z : Sites), μ (attachEvent p A a e z) ≤
      ∑' w : Sites, K (w, tail e) * line (z - w)) :
    pivotalStep p F A a x ≤ ∑' b : Ends, K b * ∑' c : Ends, BCHSS.B1 pc b.1 b.2 c.1 c.2 * D c :=
  (ENNReal.tsum_le_tsum fun e => stepSummand_le hp A a x e hF (hK e)).trans_eq (tsum_stepSummand K D)

private def beforeBond : ℕ → Ends → Sites → ℝ≥0∞
  | 0 => fun c x => triangle c.1 c.2 x
  | r + 1 => fun c x => ∑' b : Ends, BCHSS.B2 pc c.1 c.2 b.1 b.2 * ladderTail r b x

private theorem sum_B1_beforeBond (r : ℕ) (b : Ends) (x : Sites) :
    (∑' c : Ends, BCHSS.B1 pc b.1 b.2 c.1 c.2 * beforeBond r c x) = ladderTail r b x := by
  cases r with
  | zero => rfl
  | succ r =>
    simp only [beforeBond, ladderTail, criticalLadderBlock_false_none_pair, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_right, mul_assoc]
    exact ENNReal.tsum_comm

private theorem boundary_succ (n : ℕ) (A : Set Sites) (a x : Sites) :
    (∑' b : Ends, boundary A a (fun c => BCHSS.B2 pc c.1 c.2 b.1 b.2) * ladderTail n b x) =
      boundary A a (fun c => beforeBond (n + 1) c x) := by
  simp only [boundary, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  split_ifs
  · simp only [beforeBond, ← ENNReal.tsum_mul_left, mul_assoc]
  · simp

private theorem positiveTerm_le (p : unitInterval) (hp : (p : ℝ) ≤ pc) (n : ℕ)
    (A : Set Sites) (a x : Sites) :
    positiveTerm p n A a x ≤ boundary A a (fun c => beforeBond n c x) := by
  induction n generalizing A a with
  | zero => exact terminal_prob_le p hp A a x
  | succ n ih =>
    simp only [positiveTerm, Function.iterate_succ_apply'] at ih ⊢
    refine (step_le (K := fun b => boundary A a (fun c => BCHSS.B2 pc c.1 c.2 b.1 b.2))
      hp A a x (fun S b => ih S b) (middle_prob_le p hp A a)).trans_eq ?_
    simpa only [sum_B1_beforeBond] using boundary_succ n A a x

/-- [PROVED] The positive pivotal coefficients are bounded by the common critical
diagram. The witnesses of BCHSS v1, (4.8)–(4.10), give the factors of (4.21) by BK.
Only countable sums of nonnegative terms are used, so the comparison includes `p = pc`. -/
theorem pivotalCoefficient_le_diagramMajorant (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (n : ℕ) (x : Sites) : pivotalCoefficient p n x ≤ diagramMajorant n x := by
  cases n with
  | zero =>
    by_cases hx : x = 0
    · simp [pivotalCoefficient, hx]
    · simp only [pivotalCoefficient, ite_eq_right hx]
      have h := measure_mono (μ := μ) (s := {ω | NoCut p ω univ 0 x}) (t := witnesses p [(0,x),(0,x)])
        (fun _ h => zeroth_witness h)
      exact h.trans (by simpa [diagramMajorant] using bk_le_critical p hp [(0,x),(0,x)])
  | succ n =>
    simp only [pivotalCoefficient, Function.iterate_succ_apply']
    refine (step_le (K := fun b => triangle 0 b.1 b.2) hp univ 0 x (fun S b => positiveTerm_le p hp n S b x)
      (initial_prob_le p hp 0)).trans_eq ?_
    simp [diagramMajorant, sum_B1_beforeBond]

/-- [PROVED] The positive mass at each expansion order is bounded by the geometric
ladder estimate of BCHSS v1, Proposition 4.1 and (4.34), including at criticality. -/
theorem pivotalCoefficient_mass_le (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (hLadders : ∀ a : Ends, ∀ r : ℕ,
      criticalLadderMass false (List.replicate r none) a ≤ ENNReal.ofReal
        ((2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) ^ r))
    (n : ℕ) : (∑' x, pivotalCoefficient p n x) ≤ BCHSS.plainTriangle pc * ENNReal.ofReal
      ((2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) ^ n) := by
  refine (ENNReal.tsum_le_tsum (pivotalCoefficient_le_diagramMajorant p hp n)).trans ?_
  cases n with
  | zero => simpa using zerothDiagram_mass
  | succ n =>
    simp only [diagramMajorant]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ((ladderTail_mass n a).trans (hLadders a _))).trans ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' incomingTriangle_mass le_rfl

/-- [PROVED] The geometric mass estimate sums uniformly in the parameter up to `pc`.
The certified bound on the product of the triangles puts the ratio below one. -/
theorem pivotalCoefficient_total_mass_le (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hLadders : ∀ a : Ends, ∀ r : ℕ,
      criticalLadderMass false (List.replicate r none) a ≤ ENNReal.ofReal
        ((2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) ^ r)) :
    let q := 2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))
    (∑' nx : ℕ × Sites, pivotalCoefficient p nx.1 nx.2) ≤
      BCHSS.plainTriangle pc * ENNReal.ofReal (1 - q)⁻¹ := by
  dsimp only
  let q := 2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))
  have hq₀ : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num) classicalOpenTriangle_nonneg)
    (Real.sSup_nonneg (forall_mem_range.2 (cpow_nonneg_of_nonneg (tau_nonneg pc) 3)))
  have hq₁ : q < 1 := (mul_le_mul_of_nonneg_left Tprime_le_one_add_B
    (mul_nonneg (by norm_num) classicalOpenTriangle_nonneg)).trans_lt (hSmall.trans (by norm_num))
  rw [ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum (pivotalCoefficient_mass_le p hp hLadders)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hq₀ n)
    (summable_geometric_of_lt_one hq₀ hq₁), tsum_geometric_of_lt_one hq₀ hq₁]

/-- [PROVED] A finite common critical majorant gives absolute summability over orders
and sites of the signed coefficient terms for every parameter at or below `pc`. -/
theorem pivotalCoefficient_summable (p : unitInterval) (hp : (p : ℝ) ≤ pc)
    (hMajorant : (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞) :
    Summable (fun nx : ℕ × Sites => |(-1 : ℝ) ^ nx.1 * (pivotalCoefficient p nx.1 nx.2).toReal|) := by
  have h : (∑' nx : ℕ × Sites, pivotalCoefficient p nx.1 nx.2) < ∞ :=
    (ENNReal.tsum_le_tsum (fun nx : ℕ × Sites =>
      pivotalCoefficient_le_diagramMajorant p hp nx.1 nx.2)).trans_lt hMajorant
  simpa [abs_mul, abs_pow, abs_of_nonneg ENNReal.toReal_nonneg] using ENNReal.summable_toReal h.ne

end MSF10.ClassicalLace
