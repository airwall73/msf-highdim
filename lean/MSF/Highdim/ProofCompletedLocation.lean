import MSF.Highdim.ProofPrefixRadius
import MSF.Highdim.ProofLocal

/-! Size and location at completion, Lemma 28 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox)
open scoped BigOperators Classical

open private completedInHalfCube completionLocationBounds completionSize cubeRim
  heavyInteriorCount ordinaryPrimNext ordinaryPrimSites
  measurable_reflTransGen preContactRadius prefixFrontier weakExitLaw_isProbabilityMeasure
  from MSF.Highdim.StatementsB
open private completionCandidate completionStep_eq_some_iff cubeBonds ordinaryEligible
  ordinaryPrimNext_congr ordinaryPrimNext_exists ordinaryPrimSites_mono
  measurable_spreadOpened path_crosses rad_le_of_adj spreadAdj_reachable spreadLaw_probability
  spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private eligible_endpoints_in_box measurable_weakLabels ordinaryPrimSites_eq_weakPrimVisited
  ordinaryPrimSites_subset_box reachable_translate resampleLabels spreadAdj_translate spreadWeight_translate
  translateBond translateBond_injective translateLabels weakLabels weakLabels_map weakLabels_weight weakThreshold_edge
  from MSF.Highdim.ProofPropUpper
open private mem_weakPrimVisited_iff rad_triangle weakPrimEdge_minimizes from MSF.Highdim.ProofDyadicDensity
open private at_not_mem_priorSites at_succ_iff at_time_unique connection connection_congr
  connection_probability contact_of_open_step critical_twoPoint_le entersAt entersAt_prior_subset
  entersAt_visit measurable_connection priorSites prior_subset_visited rad_sub_rev visited_eq_insert_prior
  weakExit_real_inter weakWeight_eq_of_eqOn from MSF.Highdim.ProofExploration
open private eventCount heavy_count_integrable integral_filter_card integrable_filter_card
  heavyWinners_card measurable_prefixEntranceRecord measurable_prefixHeavy measurable_restrictedArm
  mem_heavyWinners one_arm_of_inputs
  prefixEntranceRecord prefixEntranceRecord_stable prefixHeavy prefixHeavy_card restrictedArm
  from MSF.Highdim.ProofClusterTests
open private measurableSet_radius radius_le_of_mem_prefix visited_card_of_visit
  from MSF.Highdim.ProofPrefixRadius
open private cube_mass from MSF.Highdim.ProofLocal
open private exists_point_cutoffs from MSF.Highdim.ProofPropPoint
open private shellCount from MSF.Highdim.Vocabulary

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure

variable {d R : ℕ} {D : Finset (Site d)}

private def testedEvent (o : D) (m : ℕ) (q : ℝ)
    (test : Set (Site d) → Site d → Set (WeakExitWgt R D)) : Set (WeakExitWgt R D) :=
  ⋃ z ∈ D, ⋃ P : ↥D.powerset,
    prefixEntranceRecord o m q z P.val ∩ test ((D : Set (Site d)) \ (P.val : Set (Site d))) z

/-- Entrance records use only bonds incident to earlier visits. The cluster test
uses the remaining interior bonds, so its probability is paid once per entrance
(lines 2517–2520 and 2535–2539). -/
private theorem testedEvent_probability_le (o : D) (m : ℕ) (q : ℝ)
    (test : Set (Site d) → Site d → Set (WeakExitWgt R D))
    (hMeas : ∀ A z, MeasurableSet (test A z))
    (hStable : ∀ {A z ω η},
      (∀ u ∈ A, ∀ v ∈ A, spreadAdj R u v →
        spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v) →
      ω ∈ test A z → η ∈ test A z)
    {a : ℝ} (ha : 0 ≤ a)
    (hBound : ∀ A ⊆ (D : Set (Site d)), ∀ z, (weakExitLaw R D).real (test A z) ≤ a) :
    (weakExitLaw R D).real (testedEvent o m q test) ≤
      a * (∫ ω, (1 + (heavyInteriorCount ω o m q : ℝ)) ∂weakExitLaw R D) := by
  let μ := weakExitLaw R D
  let E (z : Site d) (P : ↥D.powerset) := prefixEntranceRecord (R := R) o m q z P.val
  let A (P : ↥D.powerset) := (D : Set (Site d)) \ (P.val : Set (Site d))
  have hTest z : μ.real (⋃ P, E z P ∩ test (A P) z) ≤
      a * (μ.real {ω | z = o.val} + μ.real (prefixHeavy o m q z)) := by
    have hE P : MeasurableSet (E z P) := measurable_prefixEntranceRecord ..
    have hDis : Pairwise fun P P' => Disjoint (E z P) (E z P') := by
      intro P P' hne
      refine Set.disjoint_left.mpr ?_
      rintro ω ⟨i, _, hi, hEnter⟩ ⟨j, _, hj, hEnter'⟩
      rw [← at_time_unique (entersAt_visit hEnter) (entersAt_visit hEnter')] at hj
      exact hne (Subtype.ext (hi.symm.trans hj))
    have hSub : (⋃ P, E z P) ⊆ {ω | z = o.val} ∪ prefixHeavy o m q z := by
      intro ω hω
      obtain ⟨P, n, hn, _, he⟩ := mem_iUnion.mp hω
      cases n with
      | zero => exact Or.inl he
      | succ n =>
        obtain ⟨u, hu, hHeavy⟩ := he
        have hWin := (weakPrimEdge_minimizes hu).1
        exact Or.inr ⟨n, hn, u, hu, hHeavy.resolve_left (fun h => h (hWin.1 hWin.2.1))⟩
    have hEach P : μ.real (E z P ∩ test (A P) z) ≤ a * μ.real (E z P) := by
      rw [weakExit_real_inter (E := (cubeBonds R (A P))ᶜ) (F := cubeBonds R (A P))
        disjoint_compl_left (hE P) (hMeas ..)
        (fun _ _ h => prefixEntranceRecord_stable (Finset.mem_powerset.mp P.property) h)
        (fun _ _ h => hStable (fun u hu v hv ha => ?_)), mul_comm]
      · exact mul_le_mul_of_nonneg_right (hBound (A P) sdiff_subset z) measureReal_nonneg
      · refine weakWeight_eq_of_eqOn h hu.1 ha ?_
        intro x hx
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hu
        · exact hv
    calc
      _ ≤ ∑ P, μ.real (E z P ∩ test (A P) z) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ P, a * μ.real (E z P) := Finset.sum_le_sum fun P _ => hEach P
      _ = a * μ.real (⋃ P, E z P) := by
        rw [measureReal_iUnion_fintype hDis hE (fun _ => measure_ne_top μ _), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((measureReal_mono hSub (measure_ne_top μ _)).trans (measureReal_union_le _ _)) ha
  have hSeed : ∑ z ∈ D, μ.real {ω | z = o.val} = 1 := by
    have hProb (z : Site d) : μ.real {ω | z = o.val} = if z = o.val then 1 else 0 := by
      by_cases h : z = o.val <;> simp [h]
    simp [hProb, o.property]
  calc
    _ ≤ ∑ z ∈ D, μ.real (⋃ P, E z P ∩ test (A P) z) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ z ∈ D, a * (μ.real {ω | z = o.val} + μ.real (prefixHeavy o m q z)) :=
      Finset.sum_le_sum fun z _ => hTest z
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hSeed, ← integral_filter_card D _ (fun z _ =>
        measurable_prefixHeavy o m q z)]
      simp only [eventCount, prefixHeavy_card, integral_add (integrable_const _) (heavy_count_integrable o m q),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      rfl

private def massTest (q : ℝ) (k : ℕ) (A : Set (Site d)) (z : Site d) : Set (WeakExitWgt R D) :=
  {ω | k < eventCount D (connection A q z) ω}

private theorem measurable_massTest (q : ℝ) (k : ℕ) (A : Set (Site d)) (z : Site d) :
    MeasurableSet (massTest (R := R) (D := D) q k A z) := by
  classical
  have hCount : Measurable (fun ω : WeakExitWgt R D => D.filter fun y => ω ∈ connection A q z y) := by
    apply measurable_to_countable'
    intro S
    have hEq (ω : WeakExitWgt R D) : (D.filter fun y => ω ∈ connection A q z y) = S ↔
        ∀ y : Site d, (y ∈ D ∧ ω ∈ connection A q z y) ↔ y ∈ S := by
      simp only [Finset.ext_iff, Finset.mem_filter]
    exact (Measurable.forall fun y => ((measurable_const.and
      (measurableSet_setOfPred.mp (measurable_connection A q z y))).iff measurable_const)).setOf.congr
      (Set.ext hEq).symm
  exact ((measurable_of_countable (fun S : Finset (Site d) => k < S.card)).comp hCount).setOf

private theorem massTest_stable {q : ℝ} {k : ℕ} {A : Set (Site d)} {z : Site d} {ω η : WeakExitWgt R D}
    (hEq : ∀ u ∈ A, ∀ v ∈ A, spreadAdj R u v →
      spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v)
    (h : ω ∈ massTest q k A z) : η ∈ massTest q k A z :=
  h.trans_le (Finset.card_le_card (fun _ hy => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hy).1, connection_congr hEq (Finset.mem_filter.mp hy).2⟩))

/-- A critical cluster larger than `k` either has an arm of radius `k^(1/4)`
or contains more than `k` sites in the corresponding ball (lines 2520–2525). -/
private theorem critical_mass_tail (inputs : paperLemPercolationInputs) (mf : MeanField d R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : Finset (Site d)) (A : Set (Site d)), A ⊆ (D : Set (Site d)) →
      ∀ (z : Site d) (k : ℕ), 1 ≤ k →
        (weakExitLaw R D).real (massTest (spreadPc d R : ℝ) k A z) ≤ K / Real.sqrt k := by
  obtain ⟨c, _, B, hB, hArm⟩ := one_arm_of_inputs inputs mf
  obtain ⟨C, hC, hPoint⟩ := critical_twoPoint_le mf
  let J := C * shellCount d * 9
  have hShell : 0 ≤ shellCount d := by unfold shellCount; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨B + J, by positivity, fun D A hA z size hSize => ?_⟩
  let μ := weakExitLaw R D
  let q : ℝ := spreadPc d R
  let t := Real.sqrt (size : ℝ)
  let r := Real.sqrt t
  let F := finiteBox z ⌊r⌋₊
  let Y (ω : WeakExitWgt R D) := eventCount F (connection A q z) ω
  have hSizeReal : 1 ≤ (size : ℝ) := by exact_mod_cast hSize
  have ht : 1 ≤ t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hSizeReal
  have hr : 1 ≤ r := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
  have hrSq : r ^ 2 = t := Real.sq_sqrt (by positivity)
  have htSq : t ^ 2 = (size : ℝ) := Real.sq_sqrt (by positivity)
  have hCover : massTest q size A z ⊆ restrictedArm A q z r ∪ {ω | (size : ℝ) ≤ Y ω} := by
    intro ω hω
    by_cases hFar : ω ∈ restrictedArm A q z r
    · exact Or.inl hFar
    have hSub : (D.filter fun y => ω ∈ connection A q z y) ⊆
        F.filter fun y => ω ∈ connection A q z y := by
      intro y hy
      have hConn := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨(mem_finiteBox ..).mpr ?_, hConn⟩
      change rad (y - z) ≤ ⌊r⌋₊
      exact le_of_not_gt fun h => hFar ⟨y, ((Nat.floor_lt (by positivity)).mp h).le, hConn⟩
    refine Or.inr (show (size : ℝ) ≤ (Y ω : ℝ) from Nat.cast_le.mpr ?_)
    exact hω.le.trans (Finset.card_le_card hSub)
  have hE y (_ : y ∈ F) : MeasurableSet (connection (R := R) (D := D) A q z y) :=
    measurable_connection A q z y
  have hMean : (∫ ω, (Y ω : ℝ) ∂μ) ≤ J * t := by
    have hz : z ∈ box z ⌊r⌋₊ := by simp [box, rad]
    have hKernel := cube_mass (show 1 ≤ d from by have := mf.dim_gt_six; omega) hz (j := 2) (by norm_num)
    have hFloor := Nat.floor_le (show 0 ≤ r by positivity)
    have hRadius : 2 * (⌊r⌋₊ : ℝ) + 1 ≤ 3 * r := by linarith only [hFloor, hr]
    calc
      _ = ∑ y ∈ F, μ.real (connection A q z y) := integral_filter_card F _ hE
      _ ≤ C * ∑ y ∈ F, k 2 (y - z) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => (connection_probability hA q z y).trans_le (hPoint A z y)
      _ ≤ C * (shellCount d * (2 * (⌊r⌋₊ : ℝ) + 1) ^ (2 : ℕ)) := by
        have hKernel' : (∑ y ∈ F, k 2 (y - z)) ≤ shellCount d * (2 * (⌊r⌋₊ : ℝ) + 1) ^ (2 : ℕ) := by
          simpa only [F, Real.rpow_two] using hKernel
        exact mul_le_mul_of_nonneg_left hKernel' hC.le
      _ ≤ C * (shellCount d * (3 * r) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hRadius 2) hShell) hC.le
      _ = J * t := by rw [mul_pow, ← hrSq]; dsimp only [J]; ring
  have hMarkov : μ.real {ω | (size : ℝ) ≤ Y ω} ≤ J / t := by
    have htPos : 0 < t := by positivity
    apply (le_div_iff₀ htPos).mpr
    apply (mul_le_mul_iff_right₀ htPos).mp
    have h := mul_meas_ge_le_integral_of_nonneg
      (f := fun ω => (Y ω : ℝ)) (μ := μ) (ae_of_all _ fun _ => Nat.cast_nonneg _)
      (integrable_filter_card F _ hE) (size : ℝ)
    calc
      _ = (size : ℝ) * μ.real {ω | (size : ℝ) ≤ Y ω} := by rw [← htSq]; ring
      _ ≤ _ := h.trans (hMean.trans_eq (mul_comm J t))
  have hFar : μ.real (restrictedArm A q z r) ≤ B / t := by
    have h := hArm D A hA z 0 (2 * r) le_rfl
      (div_nonneg (spreadPc d R).property.1 (by norm_num)) (by linarith only [hr])
    have hInv : (2 * r) ^ (-2 : ℤ) ≤ t⁻¹ := by
      rw [zpow_neg, zpow_ofNat]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by
        rw [mul_pow, hrSq]; nlinarith only [ht])
    exact (by simpa only [sub_zero, mul_zero, Real.sqrt_zero, Real.exp_zero, mul_one,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h :
      μ.real (restrictedArm A q z r) ≤ B * (2 * r) ^ (-2 : ℤ)).trans
      (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hInv hB.le)
  calc
    _ ≤ _ := measureReal_mono hCover
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add hFar hMarkov)
    _ = _ := (add_div B J t).symm

private theorem interior_weight {ω : SpreadWgt d R} {u v : Site d}
    (hu : u ∈ D) (hv : v ∈ D) (ha : spreadAdj R u v) :
    spreadWeight (weakExitExtend (weakLabels D ω)) u v = spreadWeight ω u v := by
  rw [weakLabels_weight ω hu ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
  simp only [resampleLabels, weakThreshold_edge (D : Set (Site d)) hu ha,
    ite_eq_left (show v ∈ (D : Set (Site d)) from hv), Icc.convexComb_zero_one]

/-- The near-critical arm estimate (line 1802) also bounds the probability
of an arm in any remaining interior subdomain, as used at line 2536. -/
private theorem restricted_near_arm {h₀ c C : ℝ}
    (hArm : ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ c / Real.sqrt h →
      (spreadLaw d R).real {ω | ∃ y ∈ spreadCluster ω ((spreadPc d R : ℝ) + h) 0, m ≤ rad y}
        ≤ C * (m : ℝ) ^ (-2 : ℤ))
    {b : ℝ} (hb : 0 < b) (hb₀ : b ≤ h₀) {L : ℕ} (hL : 1 ≤ L) (hLc : (L : ℝ) ≤ c / Real.sqrt b)
    {A : Set (Site d)} (hA : A ⊆ (D : Set (Site d))) (z : Site d) :
    (weakExitLaw R D).real (restrictedArm A ((spreadPc d R : ℝ) + b) z L) ≤ C * (L : ℝ) ^ (-2 : ℤ) := by
  let q : ℝ := (spreadPc d R : ℝ) + b
  let E : Set (SpreadWgt d R) := {ω | ∃ y ∈ spreadCluster ω q 0, L ≤ rad y}
  have hE : MeasurableSet E := (Measurable.exists fun y =>
    (measurable_reflTransGen (measurable_spreadOpened q) 0 y).and measurable_const).setOf
  have hMap : (spreadLaw d R).map (translateLabels z) = spreadLaw d R :=
    Measure.map_infinitePi_infinitePi_of_inj (translateBond_injective z)
  have hTrans : Measurable (translateLabels (R := R) z) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (translateBond z e)
  rw [← weakLabels_map D, map_measureReal_apply (measurable_weakLabels D) (measurable_restrictedArm ..)]
  calc
    _ ≤ (spreadLaw d R).real (translateLabels z ⁻¹' E) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ω ⟨y, hy, hPath⟩
      refine ⟨y - z, ?_, Nat.cast_le.mp hy⟩
      have hLift := reachable_translate z
        (r₁ := spreadOpened (translateLabels z ω) q) (r₂ := spreadOpened ω q)
        (fun u v => by simp only [spreadOpened, spreadWeight_translate, spreadAdj_translate]) 0 (y - z)
      apply hLift.mpr
      rw [add_zero, show z + (y - z) = y by abel]
      refine Relation.ReflTransGen.mono (fun u v h => ⟨h.2.2.1, ?_⟩) z y hPath.2.2
      exact interior_weight (hA h.1) (hA h.2.1) h.2.2.1 ▸ h.2.2.2
    _ = (spreadLaw d R).real E := by rw [← map_measureReal_apply hTrans hE, hMap]
    _ ≤ _ := hArm b hb hb₀ L hL hLc

private theorem ordinary_step_exists (mf : MeanField d R) (ω : SpreadWgt d R) (o : Site d) (n : ℕ) :
    ∃ e, ordinaryPrimNext ω (ordinaryPrimSites ω {o} n) = some e := by
  let P := ordinaryPrimSites ω {o} n
  let i : Fin d := ⟨0, by have := mf.dim_gt_six; omega⟩
  let v : Site d := Pi.single i ((n * R + 1 : ℕ) : ℤ)
  have hOut : o + v ∉ P := by
    intro h
    have hr := (mem_finiteBox ..).mp (ordinaryPrimSites_subset_box ω o n h)
    change rad (o + v - o) ≤ n * R at hr
    rw [add_sub_cancel_left] at hr
    have hi := (WP2.ModelChecks.rad_le_iff _ _).mp hr i
    have hv : (v i).natAbs = n * R + 1 := by simp only [v, Pi.single_eq_same, Int.natAbs_natCast]
    change (v i).natAbs ≤ n * R at hi
    rw [hv] at hi
    omega
  have hRoot : o ∈ P := ordinaryPrimSites_mono ω {o} (Nat.zero_le n) (by simp [ordinaryPrimSites])
  have hPath : Relation.ReflTransGen (spreadAdj R) o (o + v) := by
    simpa only [add_zero] using (reachable_translate o
      (fun u w => (spreadAdj_translate (R := R) o u w).symm) 0 v).mp (spreadAdj_reachable mf.range_pos v)
  obtain ⟨x, hx, y, hy, hxy, _⟩ := path_crosses (A := (P : Set (Site d))) hPath hRoot hOut
  exact ordinaryPrimNext_exists ⟨(x, y), hx, hy, hxy⟩

/-- All comparisons up to the given visit are interior to the auxiliary cube
(lines 2511–2515). Coupling the label laws fixes those comparisons pointwise. -/
private theorem coupled_prefix (mf : MeanField d R) (ω : SpreadWgt d R) (o : D)
    {N r : ℕ} (hD : D = finiteBox o.val r) (hNR : N * R ≤ r) :
    (∀ j ≤ N, ordinaryPrimSites ω {o.val} j = weakPrimVisited (weakLabels D ω) o j) ∧
    (∀ j ≤ N, ∃ z ∈ D, weakPrimAt (weakLabels D ω) o j = some z) := by
  let η := weakLabels D ω
  have hBox : finiteBox o.val (N * R) ⊆ D := fun x hx =>
    hD.symm ▸ (mem_finiteBox ..).mpr ((mem_finiteBox ..).mp hx |>.trans hNR)
  have hInside j (hj : j ≤ N) : ordinaryPrimSites ω {o.val} j ⊆ D := fun x hx =>
    hBox ((mem_finiteBox ..).mpr ((mem_finiteBox ..).mp (ordinaryPrimSites_subset_box ω o.val j hx)
      |>.trans (Nat.mul_le_mul_right R hj)))
  have hLabels j (hj : j < N) e (he : ordinaryEligible R (ordinaryPrimSites ω {o.val} j) e) :
      spreadWeight ω e.1 e.2 = spreadWeight (weakExitExtend η) e.1 e.2 := by
    obtain ⟨hu, hv⟩ := eligible_endpoints_in_box hj he
    exact (interior_weight (hBox hu) (hBox hv) he.2.2).symm
  have hSites j (hj : j ≤ N) : ordinaryPrimSites ω {o.val} j = weakPrimVisited η o j :=
    ordinaryPrimSites_eq_weakPrimVisited (fun i hi => hInside i (hi.le.trans hj))
      (fun i hi => hLabels i (hi.trans_le hj))
  refine ⟨hSites, fun j hj => ?_⟩
  cases j with
  | zero => exact ⟨o.val, o.property, rfl⟩
  | succ j =>
    have hStep : ordinaryPrimNext ω (ordinaryPrimSites ω {o.val} j) = weakPrimEdge η o j := by
      unfold weakPrimEdge
      rw [← hSites j (by omega), ordinaryPrimNext_congr (hLabels j (by omega))]
      simp only [ordinaryPrimNext, weakPrimNext, hInside j (by omega), true_and]
    obtain ⟨e, he⟩ := ordinary_step_exists mf ω o.val j
    have hAt : weakPrimAt η o (j + 1) = some e.2 := by
      simp only [weakPrimAt, ← hStep, he, Option.map_some]
    exact ⟨e.2, hInside (j + 1) hj (hSites (j + 1) hj ▸
      (mem_weakPrimVisited_iff η o e.2 (j + 1)).mpr ⟨j + 1, le_rfl, hAt⟩), hAt⟩

private theorem entrance_closes_prior {ω : WeakExitWgt R D} {o : D} {q : ℝ} {z : Site d} {i : ℕ}
    (hEnter : entersAt ω o q (D : Set (Site d)) z i) :
    ∀ u ∈ priorSites ω o i, ∀ v ∉ priorSites ω o i,
      ¬ spreadOpened (weakExitExtend ω) q u v := by
  cases i with
  | zero => simp [priorSites]
  | succ i =>
    obtain ⟨x, hx, hHeavy⟩ := hEnter
    have hWin := weakPrimEdge_minimizes hx
    have hq := hHeavy.resolve_left (fun hxOut => hxOut (hWin.1.1 hWin.1.2.1))
    exact fun u hu v hv hOpen => hq.not_ge ((hWin.2 u v hu hv hOpen.1).trans hOpen.2)

private theorem entered_cluster_contains {ω : WeakExitWgt R D} {o : D} {q : ℝ} {z : Site d} {i T : ℕ}
    (hEnter : entersAt ω o q (D : Set (Site d)) z i) (hz : z ∈ D) (hi : i ≤ T)
    (hVisits : ∀ j ≤ T, ∃ y ∈ D, weakPrimAt ω o j = some y)
    (hLight : ∀ j, i ≤ j → j < T → ∀ e, weakPrimEdge ω o j = some e →
      spreadWeight (weakExitExtend ω) e.1 e.2 ≤ q) :
    ∀ y ∈ weakPrimVisited ω o T, y ∉ priorSites ω o i →
      ω ∈ connection ((D : Set (Site d)) \ (priorSites ω o i : Set (Site d))) q z y := by
  have hzA : z ∈ (D : Set (Site d)) \ (priorSites ω o i : Set (Site d)) :=
    ⟨hz, at_not_mem_priorSites (entersAt_visit hEnter)⟩
  induction T, hi using Nat.le_induction with
  | base =>
    intro y hy hOut
    rw [visited_eq_insert_prior (entersAt_visit hEnter)] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨hzA, hzA, .refl⟩
    · exact (hOut hy).elim
  | succ j hij ih =>
    obtain ⟨v, hv, hAt⟩ := hVisits (j + 1) le_rfl
    obtain ⟨u, hEdge⟩ := at_succ_iff.mp hAt
    have hWin := (weakPrimEdge_minimizes hEdge).1
    have hOpen : spreadOpened (weakExitExtend ω) q u v :=
      ⟨hWin.2.2.2, hLight j hij (Nat.lt_succ_self j) _ hEdge⟩
    have hvOut : v ∉ priorSites ω o i := fun h => hWin.2.2.1 (prior_subset_visited ω o hij h)
    have huOut : u ∉ priorSites ω o i := fun h => entrance_closes_prior hEnter u h v hvOut hOpen
    have hOld := ih (fun l hl => hVisits l (hl.trans (Nat.le_succ j)))
      (fun l hl hlt => hLight l hl (hlt.trans (Nat.lt_succ_self j)))
    intro y hy hOut
    rw [visited_eq_insert_prior hAt] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · obtain ⟨_, huA, hPath⟩ := hOld u hWin.2.1 huOut
      exact ⟨hzA, ⟨hv, hvOut⟩, hPath.tail ⟨huA, ⟨hv, hvOut⟩, hOpen⟩⟩
    · exact hOld y hy hOut

private theorem mem_testedEvent {ω : WeakExitWgt R D} {o : D} {m i : ℕ} {q : ℝ} {z : Site d}
    {test : Set (Site d) → Site d → Set (WeakExitWgt R D)}
    (hi : i < m) (hz : z ∈ D) (hEnter : entersAt ω o q (D : Set (Site d)) z i)
    (hTest : ω ∈ test ((D : Set (Site d)) \ (priorSites ω o i : Set (Site d))) z) :
    ω ∈ testedEvent o m q test := by
  let P : ↥D.powerset := ⟨priorSites ω o i, Finset.mem_powerset.mpr (entersAt_prior_subset hEnter)⟩
  exact mem_iUnion₂.mpr ⟨z, hz, mem_iUnion.mpr ⟨P, ⟨i, hi, rfl, hEnter⟩, hTest⟩⟩

/-- Without a closed frontier in the visit interval, the last cluster entered
by visit `m` contains all visits from `m` through `T + 1` (lines 2526–2528). -/
private theorem heavy_step_of_no_massTest {ω : WeakExitWgt R D} {o : D} {m T : ℕ} {q : ℝ}
    (hm : 1 ≤ m) (hmT : m ≤ T + 1) (hVisits : ∀ j ≤ T, ∃ z ∈ D, weakPrimAt ω o j = some z)
    (hGood : ω ∉ testedEvent o m q (massTest q (T + 1 - m))) :
    ∃ j < T, m ≤ j + 1 ∧ ∃ e, weakPrimEdge ω o j = some e ∧
      q < spreadWeight (weakExitExtend ω) e.1 e.2 := by
  by_contra hNoHeavy
  let enters (i : ℕ) := ∃ z ∈ D, entersAt ω o q (D : Set (Site d)) z i
  let i := Nat.findGreatest enters (m - 1)
  have hi : i ≤ m - 1 := Nat.findGreatest_le _
  have hiT : i ≤ T := by omega
  obtain ⟨z, hz, hEnter⟩ : enters i := Nat.findGreatest_spec (Nat.zero_le _) ⟨o.val, o.property, rfl⟩
  have hLight j (hij : i ≤ j) (hjT : j < T) e (he : weakPrimEdge ω o j = some e) :
      spreadWeight (weakExitExtend ω) e.1 e.2 ≤ q := by
    apply le_of_not_gt
    intro hHeavy
    by_cases hj : m ≤ j + 1
    · exact hNoHeavy ⟨j, hjT, hj, e, he, hHeavy⟩
    · obtain ⟨y, hy, hAt⟩ := hVisits (j + 1) (by omega)
      have hyEq : e.2 = y := Option.some.inj ((by simpa only [weakPrimAt, he, Option.map_some] using hAt) :
        some e.2 = some y)
      have hLater : enters (j + 1) := ⟨y, hy, e.1, by simpa only [← hyEq, Prod.mk.eta] using he,
        Or.inr (hyEq ▸ hHeavy)⟩
      have hTooLate : j + 1 ≤ i := Nat.le_findGreatest (by omega) hLater
      omega
  have hSub : weakPrimVisited ω o T \ priorSites ω o i ⊆
      D.filter (fun y => ω ∈ connection ((D : Set (Site d)) \ (priorSites ω o i : Set (Site d))) q z y) := by
    intro y hy
    obtain ⟨hy, hOut⟩ := Finset.mem_sdiff.mp hy
    have hConn := entered_cluster_contains hEnter hz hiT hVisits hLight y hy hOut
    exact Finset.mem_filter.mpr ⟨hConn.2.1.1, hConn⟩
  obtain ⟨y, _, hAt⟩ := hVisits T le_rfl
  have hPriorCard (l : ℕ) (hl : l ≤ T) : (priorSites ω o l).card = l := by
    cases l with
    | zero => rfl
    | succ j =>
      obtain ⟨x, _, hAtX⟩ := hVisits j (by omega)
      exact visited_card_of_visit hAtX
  have hCard : (weakPrimVisited ω o T \ priorSites ω o i).card = T + 1 - i := by
    rw [Finset.card_sdiff_of_subset (prior_subset_visited ω o hiT), visited_card_of_visit hAt, hPriorCard i hiT]
  apply hGood (mem_testedEvent (by omega) hz hEnter ?_)
  exact (show T + 1 - m < T + 1 - i by omega).trans_le (hCard ▸ Finset.card_le_card hSub)

/-- The first contact with the exterior cluster starts an entrance test. Its
path to the boundary stays among sites unvisited at that entrance (lines 2531–2537). -/
private theorem first_contact_has_arm {ω : WeakExitWgt R D} {o : D} {m L r : ℕ} {b : ℝ}
    (hD : D = finiteBox o.val r)
    (hDepth : ∀ j < m, ∀ z, weakPrimAt ω o j = some z → rad (z - o.val) + L + R ≤ r)
    (hHit : ∃ j < m, ∃ z ∈ D, weakPrimAt ω o j = some z ∧ z ∈ S_b ω b) :
    ω ∈ testedEvent o m ((spreadPc d R : ℝ) + b)
      (fun A z => restrictedArm A ((spreadPc d R : ℝ) + b) z L) := by
  let q := (spreadPc d R : ℝ) + b
  let j := Nat.find hHit
  obtain ⟨hj, z, hz, hAt, hContact⟩ := Nat.find_spec hHit
  change weakPrimAt ω o j = some z at hAt
  let A := (D : Set (Site d)) \ (priorSites ω o j : Set (Site d))
  have hPrior (x : Site d) (hx : x ∈ priorSites ω o j) : x ∉ S_b ω b := by
    intro hXContact
    obtain ⟨i, hi, hxAt⟩ : ∃ i < j, weakPrimAt ω o i = some x := by
      revert hx
      cases hJ : j with
      | zero => simp [priorSites]
      | succ l =>
        intro hx
        obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o x l).mp hx
        exact ⟨i, Nat.lt_succ_of_le hi, hAt⟩
    have hie := hi.trans hj
    have hxD : x ∈ D := hD.symm ▸ (mem_finiteBox ..).mpr (by
      show rad (x - o.val) ≤ r
      have := hDepth i hie x hxAt
      omega)
    exact Nat.find_min hHit hi ⟨hie, x, hxD, hxAt, hXContact⟩
  have hEnter : entersAt ω o q (D : Set (Site d)) z j := by
    cases hJ : j with
    | zero => rw [hJ] at hAt; exact (Option.some.inj hAt).symm
    | succ l =>
      rw [hJ] at hAt
      obtain ⟨u, hu⟩ := at_succ_iff.mp hAt
      have hWin := (weakPrimEdge_minimizes hu).1
      exact ⟨u, hu, Or.inr (lt_of_not_ge fun h => hPrior u (hJ.symm ▸ hWin.2.1)
        (contact_of_open_step (hWin.1 hWin.2.1) ⟨hWin.2.2.2, h⟩ hContact))⟩
  refine mem_testedEvent hj hz hEnter ?_
  obtain ⟨_, y, hy, hPath⟩ := hContact.resolve_left (fun h => h hz)
  have hReach : z ∈ S_b ω b ∧ Relation.ReflTransGen
      (fun u v => u ∈ A ∧ spreadOpened (weakExitExtend ω) q u v) z y := by
    refine hPath.head_induction_on ⟨Or.inl hy, .refl⟩ ?_
    intro u v he _ ih
    have hu := contact_of_open_step he.1 he.2 ih.1
    exact ⟨hu, ih.2.head ⟨⟨he.1, fun h => hPrior u h hu⟩, he.2⟩⟩
  obtain ⟨u, _, v, hv, hu, hToU⟩ := path_crosses (A := (D : Set (Site d))) hReach.2 hz hy
  have hConn : ∀ {x}, Relation.ReflTransGen
      (fun u v => u ∈ A ∧ spreadOpened (weakExitExtend ω) q u v) x u →
      ω ∈ connection A q x u := by
    intro x hx
    refine hx.head_induction_on ⟨hu.1, hu.1, .refl⟩ ?_
    intro a w he _ ih
    exact ⟨he.1, ih.2.1, ih.2.2.head ⟨he.1, ih.1, he.2⟩⟩
  have hvFar : r < rad (v - o.val) := by
    apply lt_of_not_ge
    intro h
    exact hv (hD.symm ▸ (mem_finiteBox ..).mpr h)
  have hStepDist : rad (v - u) ≤ R := by rw [rad_sub_rev]; exact rad_le_of_adj hu.2.1
  have hDist := rad_triangle v u o.val
  have hDist' := rad_triangle u z o.val
  have hDeep : (rad (z - o.val) : ℝ) + L + R ≤ r := by exact_mod_cast hDepth j hj z hAt
  have hFar' : (r : ℝ) < rad (v - o.val) := by exact_mod_cast hvFar
  have hStep' : (rad (v - u) : ℝ) ≤ R := by exact_mod_cast hStepDist
  exact ⟨u, by linarith only [hDeep, hFar', hStep', hDist, hDist'], hConn hToU⟩

private theorem halfCube_subset_safe (o : Site d) {ℓ : ℝ} (hℓ : 2 * (R : ℝ) ≤ ℓ) :
    box o ⌊ℓ / 2⌋₊ ⊆ box o ⌊ℓ⌋₊ \ cubeRim R (box o ⌊ℓ⌋₊) := by
  intro u hu
  have hℓ₀ : 0 ≤ ℓ := (show 0 ≤ 2 * (R : ℝ) by positivity).trans hℓ
  have hRad : (rad (u - o) : ℝ) ≤ ℓ / 2 :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (div_nonneg hℓ₀ (by norm_num)))
  refine ⟨Nat.le_floor (by linarith only [hRad, hℓ, Nat.cast_nonneg (α := ℝ) R]), ?_⟩
  rintro ⟨_, v, hv, ha⟩
  have hDist : (rad (v - u) : ℝ) ≤ R := by
    rw [rad_sub_rev]
    exact Nat.cast_le.mpr (rad_le_of_adj ha)
  exact hv (Nat.le_floor (by linarith only [rad_triangle v u o, hDist, hRad, hℓ]))

/-- A heavy winner gives a valid stopping candidate. The first candidate has
the same size constraints and its visited set is a subset of the localized prefix. -/
private theorem completion_of_heavy_step {ω : SpreadWgt d R} {o : D} {ℓ : ℝ} {m lambdaP r : ℕ}
    (hD : D = finiteBox o.val r) (hSize : (lambdaP * m) * R ≤ r) (hℓ : 2 * (R : ℝ) ≤ ℓ)
    (hSites : ∀ j ≤ lambdaP * m, ordinaryPrimSites ω {o.val} j = weakPrimVisited (weakLabels D ω) o j)
    (hVisits : ∀ j ≤ lambdaP * m, ∃ z ∈ D, weakPrimAt (weakLabels D ω) o j = some z)
    (hLoc : (ordinaryPrimSites ω {o.val} (lambdaP * m - 1) : Set (Site d)) ⊆ box o.val ⌊ℓ / 2⌋₊)
    {j : ℕ} (hj : j < lambdaP * m - 1) (hmj : m ≤ j + 1)
    {e : Site d × Site d} (he : weakPrimEdge (weakLabels D ω) o j = some e)
    (hHeavy : (spreadPc d R : ℝ) < spreadWeight (weakExitExtend (weakLabels D ω)) e.1 e.2) :
    ∃ n, completedInHalfCube ω o.val ℓ m lambdaP n := by
  have hHalf n (hn : n + 1 ≤ lambdaP * m) :
      (ordinaryPrimSites ω {o.val} n : Set (Site d)) ⊆ box o.val ⌊ℓ / 2⌋₊ :=
    fun x hx => hLoc (ordinaryPrimSites_mono ω {o.val} (by omega) hx)
  have hClosed : ∀ a, prefixFrontier a (ordinaryPrimSites ω {o.val} j) → spreadPc d R < ω a := by
    rintro a ⟨⟨u, hu, huP⟩, v, hv, hvP⟩
    have hne : u ≠ v := fun h => hvP (h ▸ huP)
    have hPair := (Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩
    have ha : spreadAdj R u v := by
      simpa only [hPair, SimpleGraph.mem_edgeSet, spreadGraph] using a.property
    have haEq : (⟨s(u, v), ha⟩ : SpreadBond d R) = a := Subtype.ext hPair.symm
    obtain ⟨huBox, hvBox⟩ := eligible_endpoints_in_box (show j < lambdaP * m by omega)
      (e := (u, v)) (ω := ω) ⟨huP, hvP, ha⟩
    have hBox : finiteBox o.val (lambdaP * m * R) ⊆ D := fun x hx =>
      hD.symm ▸ (mem_finiteBox ..).mpr ((mem_finiteBox ..).mp hx |>.trans hSize)
    have hMin := (weakPrimEdge_minimizes he).2 u v
      (hSites j (by omega) ▸ huP) (hSites j (by omega) ▸ hvP) ha
    rw [interior_weight (hBox huBox) (hBox hvBox) ha, spreadWeight_eq_label _ ha, haEq] at hMin
    exact hHeavy.trans_le hMin
  have hCand : ∃ n, completionCandidate ω o.val ℓ m lambdaP n :=
    ⟨j, hmj, by omega, (hHalf j (by omega)).trans (halfCube_subset_safe o.val hℓ), hClosed⟩
  let n := Nat.find hCand
  have hn := Nat.find_spec hCand
  obtain ⟨z, _, hz⟩ := hVisits n (by have := hn.2.1; omega)
  refine ⟨n, (completionStep_eq_some_iff ω o.val ℓ m lambdaP n).mpr
    ⟨hn, fun k hk => Nat.find_min hCand hk⟩, hHalf n hn.2.1, ?_⟩
  rw [hSites n (by have := hn.2.1; omega), visited_card_of_visit hz]
  exact ⟨hn.1, hn.2.1⟩

private theorem measurable_testedEvent (o : D) (m : ℕ) (q : ℝ)
    (test : Set (Site d) → Site d → Set (WeakExitWgt R D))
    (hMeas : ∀ A z, MeasurableSet (test A z)) : MeasurableSet (testedEvent o m q test) :=
  MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun P =>
    (measurable_prefixEntranceRecord o m q z P.val).inter (hMeas _ z)

private theorem restrictedArm_stable {q r : ℝ} {A : Set (Site d)} {z : Site d} {ω η : WeakExitWgt R D}
    (hEq : ∀ u ∈ A, ∀ v ∈ A, spreadAdj R u v →
      spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v) :
    ω ∈ restrictedArm A q z r → η ∈ restrictedArm A q z r :=
  fun ⟨y, hy, hPath⟩ => ⟨y, hy, connection_congr hEq hPath⟩

/-- Transfer the three error events from the auxiliary weak-exit law to the
ordinary law, then stop at the first successful candidate (lines 2545–2548). -/
private theorem completion_probability_of_tails (mf : MeanField d R) (o : Site d)
    {ℓ b : ℝ} {m lambdaP L : ℕ} (hm : 1 ≤ m) (hmM : m ≤ lambdaP * m) (hℓ : 2 * (R : ℝ) ≤ ℓ)
    (hMass : ∀ (D : Finset (Site d)) (o : D), (weakExitLaw R D).real
      (testedEvent o m (spreadPc d R : ℝ) (massTest (spreadPc d R : ℝ) (lambdaP * m - m))) ≤ 1 / 16)
    (hArm : ∀ (D : Finset (Site d)) (o : D), (weakExitLaw R D).real
      (testedEvent o (lambdaP * m) ((spreadPc d R : ℝ) + b)
        (fun A z => restrictedArm A ((spreadPc d R : ℝ) + b) z L)) ≤ 1 / 16)
    (hRadius : ∀ (D : Finset (Site d)) (o : D),
      (weakExitLaw R D).real {ω | ℓ / 2 ≤ (preContactRadius ω o b : ℝ)} ≤ 1 / 16) :
    (3 / 4 : ℝ) ≤ (spreadLaw d R).real {ω | ∃ n, completedInHalfCube ω o ℓ m lambdaP n} := by
  let M := lambdaP * m
  -- Every possible entrance has room for the arm test and one exit bond.
  let r := M * R + L + R
  let D := finiteBox o r
  let oD : D := ⟨o, (mem_finiteBox ..).mpr (by simp [box, rad])⟩
  let f := weakLabels (R := R) D
  let μ := spreadLaw d R
  let massBad := testedEvent (R := R) oD m (spreadPc d R : ℝ) (massTest (spreadPc d R : ℝ) (M - m))
  let armBad := testedEvent (R := R) oD M ((spreadPc d R : ℝ) + b)
    (fun A z => restrictedArm A ((spreadPc d R : ℝ) + b) z L)
  let radiusBad : Set (WeakExitWgt R D) := {ω | ℓ / 2 ≤ (preContactRadius ω oD b : ℝ)}
  let good : Set (SpreadWgt d R) := {ω | ∃ n, completedInHalfCube ω o ℓ m lambdaP n}
  have hPull (E : Set (WeakExitWgt R D)) (hE : MeasurableSet E) :
      μ.real (f ⁻¹' E) = (weakExitLaw R D).real E := by
    rw [← map_measureReal_apply (measurable_weakLabels D) hE, weakLabels_map]
  have hMass' : μ.real (f ⁻¹' massBad) ≤ 1 / 16 :=
    (hPull _ (measurable_testedEvent oD m _ _ (fun A z => measurable_massTest _ _ A z))).trans_le (hMass D oD)
  have hArm' : μ.real (f ⁻¹' armBad) ≤ 1 / 16 :=
    (hPull _ (measurable_testedEvent oD M _ _ (fun A z => measurable_restrictedArm A _ z _))).trans_le (hArm D oD)
  have hRadius' : μ.real (f ⁻¹' radiusBad) ≤ 1 / 16 :=
    (hPull _ (measurableSet_radius oD b (ℓ / 2))).trans_le (hRadius D oD)
  have hCover : (Set.univ : Set (SpreadWgt d R)) ⊆
      good ∪ (f ⁻¹' massBad ∪ (f ⁻¹' armBad ∪ f ⁻¹' radiusBad)) := by
    intro ω _
    by_cases hMassMem : f ω ∈ massBad
    · exact Or.inr (Or.inl hMassMem)
    by_cases hArmMem : f ω ∈ armBad
    · exact Or.inr (Or.inr (Or.inl hArmMem))
    by_cases hRadiusMem : f ω ∈ radiusBad
    · exact Or.inr (Or.inr (Or.inr hRadiusMem))
    have hM : 1 ≤ M := hm.trans hmM
    have hMR : M * R ≤ r := by dsimp [r]; omega
    obtain ⟨hSites, hVisits⟩ := coupled_prefix mf ω oD rfl hMR
    have hDepth j (hj : j < M) z (hAt : weakPrimAt (f ω) oD j = some z) :
        rad (z - oD.val) + L + R ≤ r := by
      have hz := (mem_weakPrimVisited_iff (f ω) oD z j).mpr ⟨j, le_rfl, hAt⟩
      have hRad : rad (z - oD.val) ≤ j * R :=
        (mem_finiteBox ..).mp (ordinaryPrimSites_subset_box ω oD.val j (hSites j hj.le ▸ hz))
      exact Nat.add_le_add_right (Nat.add_le_add_right (hRad.trans (Nat.mul_le_mul_right R hj.le)) _) _
    have hAvoid j (hj : j < M) z (hAt : weakPrimAt (f ω) oD j = some z) : z ∉ S_b (f ω) b := by
      obtain ⟨x, hx, hAtX⟩ := hVisits j hj.le
      intro hContact
      exact hArmMem (first_contact_has_arm rfl hDepth
        ⟨j, hj, z, Option.some.inj (hAtX.symm.trans hAt) ▸ hx, hAt, hContact⟩)
    have hLoc : (ordinaryPrimSites ω {o} (M - 1) : Set (Site d)) ⊆ box o ⌊ℓ / 2⌋₊ := by
      intro x hx
      have hx' := (hSites (M - 1) (by omega)) ▸ hx
      obtain ⟨j, hj, hAt⟩ := (mem_weakPrimVisited_iff (f ω) oD x (M - 1)).mp hx'
      have hPrefix : x ∈ V_b (f ω) oD b := ⟨j, hAt, fun i hi => hAvoid i (by omega)⟩
      have hRad : (preContactRadius (f ω) oD b : ℝ) < ℓ / 2 := lt_of_not_ge hRadiusMem
      exact Nat.le_floor ((radius_le_of_mem_prefix hPrefix).trans hRad.le)
    have hMassMem' : f ω ∉ testedEvent oD m (spreadPc d R : ℝ)
        (massTest (spreadPc d R : ℝ) (M - 1 + 1 - m)) := by
      simpa only [Nat.sub_add_cancel hM] using hMassMem
    obtain ⟨j, hj, hmj, e, he, hHeavy⟩ := heavy_step_of_no_massTest hm (by omega)
      (fun i hi => hVisits i (by omega)) hMassMem'
    exact Or.inl (completion_of_heavy_step rfl hMR hℓ hSites hVisits hLoc hj hmj he hHeavy)
  have hTotal := (measureReal_mono (μ := μ) hCover (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hTotal
  have hBad := (measureReal_union_le (μ := μ) (f ⁻¹' massBad) _).trans
    (add_le_add hMass' ((measureReal_union_le (μ := μ) (f ⁻¹' armBad) (f ⁻¹' radiusBad)).trans
      (add_le_add hArm' hRadius')))
  change (3 / 4 : ℝ) ≤ μ.real good
  linarith only [hTotal, hBad]

private theorem heavy_count_antitone (o : D) (m : ℕ) {q p : ℝ} (hqp : q ≤ p) :
    (∫ ω, (1 + (heavyInteriorCount ω o m p : ℝ)) ∂weakExitLaw R D) ≤
      ∫ ω, (1 + (heavyInteriorCount ω o m q : ℝ)) ∂weakExitLaw R D := by
  refine integral_mono ((integrable_const _).add (heavy_count_integrable o m p))
    ((integrable_const _).add (heavy_count_integrable o m q)) (fun ω => ?_)
  refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
  rw [← heavyWinners_card, ← heavyWinners_card]
  apply Finset.card_le_card
  intro e he
  obtain ⟨he, hw⟩ := mem_heavyWinners.mp he
  exact mem_heavyWinners.mpr ⟨he, hqp.trans_lt hw⟩

private theorem inverse_square_of_arm_radius {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hT : 2 ≤ c / Real.sqrt b) :
    (1 ≤ ⌊c / Real.sqrt b⌋₊) ∧
      ((⌊c / Real.sqrt b⌋₊ : ℕ) : ℝ) ^ (-2 : ℤ) ≤ (4 / c ^ (2 : ℕ)) * b := by
  let t := c / Real.sqrt b
  have hHalf : t / 2 ≤ (⌊t⌋₊ : ℝ) := by linarith only [hT, Nat.sub_one_lt_floor t]
  have hL : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith only [hT])
  refine ⟨hL, ?_⟩
  change (⌊t⌋₊ : ℝ) ^ (-2 : ℤ) ≤ _
  have ht : 0 < t / 2 := by dsimp [t]; positivity
  rw [zpow_neg, zpow_ofNat]
  calc
    _ ≤ ((t / 2) ^ (2 : ℕ))⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_left₀ ht.le hHalf 2)
    _ = _ := by
      dsimp only [t]
      rw [div_div, div_pow, mul_pow, Real.sq_sqrt hb.le, inv_div]
      ring

/-- Lemma 28 (lines 2504–2548). Lemma 7 (lines 450–468) supplies the critical
arm bound. The Lean interface of Proposition 22 (lines 2089–2096) supplies
the volume moments and the local tests, including the arm bound of line 1802.
These yield the cluster count of Lemma 24 and the radius tail of Proposition 25. -/
theorem completedLocation_proved (inputs : paperLemPercolationInputs)
    (moments : paperPropExactMoment) : paperLemCompletedLocation := by
  intro d R mf
  let pc : ℝ := spreadPc d R
  let tests := clusterTests_of_inputs inputs moments
  obtain ⟨_, _, C, hC, hCount⟩ := (tests d R mf).1
  have count_le (D : Finset (Site d)) (o : D) (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq : pc ≤ q) :
      (∫ ω, (1 + (heavyInteriorCount ω o n q : ℝ)) ∂weakExitLaw R D) ≤ C * Real.sqrt n := by
    refine (heavy_count_antitone o n hq).trans ?_
    simpa only [sub_zero, zero_mul, add_zero] using
      (hCount D o n hn 0 le_rfl (div_nonneg (spreadPc d R).property.1 (by norm_num))).1
  obtain ⟨K, hK, hCriticalMass⟩ := critical_mass_tail inputs mf
  obtain ⟨p : ℕ, hpLarge⟩ := exists_nat_gt ((16 * K * C) ^ (2 : ℕ) + 1)
  have hp : 1 ≤ p := by
    exact_mod_cast (show (1 : ℝ) ≤ p by linarith only [hpLarge, sq_nonneg (16 * K * C)])
  have hpPos : 0 < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  let lambdaP := p + 1
  have hLambda : 1 ≤ lambdaP := Nat.succ_pos p
  have hLambdaPos : 0 < (lambdaP : ℝ) := Nat.cast_pos.mpr hLambda
  have hMassSmall : K * C / Real.sqrt (p : ℝ) ≤ 1 / 16 := by
    have hSqrt : 16 * K * C ≤ Real.sqrt (p : ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hpLarge])
    exact (div_le_iff₀ (Real.sqrt_pos.2 hpPos)).mpr (by linarith only [hSqrt])
  obtain ⟨armMax, ⟨cut⟩⟩ := exists_point_cutoffs (c_cube := 1) (A := 1) mf moments zero_lt_one zero_lt_one
  obtain ⟨h₀, hh₀, _, c, hc, hLocal, _, _⟩ := moments d R mf cut.b_max cut.b_max_bounds
  obtain ⟨CArm, hCArm, hLocal⟩ := hLocal
  obtain ⟨C_H, hC_H, hTail⟩ := prefixRadius_of_inputs inputs tests moments d R mf
    armMax 1 1 cut 1 zero_lt_one
  let A := 32 * C_H + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let CNear := CArm * (4 / c ^ (2 : ℕ))
  have hCNear : 0 < CNear := by dsimp [CNear]; positivity
  let η := (16 * (CNear * C * A ^ (2 : ℕ) + 1))⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  let ε := η ^ (2 : ℕ) / (lambdaP : ℝ)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let bMax := min cut.b_star h₀
  have hbMax : 0 < bMax := lt_min cut.ordered.1 hh₀
  let ℓ₀ := max 1 (max (2 * (R : ℝ)) (max (A / Real.sqrt bMax) (max (2 * A / c) ε⁻¹)))
  refine ⟨lambdaP, hLambda, ε, hε, ℓ₀, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro ℓ hℓ o
  obtain ⟨hℓOne, hℓR, hℓB, hℓArm, hℓE⟩ :
      1 ≤ ℓ ∧ 2 * (R : ℝ) ≤ ℓ ∧ A / Real.sqrt bMax ≤ ℓ ∧ 2 * A / c ≤ ℓ ∧ ε⁻¹ ≤ ℓ := by
    simpa only [ℓ₀, max_le_iff] using hℓ
  have hℓPos : 0 < ℓ := zero_lt_one.trans_le hℓOne
  let b := (A / ℓ) ^ (2 : ℕ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbSqrt : Real.sqrt b = A / ℓ := Real.sqrt_sq (div_nonneg hA.le hℓPos.le)
  have hbBound : b ≤ bMax := by
    have h := (div_le_iff₀ (Real.sqrt_pos.2 hbMax)).mp hℓB
    have hRatio : A / ℓ ≤ Real.sqrt bMax := (div_le_iff₀ hℓPos).mpr (by rwa [mul_comm])
    exact (pow_le_pow_left₀ (div_nonneg hA.le hℓPos.le) hRatio 2).trans_eq (Real.sq_sqrt hbMax.le)
  have hArmRadius : 2 ≤ c / Real.sqrt b := by
    have h := (div_le_iff₀ hc).mp hℓArm
    apply (le_div_iff₀ (Real.sqrt_pos.2 hb)).mpr
    rw [hbSqrt, ← mul_div_assoc]
    exact (div_le_iff₀ hℓPos).mpr (by simpa only [mul_comm (2 : ℝ) A, mul_comm ℓ c] using h)
  let L := ⌊c / Real.sqrt b⌋₊
  obtain ⟨hL, hLFactor⟩ := inverse_square_of_arm_radius hc hb hArmRadius
  let m := completionSize ε ℓ
  let M := lambdaP * m
  have hm : 1 ≤ m := Nat.le_floor (by
    rw [Nat.cast_one]
    calc
      (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * ℓ := mul_le_mul_of_nonneg_left hℓE hε.le
      _ ≤ ε * ℓ ^ (4 : ℕ) := mul_le_mul_of_nonneg_left (le_self_pow₀ hℓOne (by decide)) hε.le)
  have hmM : m ≤ M := by simpa only [one_mul] using Nat.mul_le_mul_right m hLambda
  have hM : 1 ≤ M := hm.trans hmM
  have hMomentScale : b * Real.sqrt (M : ℝ) ≤ A ^ (2 : ℕ) * η := by
    have hProduct : (M : ℝ) ≤ (η * ℓ ^ (2 : ℕ)) ^ (2 : ℕ) := by
      calc
        _ ≤ (lambdaP : ℝ) * (ε * ℓ ^ (4 : ℕ)) := by
          rw [show (M : ℝ) = (lambdaP : ℝ) * (m : ℝ) from Nat.cast_mul _ _]
          exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hLambdaPos.le
        _ = _ := by dsimp only [ε]; field_simp
    calc
      _ ≤ b * Real.sqrt ((η * ℓ ^ (2 : ℕ)) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hProduct) hb.le
      _ = _ := by rw [Real.sqrt_sq (by positivity)]; dsimp only [b]; field_simp
  apply completion_probability_of_tails mf o (b := b) (L := L) hm hmM hℓR
  · intro D oD
    change (weakExitLaw R D).real (testedEvent oD m pc (massTest pc (M - m))) ≤ 1 / 16
    have hDiff : M - m = p * m := by simp [M, lambdaP, Nat.add_mul]
    rw [hDiff]
    let a := K / Real.sqrt ((p * m : ℕ) : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hpm : 1 ≤ p * m := Nat.mul_pos (by omega) (by omega)
    calc
      _ ≤ a * (∫ ω, (1 + (heavyInteriorCount ω oD m pc : ℝ)) ∂weakExitLaw R D) :=
        testedEvent_probability_le oD m pc (massTest pc (p * m)) (measurable_massTest pc (p * m))
          massTest_stable ha (fun U hU z => hCriticalMass D U hU z _ hpm)
      _ ≤ a * (C * Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left (count_le D oD m hm pc le_rfl) ha
      _ = K * C / Real.sqrt (p : ℝ) := by
        dsimp only [a]
        rw [Nat.cast_mul, Real.sqrt_mul hpPos.le]
        have hmPos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr (by omega))
        field_simp [hmPos.ne']
      _ ≤ 1 / 16 := hMassSmall
  · intro D oD
    let q := pc + b
    have hTest (U : Set (Site d)) (hU : U ⊆ (D : Set (Site d))) z :
        (weakExitLaw R D).real (restrictedArm U q z L) ≤ CNear * b := by
      have hOne := restricted_near_arm (fun a ha hab => (hLocal a ha hab).1) hb
        (hbBound.trans (min_le_right _ _)) hL (Nat.floor_le (by positivity)) hU z
      exact hOne.trans (mul_le_mul_of_nonneg_left hLFactor hCArm.le |>.trans_eq (mul_assoc ..).symm)
    calc
      _ ≤ (CNear * b) * (∫ ω, (1 + (heavyInteriorCount ω oD M q : ℝ)) ∂weakExitLaw R D) :=
        testedEvent_probability_le oD M q (fun U z => restrictedArm U q z L)
          (fun U z => measurable_restrictedArm U q z L) restrictedArm_stable (by positivity) hTest
      _ ≤ (CNear * b) * (C * Real.sqrt (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (count_le D oD M hM q (le_add_of_nonneg_right hb.le)) (by positivity)
      _ = (CNear * C) * (b * Real.sqrt (M : ℝ)) := by ring
      _ ≤ (CNear * C) * (A ^ (2 : ℕ) * η) := mul_le_mul_of_nonneg_left hMomentScale (by positivity)
      _ ≤ 1 / 16 := by
        rw [← mul_assoc, show η = (16 * (CNear * C * A ^ (2 : ℕ) + 1))⁻¹ from rfl, ← div_eq_mul_inv]
        exact (div_le_iff₀ (by positivity)).mpr (by ring_nf; linarith)
  · intro D oD
    refine (hTail D oD b (ℓ / 2) hb (hbBound.trans (min_le_left _ _)) (by positivity)).1.trans ?_
    have hScale : 1 + (ℓ / 2) * Real.sqrt b = 1 + A / 2 := by rw [hbSqrt]; field_simp
    rw [hScale, Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by dsimp only [A]; linarith)

end MSF.Highdim

end
