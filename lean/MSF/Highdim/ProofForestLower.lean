import MSF.Highdim.StatementsB

/-! The forest two-point lower bound from the percolation and capture estimates. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory ProbabilityTheory Set
open WP2 (Site box rad)
open scoped BigOperators Classical

open private bondAcross completedInHalfCube completionSize completionStep completionThreshold
  cubeRim firstOrdinarySites ordinaryPrimNext ordinaryPrimSites ordinaryWinner prefixFrontier
  pathInSet exteriorCriticalCluster freeForestEdge capturePrefix captureContinuationLaw
  capturedByRim softSetBounds markedContactWeight sharedMarkedContactWeight
  completionRecord completionRecordInfo
  from MSF.Highdim.StatementsB
open private innerBoundary from MSF.Highdim.StatementsA
open private chooseEdge measurable_chooseEdge from MSF.ModelChecks

variable {d R : ℕ}

private def ordinaryEligible (R : ℕ) (P : Finset (Site d)) (e : Site d × Site d) : Prop :=
  e.1 ∈ P ∧ e.2 ∉ P ∧ spreadAdj R e.1 e.2

private def ordinaryMinimizer (ω : SpreadWgt d R) (P : Finset (Site d))
    (e : Site d × Site d) : Prop :=
  ordinaryEligible R P e ∧ ∀ f, ordinaryEligible R P f →
    spreadWeight ω e.1 e.2 ≤ spreadWeight ω f.1 f.2

private theorem ordinaryPrimNext_minimizes {ω : SpreadWgt d R} {P : Finset (Site d)}
    {e : Site d × Site d} (h : ordinaryPrimNext ω P = some e) : ordinaryMinimizer ω P e := by
  change (if h : ∃ f, ordinaryMinimizer ω P f then some h.choose else none) = some e at h
  split at h
  · rename_i hex
    rw [← Option.some.inj h]
    exact hex.choose_spec
  · contradiction

private theorem ordinaryPrimSites_mono (ω : SpreadWgt d R) (P : Finset (Site d)) :
    Monotone (ordinaryPrimSites ω P) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ordinaryPrimSites]
  split
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private theorem rad_le_of_adj {x y : Site d} (h : spreadAdj R x y) : rad (x - y) ≤ R := by
  rw [WP2.ModelChecks.rad_le_iff]
  intro i
  exact (Finset.single_le_sum (f := fun j : Fin d => (x j - y j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.2

private theorem measurable_spreadWeight (u v : Site d) :
    Measurable (fun ω : SpreadWgt d R => spreadWeight ω u v) := by
  unfold spreadWeight
  split
  · exact continuous_subtype_val.measurable.comp (measurable_pi_apply _)
  · exact measurable_const

local instance forestLowerOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

private theorem measurable_ordinaryPrimNext {P : SpreadWgt d R → Finset (Site d)}
    (hP : Measurable P) : Measurable (fun ω => ordinaryPrimNext ω (P ω)) := by
  let minimizers (ω : SpreadWgt d R) : Set (Site d × Site d) := {e | ordinaryMinimizer ω (P ω) e}
  have hEligible (e : Site d × Site d) : Measurable (fun ω => ordinaryEligible R (P ω) e) :=
    (measurable_of_countable (fun S : Finset (Site d) => ordinaryEligible R S e)).comp hP
  have hMin : Measurable minimizers := measurable_set_iff.mpr fun e =>
    (hEligible e).and (.forall fun f => (hEligible f).imp
      ((measurable_spreadWeight e.1 e.2).le' (measurable_spreadWeight f.1 f.2)))
  have hFinite (ω : SpreadWgt d R) : (minimizers ω).Finite := by
    refine ((P ω).finite_toSet.biUnion (fun u _ => (Set.finite_singleton u).prod
      (isCompact_closedBall u (R : ℝ)).finite_of_discrete)).subset ?_
    rintro ⟨u, v⟩ he
    have hAdj : spreadAdj R u v := he.1.2.2
    have hDist : dist u v ≤ (R : ℝ) := by
      rw [dist_eq_norm, ← WP2.ModelChecks.rad_eq_norm]
      exact Nat.cast_le.mpr (rad_le_of_adj hAdj)
    exact Set.mem_iUnion₂.mpr ⟨u, he.1.1, rfl, by simpa [Metric.mem_closedBall, dist_comm] using hDist⟩
  have hHas := (Measurable.exists fun e => measurable_set_iff.mp hMin e).setOf
  have hChoose := (measurable_of_countable some).comp (measurable_chooseEdge (0, 0) hMin hFinite)
  convert hChoose.ite hHas measurable_const using 1
  funext ω
  change (if h : ∃ e, e ∈ minimizers ω then some h.choose else none) =
    if ∃ e, e ∈ minimizers ω then some (chooseEdge (0, 0) (minimizers ω)) else none
  by_cases h : ∃ e, e ∈ minimizers ω <;> simp [chooseEdge, h]

private theorem measurable_ordinaryPrimSites_from (P : Finset (Site d)) (n : ℕ) :
    Measurable (fun ω : SpreadWgt d R => ordinaryPrimSites ω P n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      exact (measurable_of_countable (fun a : Finset (Site d) × Option (Site d × Site d) =>
        match a.2 with
        | some e => insert e.2 a.1
        | none => a.1)).comp (ih.prodMk (measurable_ordinaryPrimNext ih))

private theorem measurable_ordinaryPrimSites (o : Site d) (n : ℕ) :
    Measurable (fun ω : SpreadWgt d R => ordinaryPrimSites ω {o} n) :=
  measurable_ordinaryPrimSites_from {o} n

private theorem measurable_ordinaryWinner_le (o : Site d) (j : ℕ) (a : ℝ) :
    Measurable (fun ω : SpreadWgt d R => (ordinaryWinner ω o j).2 ≤ a) := by
  let next (ω : SpreadWgt d R) := ordinaryPrimNext ω (ordinaryPrimSites ω {o} j)
  have hNext : Measurable next := measurable_ordinaryPrimNext (measurable_ordinaryPrimSites o j)
  have hCompare (ω : SpreadWgt d R) : (ordinaryWinner ω o j).2 ≤ a ↔
      ∃ e : Option (Site d × Site d), next ω = e ∧
        spreadWeight ω (e.getD (o, o)).1 (e.getD (o, o)).2 ≤ a := by
    exact ⟨fun h => ⟨next ω, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  simp_rw [hCompare]
  exact .exists fun e => ((measurable_of_countable (fun f => f = e)).comp hNext).and
    ((measurable_spreadWeight (e.getD (o, o)).1 (e.getD (o, o)).2).le' measurable_const)

private def completionCandidate (ω : SpreadWgt d R) (o : Site d) (ℓ : ℝ)
    (m lambdaP n : ℕ) : Prop :=
  m ≤ n + 1 ∧ n + 1 ≤ lambdaP * m ∧
    (ordinaryPrimSites ω {o} n : Set (Site d)) ⊆ box o ⌊ℓ⌋₊ \ cubeRim R (box o ⌊ℓ⌋₊) ∧
    ∀ e : SpreadBond d R, prefixFrontier e (ordinaryPrimSites ω {o} n) → spreadPc d R < ω e

private theorem completionStep_eq_some_iff (ω : SpreadWgt d R) (o : Site d) (ℓ : ℝ)
    (m lambdaP n : ℕ) : completionStep ω o ℓ m lambdaP = some n ↔
      completionCandidate ω o ℓ m lambdaP n ∧ ∀ j < n, ¬ completionCandidate ω o ℓ m lambdaP j := by
  unfold completionStep
  dsimp only
  split
  · rename_i h
    rw [Option.some.injEq]
    exact Nat.find_eq_iff h
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hn => h ⟨n, hn.1⟩

private theorem measurable_completionCandidate (o : Site d) (ℓ : ℝ) (m lambdaP n : ℕ) :
    Measurable (fun ω : SpreadWgt d R => completionCandidate ω o ℓ m lambdaP n) := by
  have hP := measurable_ordinaryPrimSites (R := R) o n
  exact measurable_const.and (measurable_const.and
    (((measurable_of_countable (fun S : Finset (Site d) =>
      (S : Set (Site d)) ⊆ box o ⌊ℓ⌋₊ \ cubeRim R (box o ⌊ℓ⌋₊))).comp hP).and
      (.forall fun e => ((measurable_of_countable (prefixFrontier e)).comp hP).imp
        (Measurable.lt measurable_const (measurable_pi_apply e)))))

private theorem measurable_completedInHalfCube (o : Site d) (ℓ : ℝ) (m lambdaP n : ℕ) :
    Measurable (fun ω : SpreadWgt d R => completedInHalfCube ω o ℓ m lambdaP n) := by
  have hStep : Measurable (fun ω : SpreadWgt d R => completionStep ω o ℓ m lambdaP = some n) := by
    simp_rw [completionStep_eq_some_iff]
    exact (measurable_completionCandidate o ℓ m lambdaP n).and (.forall fun j =>
      measurable_const.imp (measurable_completionCandidate o ℓ m lambdaP j).not)
  exact hStep.and ((measurable_of_countable (fun S : Finset (Site d) =>
    (S : Set (Site d)) ⊆ box o ⌊ℓ / 2⌋₊ ∧ m ≤ S.card ∧ S.card ≤ lambdaP * m)).comp
      (measurable_ordinaryPrimSites o n))

private theorem ordinaryWinner_label_mem (ω : SpreadWgt d R) (o : Site d) (j : ℕ) :
    (ordinaryWinner ω o j).2 ∈ unitInterval := by
  let e := (ordinaryPrimNext ω (ordinaryPrimSites ω {o} j)).getD (o, o)
  change spreadWeight ω e.1 e.2 ∈ unitInterval
  unfold spreadWeight
  split
  · exact (ω _).property
  · exact ⟨le_rfl, zero_le_one⟩

private theorem completionThreshold_le_iff {ω : SpreadWgt d R} {o : Site d} {n : ℕ}
    {a : ℝ} (ha : 0 ≤ a) (e : SpreadBond d R) :
    (completionThreshold ω o n e : ℝ) ≤ a ↔
      (prefixFrontier e (ordinaryPrimSites ω {o} n) → (spreadPc d R : ℝ) ≤ a ∧
        ∀ j < n, prefixFrontier e (ordinaryPrimSites ω {o} j) → (ordinaryWinner ω o j).2 ≤ a) := by
  let upper : unitInterval := ⟨min 1 a, le_min zero_le_one ha, min_le_left _ _⟩
  have hUpper (l : unitInterval) : l ≤ upper ↔ (l : ℝ) ≤ a := by
    change (l : ℝ) ≤ min 1 a ↔ _
    exact ⟨fun h => h.trans (min_le_right _ _), fun h => le_min l.property.2 h⟩
  unfold completionThreshold
  split
  · rename_i hFrontier
    let labels : Set unitInterval := {l | l = spreadPc d R ∨ ∃ j < n,
      prefixFrontier e (ordinaryPrimSites ω {o} j) ∧ (l : ℝ) = (ordinaryWinner ω o j).2}
    change (↑(sSup labels) : ℝ) ≤ a ↔ _
    rw [← hUpper, csSup_le_iff (show BddAbove labels from ⟨1, fun l _ => l.property.2⟩)
      (show labels.Nonempty from ⟨spreadPc d R, Or.inl rfl⟩)]
    constructor
    · intro h _
      refine ⟨(hUpper _).1 (h _ (Or.inl rfl)), fun j hj hCompare => ?_⟩
      exact (hUpper ⟨_, ordinaryWinner_label_mem ω o j⟩).1 (h _ (Or.inr ⟨j, hj, hCompare, rfl⟩))
    · intro h l hl
      apply (hUpper l).2
      rcases hl with rfl | ⟨j, hj, hCompare, hLabel⟩
      · exact (h hFrontier).1
      · exact hLabel.le.trans ((h hFrontier).2 j hj hCompare)
  · rename_i hFrontier
    exact iff_of_true ha (fun h => (hFrontier h).elim)

private def goodCompletion (o : Site d) (ℓ : ℝ) (m lambdaP : ℕ) (η energyBound β : ℝ) :
    Set (SpreadWgt d R) :=
  {ω | ∃ n, completedInHalfCube ω o ℓ m lambdaP n ∧
    let P := ordinaryPrimSites ω {o} n
    let G := P \ firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊
    energy 2 G ≤ energyBound * (m : ℝ) ∧
    ∀ e : SpreadBond d R, bondAcross e (G : Set (Site d)) (P : Set (Site d))ᶜ →
      (completionThreshold ω o n e : ℝ) ≤ (spreadPc d R : ℝ) + β / Real.sqrt m}

private theorem measurableSet_goodCompletion (o : Site d) (ℓ : ℝ) (m lambdaP : ℕ)
    (η energyBound : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    MeasurableSet (goodCompletion (R := R) o ℓ m lambdaP η energyBound β) := by
  let upper := (spreadPc d R : ℝ) + β / Real.sqrt m
  have hUpper : 0 ≤ upper := add_nonneg (spreadPc d R).property.1 (by positivity)
  apply Measurable.setOf
  refine Measurable.exists fun n => (measurable_completedInHalfCube o ℓ m lambdaP n).and ?_
  let P := fun ω : SpreadWgt d R => ordinaryPrimSites ω {o} n
  let G := fun ω : SpreadWgt d R => P ω \ firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊
  have hEarly : Measurable (fun ω : SpreadWgt d R => firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊) := by
    unfold firstOrdinarySites
    split
    · exact measurable_const
    · exact measurable_ordinaryPrimSites _ _
  have hP : Measurable P := measurable_ordinaryPrimSites _ _
  have hG : Measurable G :=
    (measurable_of_countable (fun a : Finset (Site d) × Finset (Site d) => a.1 \ a.2)).comp
      (hP.prodMk hEarly)
  change Measurable fun ω => energy 2 (G ω) ≤ energyBound * (m : ℝ) ∧
    ∀ e : SpreadBond d R, bondAcross e (G ω : Set (Site d)) (P ω : Set (Site d))ᶜ →
      (completionThreshold ω o n e : ℝ) ≤ upper
  simp_rw [completionThreshold_le_iff hUpper]
  refine ((measurable_of_countable (fun S : Finset (Site d) =>
    energy 2 S ≤ energyBound * (m : ℝ))).comp hG).and (.forall fun e => ?_)
  have hAcross := (measurable_of_countable (fun a : Finset (Site d) × Finset (Site d) =>
    bondAcross e (a.1 : Set (Site d)) (a.2 : Set (Site d))ᶜ)).comp (hG.prodMk hP)
  exact hAcross.imp (((measurable_of_countable (prefixFrontier e)).comp hP).imp
    (measurable_const.and (.forall fun j => measurable_const.imp
      (((measurable_of_countable (prefixFrontier e)).comp (measurable_ordinaryPrimSites o j)).imp
        (measurable_ordinaryWinner_le o j upper)))))

private def cubeBonds (R : ℕ) (B : Set (Site d)) : Set (SpreadBond d R) :=
  {e | ∀ u ∈ e.val, u ∈ B}

private theorem mem_cubeBonds_of_interior {B : Set (Site d)} {e : SpreadBond d R}
    {u : Site d} (hu : u ∈ B \ cubeRim R B) (he : u ∈ e.val) : e ∈ cubeBonds R B := by
  intro v hv
  by_contra hvB
  have huv : u ≠ v := fun h => hvB (h ▸ hu.1)
  have hEq := (Sym2.mem_and_mem_iff huv).mp ⟨he, hv⟩
  exact hu.2 ⟨hu.1, v, hvB, by simpa only [hEq, SimpleGraph.mem_edgeSet, spreadGraph] using e.property⟩

private theorem weight_eqOn_of_interior {ω ω' : SpreadWgt d R} {B : Set (Site d)}
    (hEq : Set.EqOn ω ω' (cubeBonds R B)) {u v : Site d} (hu : u ∈ B \ cubeRim R B) :
    spreadWeight ω u v = spreadWeight ω' u v := by
  by_cases h : spreadAdj R u v
  · simp only [spreadWeight, dite_eq_left h]
    exact congrArg Subtype.val (hEq (mem_cubeBonds_of_interior hu (Sym2.mem_mk_left u v)))
  · simp [spreadWeight, h]

private theorem ordinaryPrimNext_congr {ω ω' : SpreadWgt d R} {P : Finset (Site d)}
    (hEq : ∀ e, ordinaryEligible R P e → spreadWeight ω e.1 e.2 = spreadWeight ω' e.1 e.2) :
    ordinaryPrimNext ω P = ordinaryPrimNext ω' P := by
  have hMin : ordinaryMinimizer ω P = ordinaryMinimizer ω' P := by
    funext e
    apply propext
    change (ordinaryEligible R P e ∧ _) ↔ (ordinaryEligible R P e ∧ _)
    refine and_congr_right fun he => forall_congr' fun f => imp_congr_right fun hf => ?_
    rw [hEq e he, hEq f hf]
  change (if h : ∃ e, ordinaryMinimizer ω P e then some h.choose else none) =
    (if h : ∃ e, ordinaryMinimizer ω' P e then some h.choose else none)
  rw [hMin]

private theorem ordinaryPrimNext_eqOn_of_interior {ω ω' : SpreadWgt d R} {B : Set (Site d)}
    (hEq : Set.EqOn ω ω' (cubeBonds R B)) {P : Finset (Site d)}
    (hP : (P : Set (Site d)) ⊆ B \ cubeRim R B) : ordinaryPrimNext ω P = ordinaryPrimNext ω' P :=
  ordinaryPrimNext_congr (fun _ he => weight_eqOn_of_interior hEq (hP he.1))

private theorem goodCompletion_stable {ω ω' : SpreadWgt d R} {o : Site d} {ℓ : ℝ}
    {m lambdaP : ℕ} {η energyBound β : ℝ} (hη : η ≤ 1)
    (hEq : Set.EqOn ω ω' (cubeBonds R (box o ⌊ℓ⌋₊)))
    (hGood : ω ∈ goodCompletion o ℓ m lambdaP η energyBound β) :
    ω' ∈ goodCompletion o ℓ m lambdaP η energyBound β ∧
      completionRecord ω o ℓ m lambdaP = completionRecord ω' o ℓ m lambdaP := by
  obtain ⟨n, ⟨hStep, hHalf, hLower, hSize⟩, hGood⟩ := hGood
  obtain ⟨hCandidate, hFirst⟩ := (completionStep_eq_some_iff ω o ℓ m lambdaP n).mp hStep
  let B := box o ⌊ℓ⌋₊
  have hInterior (j : ℕ) (hj : j ≤ n) :
      (ordinaryPrimSites ω {o} j : Set (Site d)) ⊆ B \ cubeRim R B :=
    (Finset.coe_subset.mpr (ordinaryPrimSites_mono ω {o} hj)).trans hCandidate.2.2.1
  have hNext (j : ℕ) (hj : j ≤ n) := ordinaryPrimNext_eqOn_of_interior hEq (hInterior j hj)
  have hTrace (j : ℕ) (hj : j ≤ n) : ordinaryPrimSites ω {o} j = ordinaryPrimSites ω' {o} j := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [ordinaryPrimSites, ordinaryPrimSites, ← ih (Nat.le_of_succ_le hj), hNext j (Nat.le_of_succ_le hj)]
  have hWinner (j : ℕ) (hj : j < n) : (ordinaryWinner ω o j).2 = (ordinaryWinner ω' o j).2 := by
    dsimp only [ordinaryWinner]
    rw [← hTrace j hj.le, ← hNext j hj.le]
    cases h : ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) with
    | none => simp [spreadWeight, spreadAdj]
    | some e =>
        exact weight_eqOn_of_interior hEq (hInterior j hj.le (ordinaryPrimNext_minimizes h).1.1)
  have hCandidate_iff (j : ℕ) (hj : j ≤ n) :
      completionCandidate ω o ℓ m lambdaP j ↔ completionCandidate ω' o ℓ m lambdaP j := by
    unfold completionCandidate
    rw [← hTrace j hj]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun e => imp_congr_right fun hFrontier => ?_
    obtain ⟨u, hu, huP⟩ := hFrontier.1
    rw [hEq (mem_cubeBonds_of_interior (hInterior j hj huP) hu)]
  have hStep' := (completionStep_eq_some_iff ω' o ℓ m lambdaP n).mpr
    ⟨(hCandidate_iff n le_rfl).mp hCandidate, fun j hj h => hFirst j hj ((hCandidate_iff j hj.le).mpr h)⟩
  have hEarly : firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊ = firstOrdinarySites ω' o ⌊η * (m : ℝ)⌋₊ := by
    have hArg : η * (m : ℝ) ≤ (m : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg m) hη
    have hCount : ⌊η * (m : ℝ)⌋₊ ≤ m := (Nat.floor_mono hArg).trans_eq (Nat.floor_natCast m)
    have hm := hCandidate.1
    unfold firstOrdinarySites
    split
    · rfl
    · exact hTrace _ (by omega)
  have hEnd := hTrace n le_rfl
  refine ⟨?_, ?_⟩
  swap
  · rw [completionRecord, hStep, completionRecord, hStep']
    refine congrArg (Prod.mk (n + 1)) (funext fun j => ?_)
    split_ifs with hj
    · apply Prod.ext
      · dsimp only [ordinaryWinner]; rw [← hTrace j hj.le, hNext j hj.le]
      · exact hWinner j hj
    · rfl
  refine ⟨n, ⟨hStep', hEnd ▸ hHalf, hEnd ▸ hLower, hEnd ▸ hSize⟩, ?_⟩
  simp only [← hEnd, ← hEarly]
  refine ⟨hGood.1, fun e he => ?_⟩
  have hThreshold (e : SpreadBond d R) : completionThreshold ω o n e = completionThreshold ω' o n e := by
    unfold completionThreshold
    rw [← hEnd]
    congr 2
    ext l
    refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
    rw [hTrace j hj.le, hWinner j hj]
  exact hThreshold e ▸ hGood.2 e he

@[instance_reducible] private def labelInfo (E : Set (SpreadBond d R)) :
    MeasurableSpace (SpreadWgt d R) :=
  ⨆ e ∈ E, MeasurableSpace.comap (fun ω : SpreadWgt d R => ω e) inferInstance

private theorem measurableSet_labelInfo {E : Set (SpreadBond d R)} {H : Set (SpreadWgt d R)}
    (hH : MeasurableSet H)
    (hStable : ∀ ⦃ω ω'⦄, Set.EqOn ω ω' E → ω ∈ H → ω' ∈ H) : MeasurableSet[labelInfo E] H := by
  let keep (ω : SpreadWgt d R) (e : SpreadBond d R) := if e ∈ E then ω e else (0 : unitInterval)
  have hKeep : @Measurable _ _ (labelInfo E) MeasurableSpace.pi keep := by
    let _ : MeasurableSpace (SpreadWgt d R) := labelInfo E
    apply measurable_pi_iff.mpr
    intro e
    by_cases he : e ∈ E
    · simp only [keep, ite_eq_left he]
      exact Measurable.of_comap_le (le_iSup_of_le e (le_iSup_of_le he le_rfl))
    · simp only [keep, ite_eq_right he]
      exact measurable_const
  have hEq (ω : SpreadWgt d R) : Set.EqOn ω (keep ω) E := fun e he => by simp [keep, he]
  have hPreimage : keep ⁻¹' H = H :=
    Set.ext fun ω => ⟨hStable (hEq ω).symm, hStable (hEq ω)⟩
  exact hPreimage ▸ hKeep hH

private theorem goodCompletion_inter_probability {o₁ o₂ : Site d} {ℓ : ℝ} {m lambdaP : ℕ}
    {η energyBound β : ℝ} (hη : η ≤ 1) (hβ : 0 ≤ β)
    (hBoxes : Disjoint (box o₁ ⌊ℓ⌋₊) (box o₂ ⌊ℓ⌋₊)) :
    let H₁ := goodCompletion (R := R) o₁ ℓ m lambdaP η energyBound β
    let H₂ := goodCompletion (R := R) o₂ ℓ m lambdaP η energyBound β
    (spreadLaw d R).real (H₁ ∩ H₂) = (spreadLaw d R).real H₁ * (spreadLaw d R).real H₂ := by
  have hBonds : Disjoint (cubeBonds R (box o₁ ⌊ℓ⌋₊)) (cubeBonds R (box o₂ ⌊ℓ⌋₊)) := by
    refine Set.disjoint_left.mpr fun e h₁ h₂ => ?_
    have hMember : ∃ u, u ∈ e.val := e.val.inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
    obtain ⟨u, hu⟩ := hMember
    exact Set.disjoint_left.mp hBoxes (h₁ u hu) (h₂ u hu)
  have hIndep : Indep (labelInfo (cubeBonds R (box o₁ ⌊ℓ⌋₊)))
      (labelInfo (cubeBonds R (box o₂ ⌊ℓ⌋₊))) (spreadLaw d R) :=
    indep_iSup_of_disjoint (fun e => (measurable_pi_apply e).comap_le)
      (iIndepFun_infinitePi (P := fun _ : SpreadBond d R => (volume : Measure unitInterval))
        (X := fun _ u => u) (fun _ => measurable_id)).iIndep hBonds
  have hMeasurable (o : Site d) : MeasurableSet[labelInfo (cubeBonds R (box o ⌊ℓ⌋₊))]
      (goodCompletion (R := R) o ℓ m lambdaP η energyBound β) :=
    measurableSet_labelInfo (measurableSet_goodCompletion o ℓ m lambdaP η energyBound hβ)
      (fun _ _ hEq hGood => (goodCompletion_stable hη hEq hGood).1)
  exact (congrArg ENNReal.toReal ((Indep_iff ..).mp hIndep _ _ (hMeasurable o₁) (hMeasurable o₂))).trans
    (ENNReal.toReal_mul ..)

private theorem forestCubes_disjoint (o₁ o₂ : Site d) (hr : 0 < rad (o₁ - o₂)) :
    Disjoint (box o₁ (rad (o₁ - o₂) / 8)) (box o₂ (rad (o₁ - o₂) / 8)) := by
  refine Set.disjoint_left.mpr fun z h₁ h₂ => ?_
  have hTriangle := dist_triangle o₁ z o₂
  rw [dist_comm o₁ z] at hTriangle
  simp only [dist_eq_norm, ← WP2.ModelChecks.rad_eq_norm, ← Nat.cast_add, Nat.cast_le] at hTriangle
  change rad (z - o₁) ≤ rad (o₁ - o₂) / 8 at h₁
  change rad (z - o₂) ≤ rad (o₁ - o₂) / 8 at h₂
  omega

/-- The two completed histories have joint probability at least `cHist ^ 2`
by Results 28 and 29 and the independent cube labels (paper lines 2412–2421). -/
theorem forestLower_two_histories (location : paperLemCompletedLocation)
    (prefixBound : paperLemCompletedPrefix) (d R : ℕ) (mf : MeanField d R) :
    ∃ lambdaP : ℕ, 1 ≤ lambdaP ∧ ∃ ε energyBound cHist : ℝ,
      0 < ε ∧ 0 < energyBound ∧ 0 < cHist ∧
      ∀ η : ℝ, 0 < η → η < 1 / 4 → ∃ β : ℝ, 0 < β ∧ ∃ r₀ : ℕ, 1 ≤ r₀ ∧
        ∀ o₁ o₂ : Site d, r₀ ≤ rad (o₁ - o₂) →
          let ℓ : ℝ := ((rad (o₁ - o₂) / 8 : ℕ) : ℝ)
          let m := completionSize ε ℓ
          cHist ^ 2 ≤ (spreadLaw d R).real
            (goodCompletion o₁ ℓ m lambdaP η energyBound β ∩
              goodCompletion o₂ ℓ m lambdaP η energyBound β) := by
  obtain ⟨lambdaP, hLambda, ε, hε, hLocation⟩ := location d R mf
  obtain ⟨energyBound, hEnergy, cHist, hHist, hPrefix⟩ :=
    prefixBound d R mf lambdaP ε hLambda hε hLocation
  refine ⟨lambdaP, hLambda, ε, energyBound, cHist, hε, hEnergy, hHist, fun η hη hSmall => ?_⟩
  obtain ⟨β, hβ, ℓ₀, _, hGood⟩ := hPrefix η hη hSmall
  let L := max 1 ⌈ℓ₀⌉₊
  have hL : 1 ≤ L := le_max_left _ _
  have hCeil : ⌈ℓ₀⌉₊ ≤ L := le_max_right _ _
  refine ⟨β, hβ, 8 * L, by omega, fun o₁ o₂ hr => ?_⟩
  let ℓ := rad (o₁ - o₂) / 8
  have hRadius : ℓ₀ ≤ (ℓ : ℝ) := (Nat.le_ceil ℓ₀).trans (Nat.cast_le.mpr (by dsimp [ℓ]; omega))
  have hPos : 0 < rad (o₁ - o₂) := by omega
  have hBoxes : Disjoint (box o₁ ⌊(ℓ : ℝ)⌋₊) (box o₂ ⌊(ℓ : ℝ)⌋₊) := by
    simpa only [Nat.floor_natCast] using forestCubes_disjoint o₁ o₂ hPos
  have hηOne : η ≤ 1 := by linarith
  dsimp only
  rw [goodCompletion_inter_probability hηOne hβ.le hBoxes, pow_two]
  exact mul_le_mul (hGood ℓ hRadius o₁) (hGood ℓ hRadius o₂) hHist.le measureReal_nonneg

private local instance spreadLaw_probability : IsProbabilityMeasure (spreadLaw d R) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi
    (fun _ : SpreadBond d R => (volume : Measure unitInterval))))

private theorem measurable_reachable {Ω V : Type*} [MeasurableSpace Ω] [Countable V]
    {edge : Ω → V → V → Prop} (he : ∀ u v, Measurable fun ω => edge ω u v) (x y : V) :
    Measurable fun ω => Relation.ReflTransGen (edge ω) x y := by
  let rec hChain : ∀ l : List V, Measurable fun ω => l.IsChain (edge ω)
    | [] => by simpa only [List.isChain_nil] using measurable_const
    | [a] => by simpa only [List.isChain_singleton] using measurable_const
    | a :: b :: l => by
      simpa only [List.isChain_cons_cons] using (he a b).and (hChain (b :: l))
  have hPath (ω : Ω) : Relation.ReflTransGen (edge ω) x y ↔
      ∃ l : List V, (x :: l).IsChain (edge ω) ∧ (x :: l).getLast (by simp) = y :=
    ⟨List.exists_isChain_cons_of_relationReflTransGen,
      fun ⟨l, h, hy⟩ => List.relationReflTransGen_of_exists_isChain_cons l h hy⟩
  simp_rw [hPath]
  exact .exists fun l => (hChain _).and measurable_const

private theorem spreadWeight_eq_label (ω : SpreadWgt d R) {u v : Site d}
    (h : spreadAdj R u v) : spreadWeight ω u v = (ω ⟨s(u, v), h⟩ : ℝ) := by
  simp only [spreadWeight, dite_eq_left h]

private theorem spreadOpened_symm {ω : SpreadWgt d R} {p : ℝ} {u v : Site d}
    (h : spreadOpened ω p u v) : spreadOpened ω p v u := by
  have h' := SimpleGraph.Adj.symm (G := spreadGraph d R) h.1
  refine ⟨h', ?_⟩
  have he : (⟨s(v, u), h'⟩ : SpreadBond d R) = ⟨s(u, v), h.1⟩ :=
    Subtype.ext Sym2.eq_swap
  rw [spreadWeight_eq_label ω h', he, ← spreadWeight_eq_label ω h.1]
  exact h.2

private theorem measurable_spreadOpened (p : ℝ) (u v : Site d) :
    Measurable fun ω : SpreadWgt d R => spreadOpened ω p u v :=
  measurable_const.and ((measurable_spreadWeight u v).le' measurable_const)

private theorem path_crosses {V : Type*} {edge : V → V → Prop} {A : Set V} {x y : V}
    (path : Relation.ReflTransGen edge x y) (hx : x ∈ A) (hy : y ∉ A) :
    ∃ u ∈ A, ∃ v ∉ A, edge u v ∧ Relation.ReflTransGen edge x u := by
  induction path with
  | refl => exact (hy hx).elim
  | @tail u v hPath huv ih =>
    by_cases hu : u ∈ A
    · exact ⟨u, hu, v, hy, huv, hPath⟩
    · exact ih hu

private theorem box_finite (z : Site d) (r : ℕ) : (box z r).Finite := by
  convert (isCompact_closedBall z (r : ℝ)).finite_of_discrete using 1
  ext x
  simp [box, Metric.mem_closedBall, dist_eq_norm, ← WP2.ModelChecks.rad_eq_norm]

/-- The critical clusters are almost surely finite in each mean-field model. -/
def CriticalFiniteness : Prop :=
  ∀ d R : ℕ, MeanField d R →
    ∀ᵐ ω ∂spreadLaw d R, ∀ z : Site d, (spreadCluster ω (spreadPc d R : ℝ) z).Finite

/-- The one-arm estimate at `δ = 0` (paper lines 546–552) gives the finiteness used
at lines 2455–2456 and 2460–2464. -/
theorem criticalFiniteness_of_percolationInputs (inputs : paperLemPercolationInputs) :
    CriticalFiniteness := by
  intro d R mf
  obtain ⟨c, _, C, hC, hArm, _, _⟩ := inputs d R mf
  apply ae_all_iff.mpr
  intro z
  rw [ae_iff]
  let bad : Set (SpreadWgt d R) := {ω | (spreadCluster ω (spreadPc d R : ℝ) z).Infinite}
  change spreadLaw d R bad = 0
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  by_contra hn
  have hpos : 0 < (spreadLaw d R).real bad := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  obtain ⟨r : ℕ, hr⟩ := exists_nat_gt (max (2 * (R : ℝ) + 2)
    (max 1 (C / (spreadLaw d R).real bad)))
  have hrR := (le_max_left (2 * (R : ℝ) + 2) _).trans hr.le
  have hrOne : 1 ≤ (r : ℝ) := (le_max_left 1 _).trans ((le_max_right _ _).trans hr.le)
  have hrDiv : C / (spreadLaw d R).real bad < (r : ℝ) :=
    (le_max_right 1 _).trans_lt ((le_max_right _ _).trans_lt hr)
  have hsub : bad ⊆ {ω | ∃ y ∈ innerBoundary R (box z r),
      y ∈ spreadCluster ω (spreadPc d R : ℝ) z} := by
    intro ω hω
    obtain ⟨y, hy, hyOut⟩ := Set.not_subset.mp (fun h => hω ((box_finite z r).subset h))
    have hz : z ∈ box z r := by simp [box, rad]
    obtain ⟨u, hu, v, hv, huv, hReach⟩ := path_crosses hy hz hyOut
    exact ⟨u, ⟨hu, v, hv, huv.1⟩, hReach⟩
  have harm := hArm 0 (r : ℝ) z le_rfl (div_nonneg (spreadPc d R).property.1 (by norm_num)) hrR
  simp only [sub_zero, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one,
    Nat.floor_natCast, zpow_neg] at harm
  have hlarge : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hrpos : 0 < (r : ℝ) := zero_lt_one.trans_le hrOne
  have hlt : C * ((r : ℝ) ^ 2)⁻¹ < (spreadLaw d R).real bad := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hpos).mp hrDiv).trans_le
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlarge hpos.le)
  exact hlt.not_ge ((measureReal_mono hsub).trans harm)

private theorem spreadAdj_single (hR : 1 ≤ R) (u : Site d) (i : Fin d) :
    spreadAdj R u (u + Pi.single i (1 : ℤ)) := by
  have hsum : (∑ j : Fin d, (u j - (u + Pi.single i (1 : ℤ) : Site d) j).natAbs) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [Pi.add_apply]
    · intro j _ hji
      simp [Pi.add_apply, Pi.single_eq_of_ne hji]
    · simp
  unfold spreadAdj
  rw [hsum]
  exact ⟨Nat.zero_lt_one, hR⟩

private theorem spreadAdj_reachable (hR : 1 ≤ R) (x : Site d) :
    Relation.ReflTransGen (spreadAdj R) 0 x := by
  have hTranslate (a b z : Site d) (p : Relation.ReflTransGen (spreadAdj R) a b) :
      Relation.ReflTransGen (spreadAdj R) (z + a) (z + b) := by
    induction p with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      exact ih.tail (by simpa only [spreadAdj, Pi.add_apply, add_sub_add_left_eq_sub] using huv)
  have hSingle (i : Fin d) (n : ℤ) : Relation.ReflTransGen (spreadAdj R) 0 (Pi.single i n) := by
    induction n using Int.induction_on with
    | zero => rw [Pi.single_zero]
    | succ n ih =>
      have h := ih.tail (spreadAdj_single hR (Pi.single i (n : ℤ)) i)
      simpa only [← Pi.single_add, Nat.cast_succ] using h
    | pred n ih =>
      have he := spreadAdj_single hR (Pi.single i (-(n : ℤ) - 1)) i
      rw [← Pi.single_add, sub_add_cancel] at he
      exact ih.tail (SimpleGraph.Adj.symm (G := spreadGraph d R) he)
  have hsum (F : Finset (Fin d)) :
      Relation.ReflTransGen (spreadAdj R) 0 (∑ i ∈ F, Pi.single i (x i)) := by
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Relation.ReflTransGen.refl (r := spreadAdj R) (a := 0))
    | @insert i F hi ih =>
      rw [Finset.sum_insert hi]
      exact (hSingle i (x i)).trans (by simpa only [add_zero] using hTranslate _ _ _ ih)
  have heq : (∑ i : Fin d, Pi.single i (x i)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← heq]
  exact hsum Finset.univ

private theorem spreadLaw_coordinate_ae (p : unitInterval → Prop)
    (hp : ∀ᵐ u ∂(volume : Measure unitInterval), p u) :
    ∀ᵐ ω ∂spreadLaw d R, ∀ e, p (ω e) := by
  apply ae_all_iff.mpr
  intro e
  exact (measurePreserving_eval_infinitePi (fun _ : SpreadBond d R =>
    (volume : Measure unitInterval)) e).quasiMeasurePreserving.tendsto_ae hp

private theorem spreadLaw_ae_injective : ∀ᵐ ω ∂spreadLaw d R, Function.Injective ω := by
  change ∀ᵐ ω ∂spreadLaw d R, ∀ ⦃e f : SpreadBond d R⦄, ω e = ω f → e = f
  refine ae_all_iff.mpr fun e => ae_all_iff.mpr fun f => ?_
  by_cases hef : e = f
  · exact ae_of_all _ fun _ _ => hef
  have heval : Measurable (fun ω : SpreadWgt d R => (ω e, ω f)) :=
    (measurable_pi_apply e).prodMk (measurable_pi_apply f)
  have hmap : (spreadLaw d R).map (fun ω => (ω e, ω f)) =
      (volume : Measure unitInterval).prod volume := Measure.infinitePi_map_eval_prod hef
  rw [ae_iff]
  have hbad : {ω : SpreadWgt d R | ¬ (ω e = ω f → e = f)} =
      (fun ω => (ω e, ω f)) ⁻¹' diagonal unitInterval := by
    ext ω
    simp [diagonal, hef]
  rw [hbad, ← Measure.map_apply heval measurableSet_diagonal, hmap,
    Measure.prod_apply measurableSet_diagonal]
  have hsection (u : unitInterval) : Prod.mk u ⁻¹' diagonal unitInterval = {u} := by
    ext v
    change (u = v) ↔ v = u
    exact eq_comm
  simp [hsection]

private theorem spreadPc_pos (mf : MeanField d R) : 0 < (spreadPc d R : ℝ) := by
  obtain ⟨c, C, hc, _, hMF⟩ := mf.bounds
  let i : Fin d := ⟨0, by have := mf.dim_gt_six; omega⟩
  let z : Site d := Pi.single i (1 : ℤ)
  have hz : z ≠ 0 := by
    intro h
    have := congrFun h i
    simp [z] at this
  have hpositive : 0 < t_c R z :=
    (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).trans_le (hMF z).1
  by_contra hn
  have hpc : (spreadPc d R : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (spreadPc d R).property.1
  have hae := spreadLaw_coordinate_ae (d := d) (R := R) (fun u => u ≠ 0)
    (by rw [ae_iff]; simp)
  have hNever : ∀ᵐ ω ∂spreadLaw d R, z ∉ spreadCluster ω (spreadPc d R : ℝ) 0 := by
    filter_upwards [hae] with ω hω
    intro h
    change Relation.ReflTransGen (spreadOpened ω (spreadPc d R : ℝ)) 0 z at h
    rcases h.cases_tail with hzero | ⟨u, _, he⟩
    · exact hz hzero
    · have hle := he.2
      rw [hpc, spreadWeight_eq_label ω he.1] at hle
      exact hω _ (Subtype.ext (le_antisymm hle (ω _).property.1))
  have hNull := ae_iff.mp hNever
  simp only [not_not] at hNull
  exact hpositive.ne' (by simp [t_c, Measure.real, hNull])

private theorem spreadPc_lt_one (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite) :
    (spreadPc d R : ℝ) < 1 := by
  by_contra hn
  have hpc : (spreadPc d R : ℝ) = 1 := le_antisymm (spreadPc d R).property.2 (le_of_not_gt hn)
  obtain ⟨ω, hω⟩ := hFinite.exists
  let i : Fin d := ⟨0, by have := mf.dim_gt_six; omega⟩
  have hInf : (Set.range fun n : ℤ => (Pi.single i n : Site d)).Infinite :=
    Set.infinite_range_of_injective (fun a b h => by simpa using congrFun h i)
  apply hInf (hω 0 |>.subset ?_)
  rintro z ⟨n, rfl⟩
  let z := (Pi.single i n : Site d)
  change Relation.ReflTransGen (spreadOpened ω (spreadPc d R : ℝ)) 0 z
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (spreadAdj_reachable mf.range_pos z)
  exact ⟨hab, by rw [spreadWeight_eq_label ω hab, hpc]; exact (ω _).property.2⟩

private theorem freeForestEdge_symm {ω : SpreadWgt d R} {u v : Site d}
    (h : freeForestEdge ω u v) : freeForestEdge ω v u := by
  have ha := SimpleGraph.Adj.symm (G := spreadGraph d R) h.1
  refine ⟨ha, fun path => h.2 ?_⟩
  have hlabel : spreadWeight ω v u = spreadWeight ω u v := by
    rw [spreadWeight_eq_label ω ha, spreadWeight_eq_label ω h.1]
    exact congrArg (fun e : SpreadBond d R => (ω e : ℝ)) (Subtype.ext Sym2.eq_swap)
  let rel := fun a b => spreadOpened ω (spreadWeight ω u v) a b ∧ ¬ WP2.sameBond u v a b
  have h' : Relation.ReflTransGen rel v u := Relation.ReflTransGen.mono (fun a b he =>
    ⟨hlabel ▸ he.1, fun hb => he.2 (by simpa only [WP2.sameBond, or_comm, and_comm] using hb)⟩) _ _ path
  let : Std.Symm rel := ⟨fun _ _ he => ⟨spreadOpened_symm he.1,
    fun hb => he.2 (by simpa only [WP2.sameBond, or_comm] using hb)⟩⟩
  exact symm h'

private theorem ordinaryPrimNext_freeForestEdge {ω : SpreadWgt d R} (hω : Function.Injective ω)
    {P : Finset (Site d)} {u v : Site d} (hNext : ordinaryPrimNext ω P = some (u, v)) :
    freeForestEdge ω u v := by
  have hm := ordinaryPrimNext_minimizes hNext
  refine ⟨hm.1.2.2, fun path => ?_⟩
  obtain ⟨a, ha, b, hb, ⟨hab, hw⟩, _⟩ := path_crosses (A := (P : Set (Site d))) path hm.1.1 hm.1.2.1
  have hEq := le_antisymm (hm.2 (a, b) ⟨ha, hb, hab.1⟩) hab.2
  rw [spreadWeight_eq_label ω hm.1.2.2, spreadWeight_eq_label ω hab.1] at hEq
  exact hw (Sym2.eq_iff.mp (congrArg Subtype.val (hω (Subtype.ext hEq))))

private theorem ordinaryPrimSites_add (ω : SpreadWgt d R) (P : Finset (Site d)) (n j : ℕ) :
    ordinaryPrimSites ω P (n + j) = ordinaryPrimSites ω (ordinaryPrimSites ω P n) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, ordinaryPrimSites, ordinaryPrimSites, ih]

private theorem ordinaryPrimSites_connected {ω : SpreadWgt d R} (hω : Function.Injective ω)
    (o : Site d) (n : ℕ) : ∀ y ∈ ordinaryPrimSites ω {o} n,
      Relation.ReflTransGen (freeForestEdge ω) o y := by
  induction n with
  | zero => simp [ordinaryPrimSites, Relation.ReflTransGen.refl]
  | succ n ih =>
    rw [ordinaryPrimSites]
    cases he : ordinaryPrimNext ω (ordinaryPrimSites ω {o} n) with
    | none => exact ih
    | some e =>
      obtain ⟨u, v⟩ := e
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (ih _ (ordinaryPrimNext_minimizes he).1.1).tail (ordinaryPrimNext_freeForestEdge hω he)
      · exact ih _ hy

private theorem ordinaryPrimNext_exists {ω : SpreadWgt d R} {P : Finset (Site d)}
    (h : ∃ e, ordinaryEligible R P e) : ∃ e, ordinaryPrimNext ω P = some e := by
  let edges := {e | ordinaryEligible R P e}
  have hfin : (edges : Set (Site d × Site d)).Finite := by
    refine (P.finite_toSet.biUnion (fun u _ => (Set.finite_singleton u).prod (box_finite u R))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, _, huv⟩
    exact Set.mem_iUnion₂.mpr ⟨u, hu, rfl, rad_le_of_adj (SimpleGraph.Adj.symm (G := spreadGraph d R) huv)⟩
  obtain ⟨e, he, hleast⟩ := Set.exists_min_image edges (fun e => spreadWeight ω e.1 e.2) hfin h
  have hex : ∃ e, ordinaryMinimizer ω P e := ⟨e, he, hleast⟩
  change ∃ e, (if h : ∃ f, ordinaryMinimizer ω P f then some h.choose else none) = some e
  exact ⟨hex.choose, dite_eq_left hex⟩

private theorem ordinaryPrimSites_card_le (ω : SpreadWgt d R) (P : Finset (Site d)) (n : ℕ) :
    (ordinaryPrimSites ω P n).card ≤ P.card + n := by
  induction n with
  | zero => simp [ordinaryPrimSites]
  | succ n ih =>
    rw [ordinaryPrimSites]
    split
    · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ ih)
    · omega

/-- As long as a target in a finite open cluster remains unvisited, its open path
supplies a frontier edge. Each step then stays in that cluster and adds a site. -/
private theorem finite_cluster_forest_connected {ω : SpreadWgt d R} (hω : Function.Injective ω)
    {p : ℝ} {z y : Site d} (hfin : (spreadCluster ω p z).Finite) (hy : y ∈ spreadCluster ω p z) :
    Relation.ReflTransGen (freeForestEdge ω) z y := by
  by_cases hv : ∃ n, y ∈ ordinaryPrimSites ω {z} n
  · obtain ⟨n, hn⟩ := hv
    exact ordinaryPrimSites_connected hω z n y hn
  push Not at hv
  let K := hfin.toFinset
  have hz (n : ℕ) : z ∈ ordinaryPrimSites ω {z} n :=
    ordinaryPrimSites_mono ω {z} (Nat.zero_le n) (Finset.mem_singleton_self z)
  have h (n : ℕ) : ordinaryPrimSites ω {z} n ⊆ K ∧ (ordinaryPrimSites ω {z} n).card = n + 1 := by
    induction n with
    | zero =>
      simp only [ordinaryPrimSites, Finset.singleton_subset_iff, Finset.card_singleton,
        K, Set.Finite.mem_toFinset, Nat.zero_add]
      exact ⟨.refl, trivial⟩
    | succ n ih =>
      obtain ⟨a, ha, b, hb, hab, _⟩ := path_crosses (A := (ordinaryPrimSites ω {z} n : Set (Site d)))
        hy (hz n) (hv n)
      obtain ⟨e, he⟩ := ordinaryPrimNext_exists (ω := ω) ⟨(a, b), ha, hb, hab.1⟩
      have hMin := ordinaryPrimNext_minimizes he
      have hOpen : spreadOpened ω p e.1 e.2 := ⟨hMin.1.2.2, (hMin.2 (a, b) ⟨ha, hb, hab.1⟩).trans hab.2⟩
      have hReach : e.1 ∈ spreadCluster ω p z := hfin.mem_toFinset.mp (ih.1 hMin.1.1)
      have hNew := hfin.mem_toFinset.mpr (hReach.tail hOpen)
      rw [ordinaryPrimSites, he, Finset.card_insert_of_notMem hMin.1.2.1, ih.2]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hNew, ih.1⟩, rfl⟩
  have hTooMany := Finset.card_le_card (h K.card).1
  rw [(h K.card).2] at hTooMany
  omega

private theorem measurableSet_exteriorCluster_eq (W : Set (Site d)) (x : Site d) (K : Set (Site d)) :
    MeasurableSet {ω : SpreadWgt d R | exteriorCriticalCluster ω W x = K} := by
  apply Measurable.setOf
  simp only [Set.ext_iff, exteriorCriticalCluster, Set.mem_ofPred_eq, pathInSet]
  exact .forall fun y => (measurable_const.and (measurable_const.and
    (measurable_reachable (fun u v => measurable_const.and (measurable_const.and
      (measurable_spreadOpened _ u v))) _ _))).iff measurable_const

private theorem exteriorCluster_eq_full {ω : SpreadWgt d R} {U : Finset (Site d)} {z : Site d}
    (hz : z ∉ U) (hClosed : ∀ e, prefixFrontier e U → spreadPc d R < ω e) :
    exteriorCriticalCluster ω (U : Set (Site d))ᶜ z = spreadCluster ω (spreadPc d R : ℝ) z := by
  ext y
  constructor
  · exact fun h => Relation.ReflTransGen.mono (fun _ _ he => he.2.2) _ _ h.2.2
  · have hPath (h : y ∈ spreadCluster ω (spreadPc d R : ℝ) z) :
        y ∉ U ∧ Relation.ReflTransGen (fun a b => a ∉ U ∧ b ∉ U ∧
          spreadOpened ω (spreadPc d R : ℝ) a b) z y := by
      change Relation.ReflTransGen _ z y at h
      induction h with
      | refl => exact ⟨hz, .refl⟩
      | @tail a b _ he ih =>
        have hb : b ∉ U := by
          intro hb
          have hFront : prefixFrontier (⟨s(a, b), he.1⟩ : SpreadBond d R) U :=
            ⟨⟨b, Sym2.mem_mk_right a b, hb⟩, ⟨a, Sym2.mem_mk_left a b, ih.1⟩⟩
          have hle := he.2
          rw [spreadWeight_eq_label ω he.1] at hle
          exact (hClosed _ hFront).not_ge hle
        exact ⟨hb, ih.2.tail ⟨ih.1, hb, he⟩⟩
    exact fun h => ⟨hz, (hPath h).1, (hPath h).2⟩

private theorem exteriorCluster_transport {ω : SpreadWgt d R} {W : Set (Site d)} {x y z : Site d}
    (hxy : y ∈ exteriorCriticalCluster ω W x) :
    z ∈ exteriorCriticalCluster ω W y ↔ z ∈ exteriorCriticalCluster ω W x := by
  let rel := fun a b => a ∈ W ∧ b ∈ W ∧ spreadOpened ω (spreadPc d R : ℝ) a b
  let : Std.Symm rel := ⟨fun _ _ h => ⟨h.2.1, h.1, spreadOpened_symm h.2.2⟩⟩
  have h : Relation.ReflTransGen rel x y := hxy.2.2
  exact ⟨fun hz => ⟨hxy.1, hz.2.1, h.trans hz.2.2⟩,
    fun hz => ⟨hxy.2.1, hz.2.1, (symm h).trans hz.2.2⟩⟩

private theorem measurable_capturedByRim (P K : Finset (Site d)) (rim : Set (Site d)) :
    Measurable fun ω : SpreadWgt d R => capturedByRim ω P K rim := by
  unfold capturedByRim
  exact .exists fun n => ((measurable_of_countable (fun S => (S ∩ K).Nonempty)).comp
    (measurable_ordinaryPrimSites_from P n)).and (.forall fun j => measurable_const.imp
      ((measurable_of_countable (fun S : Finset (Site d) => Disjoint (S : Set (Site d)) rim)).comp
        (measurable_ordinaryPrimSites_from P j)))

private theorem ordinaryPrimSites_subset_before_rim {ω : SpreadWgt d R} {P : Finset (Site d)}
    {Q : Set (Site d)} (hP : (P : Set (Site d)) ⊆ Q) {n : ℕ}
    (hRim : ∀ j < n, Disjoint (ordinaryPrimSites ω P j : Set (Site d)) (cubeRim R Q)) :
    (ordinaryPrimSites ω P n : Set (Site d)) ⊆ Q := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    have hInside := ih (fun j hj => hRim j (Nat.lt_succ_of_lt hj))
    rw [ordinaryPrimSites]
    cases he : ordinaryPrimNext ω (ordinaryPrimSites ω P n) with
    | none => exact hInside
    | some e =>
      have hm := (ordinaryPrimNext_minimizes he).1
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · by_contra hOut
        exact Set.disjoint_left.mp (hRim n (Nat.lt_succ_self _)) hm.1
          ⟨hInside hm.1, e.2, hOut, hm.2.2⟩
      · exact hInside hv

private theorem capturedByRim_stable {ω ω' : SpreadWgt d R} {P P' K : Finset (Site d)}
    {Q : Set (Site d)} (hP : (P : Set (Site d)) ⊆ Q) (hP' : Disjoint Q (P' : Set (Site d)))
    (hEq : Set.EqOn ω ω' (cubeBonds R ((P ∪ P' : Finset (Site d)) : Set (Site d)))ᶜ)
    (hCap : capturedByRim ω P K (cubeRim R Q)) : capturedByRim ω' P K (cubeRim R Q) := by
  obtain ⟨n, hHit, hRim⟩ := hCap
  have ht (j : ℕ) (hj : j ≤ n) : ordinaryPrimSites ω P j = ordinaryPrimSites ω' P j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < n := hj
      have hInside := ordinaryPrimSites_subset_before_rim hP (fun t ht => hRim t (ht.trans hj'))
      have hNext : ordinaryPrimNext ω (ordinaryPrimSites ω P j) =
          ordinaryPrimNext ω' (ordinaryPrimSites ω P j) := by
        apply ordinaryPrimNext_congr
        intro e he
        have hu := hInside he.1
        have hv : e.2 ∈ Q := by
          by_contra hv
          exact Set.disjoint_left.mp (hRim j hj') he.1 ⟨hu, e.2, hv, he.2.2⟩
        have hExt : (⟨s(e.1, e.2), he.2.2⟩ : SpreadBond d R) ∉
            cubeBonds R ((P ∪ P' : Finset (Site d)) : Set (Site d)) := by
          intro hi
          rcases Finset.mem_union.mp (hi _ (Sym2.mem_mk_right _ _)) with hvP | hvP'
          · exact he.2.1 (ordinaryPrimSites_mono ω P (Nat.zero_le j) hvP)
          · exact Set.disjoint_left.mp hP' hv hvP'
        rw [spreadWeight_eq_label ω he.2.2, spreadWeight_eq_label ω' he.2.2, hEq hExt]
      rw [ordinaryPrimSites, ordinaryPrimSites, ← ih hj'.le, hNext]
  exact ⟨n, ht n le_rfl ▸ hHit, fun j hj => ht j hj.le ▸ hRim j hj⟩

private theorem captures_same_cluster {ω : SpreadWgt d R} {P K L : Finset (Site d)}
    {Q : Set (Site d)} {a b : Site d} (hP : (P : Set (Site d)) ⊆ Q)
    (hPK : Disjoint P K) (hPL : Disjoint P L)
    (hK : (K : Set (Site d)) = spreadCluster ω (spreadPc d R : ℝ) a)
    (hL : (L : Set (Site d)) = spreadCluster ω (spreadPc d R : ℝ) b)
    (hOutK : ∃ y ∈ K, y ∉ Q) (hOutL : ∃ y ∈ L, y ∉ Q)
    (hCapK : capturedByRim ω P K (cubeRim R Q))
    (hCapL : capturedByRim ω P L (cubeRim R Q)) : K = L := by
  have hOrdered {A B : Finset (Site d)} {a b : Site d}
      (hA : (A : Set (Site d)) = spreadCluster ω (spreadPc d R : ℝ) a)
      (hB : (B : Set (Site d)) = spreadCluster ω (spreadPc d R : ℝ) b)
      (hPB : Disjoint P B) (hOut : ∃ y ∈ A, y ∉ Q)
      {n m : ℕ} (hn : (ordinaryPrimSites ω P n ∩ A).Nonempty)
      (hm : (ordinaryPrimSites ω P m ∩ B).Nonempty)
      (hFirst : ∀ j < m, ¬ (ordinaryPrimSites ω P j ∩ B).Nonempty)
      (hRim : ∀ j < m, Disjoint (ordinaryPrimSites ω P j : Set (Site d)) (cubeRim R Q))
      (hle : n ≤ m) : A = B := by
    let : Std.Symm (spreadOpened ω (spreadPc d R : ℝ)) := ⟨fun _ _ => spreadOpened_symm⟩
    have hTogether {z : Site d} (hzA : z ∈ A) (hzB : z ∈ B) : A = B := by
      have ha : z ∈ spreadCluster ω (spreadPc d R : ℝ) a := hA ▸ hzA
      have hb : z ∈ spreadCluster ω (spreadPc d R : ℝ) b := hB ▸ hzB
      apply Finset.coe_injective
      rw [hA, hB]
      exact Set.ext fun y => ⟨fun hy => hb.trans ((symm ha).trans hy),
        fun hy => ha.trans ((symm hb).trans hy)⟩
    cases m with
    | zero => exact (Finset.disjoint_left.mp hPB (Finset.mem_inter.mp hm.choose_spec).1
        (Finset.mem_inter.mp hm.choose_spec).2).elim
    | succ m =>
      have hstep := hFirst m (Nat.lt_succ_self _)
      rw [ordinaryPrimSites] at hm
      cases he : ordinaryPrimNext ω (ordinaryPrimSites ω P m) with
      | none => exact (hstep (by simpa only [he] using hm)).elim
      | some e =>
        simp only [he] at hm
        have hNew : e.2 ∈ B := by
          obtain ⟨v, hv⟩ := hm
          obtain ⟨hvS, hvB⟩ := Finset.mem_inter.mp hv
          rcases Finset.mem_insert.mp hvS with rfl | hvS
          · exact hvB
          · exact (hstep ⟨v, Finset.mem_inter.mpr ⟨hvS, hvB⟩⟩).elim
        have hMin := ordinaryPrimNext_minimizes he
        have hHeavy : (spreadPc d R : ℝ) < spreadWeight ω e.1 e.2 := by
          by_contra h
          have hb : e.2 ∈ spreadCluster ω (spreadPc d R : ℝ) b := hB ▸ hNew
          have ha := hb.tail (spreadOpened_symm ⟨hMin.1.2.2, le_of_not_gt h⟩)
          have haB : e.1 ∈ (B : Set (Site d)) := hB.symm ▸ ha
          exact hstep ⟨e.1, Finset.mem_inter.mpr ⟨hMin.1.1, haB⟩⟩
        obtain ⟨z, hz⟩ := hn
        obtain ⟨hzS, hzA⟩ := Finset.mem_inter.mp hz
        have hNoPrevious (hzPrev : z ∈ ordinaryPrimSites ω P m) : False := by
          obtain ⟨y, hyA, hyOut⟩ := hOut
          have hS := ordinaryPrimSites_subset_before_rim hP (fun j hj => hRim j (Nat.lt_succ_of_lt hj))
          have hz' : z ∈ spreadCluster ω (spreadPc d R : ℝ) a := hA ▸ hzA
          have hy' : y ∈ spreadCluster ω (spreadPc d R : ℝ) a := hA ▸ hyA
          obtain ⟨u, hu, v, hv, huv, _⟩ := path_crosses ((symm hz').trans hy') hzPrev
            (fun h => hyOut (hS h))
          exact hHeavy.not_ge ((hMin.2 (u, v) ⟨hu, hv, huv.1⟩).trans huv.2)
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · rw [ordinaryPrimSites, he] at hzS
          rcases Finset.mem_insert.mp hzS with rfl | hzPrev
          · exact hTogether hzA hNew
          · exact (hNoPrevious hzPrev).elim
        · exact (hNoPrevious (ordinaryPrimSites_mono ω P (Nat.lt_succ_iff.mp hlt) hzS)).elim
  have firstHit {A : Finset (Site d)} (hCap : capturedByRim ω P A (cubeRim R Q)) :
      ∃ n, (ordinaryPrimSites ω P n ∩ A).Nonempty ∧
        (∀ j < n, ¬ (ordinaryPrimSites ω P j ∩ A).Nonempty) ∧
        ∀ j < n, Disjoint (ordinaryPrimSites ω P j : Set (Site d)) (cubeRim R Q) := by
    obtain ⟨n, hn, hRim⟩ := hCap
    have hex : ∃ j, (ordinaryPrimSites ω P j ∩ A).Nonempty := ⟨n, hn⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj,
      fun j hj => hRim j (hj.trans_le (Nat.find_min' hex hn))⟩
  obtain ⟨n, hn, hnFirst, hnRim⟩ := firstHit hCapK
  obtain ⟨m, hm, hmFirst, hmRim⟩ := firstHit hCapL
  rcases le_total n m with h | h
  · exact hOrdered hK hL hPL hOutK hn hm hmFirst hmRim h
  · exact (hOrdered hL hK hPK hOutL hm hn hnFirst hnRim h).symm

private abbrev CompletedRecord (d : ℕ) := ℕ × (ℕ → (Site d × Site d) × ℝ)

private def recordedSites (o : Site d) (record : CompletedRecord d) : ℕ → Finset (Site d)
  | 0 => {o}
  | j + 1 => insert (record.2 j).1.2 (recordedSites o record j)

private theorem measurable_recordedSites (o : Site d) (j : ℕ) : Measurable (fun r => recordedSites o r j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact (measurable_of_countable (fun p : Site d × Finset (Site d) => insert p.1 p.2)).comp
      ((measurable_snd.comp (measurable_fst.comp
        ((measurable_pi_apply j).comp measurable_snd))).prodMk ih)

private theorem recordedSites_eq {ω : SpreadWgt d R} {o : Site d} {ℓ : ℝ} {m lambdaP n : ℕ}
    (hStep : completionStep ω o ℓ m lambdaP = some n) {j : ℕ} (hj : j ≤ n) :
    recordedSites o (completionRecord ω o ℓ m lambdaP) j = ordinaryPrimSites ω {o} j := by
  induction j with
  | zero => simp [recordedSites, ordinaryPrimSites]
  | succ j ih =>
    have hj' : j < n := hj
    rw [recordedSites, ih hj'.le, completionRecord, hStep]
    simp only [ite_eq_left hj']
    rw [ordinaryWinner, ordinaryPrimSites]
    cases he : ordinaryPrimNext ω (ordinaryPrimSites ω {o} j) with
    | none => exact Finset.insert_eq_of_mem (ordinaryPrimSites_mono ω {o} (Nat.zero_le j) (by simp [ordinaryPrimSites]))
    | some e => rfl

private def recordedEarlySites (o : Site d) (record : CompletedRecord d) (j : ℕ) : Finset (Site d) :=
  if j = 0 then ∅ else recordedSites o record (j - 1)

private theorem recordedEarlySites_eq {ω : SpreadWgt d R} {o : Site d} {ℓ : ℝ} {m lambdaP n t : ℕ}
    (hStep : completionStep ω o ℓ m lambdaP = some n) (ht : t ≤ n + 1) :
    recordedEarlySites o (completionRecord ω o ℓ m lambdaP) t = firstOrdinarySites ω o t := by
  unfold recordedEarlySites firstOrdinarySites
  split_ifs
  · rfl
  · exact recordedSites_eq hStep (by omega)

private def recordedComparison (o : Site d) (record : CompletedRecord d) (e : SpreadBond d R) : ℕ → ℝ
  | 0 => (spreadPc d R : ℝ)
  | j + 1 => if prefixFrontier e (recordedSites o record j) then (record.2 j).2 else 0

private def recordedThreshold (o : Site d) (record : CompletedRecord d) (n : ℕ)
    (e : SpreadBond d R) : unitInterval :=
  if prefixFrontier e (recordedSites o record n) then
    Set.projIcc 0 1 zero_le_one ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (recordedComparison o record e))
  else 0

private theorem measurable_recordedThreshold (o : Site d) (n : ℕ) (e : SpreadBond d R) :
    Measurable (fun r => recordedThreshold o r n e) := by
  have hFront (j : ℕ) : Measurable (fun r : CompletedRecord d => prefixFrontier e (recordedSites o r j)) :=
    (measurable_of_countable (prefixFrontier e)).comp (measurable_recordedSites o j)
  refine ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
    (Finset.measurable_range_sup'' fun j _ => ?_)).ite (hFront n).setOf measurable_const
  cases j with
  | zero => exact measurable_const
  | succ j =>
    exact (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)).ite (hFront j).setOf measurable_const

private theorem recordedThreshold_eq {ω : SpreadWgt d R} {o : Site d} {ℓ : ℝ} {m lambdaP n : ℕ}
    (hStep : completionStep ω o ℓ m lambdaP = some n) (e : SpreadBond d R) :
    recordedThreshold o (completionRecord ω o ℓ m lambdaP) n e = completionThreshold ω o n e := by
  let record := completionRecord ω o ℓ m lambdaP
  let s := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (recordedComparison o record e)
  have hcmp (j : ℕ) (hj : j < n) : recordedComparison o record e (j + 1) =
      if prefixFrontier e (ordinaryPrimSites ω {o} j) then (ordinaryWinner ω o j).2 else 0 := by
    dsimp only [recordedComparison, record]
    rw [recordedSites_eq hStep hj.le]
    simp [completionRecord, hStep, hj]
  have hs {a : ℝ} (ha : 0 ≤ a) : s ≤ a ↔ (spreadPc d R : ℝ) ≤ a ∧
      ∀ j < n, prefixFrontier e (ordinaryPrimSites ω {o} j) → (ordinaryWinner ω o j).2 ≤ a := by
    simp only [s, Finset.sup'_le_iff, Finset.mem_range]
    refine ⟨fun h => ⟨h 0 (Nat.zero_lt_succ _), fun j hj hF => ?_⟩, ?_⟩
    · simpa only [hcmp j hj, ite_eq_left hF] using h (j + 1) (Nat.succ_lt_succ hj)
    · rintro ⟨hpc, h⟩ (j | j) hj
      · exact hpc
      · rw [hcmp j (Nat.lt_of_succ_lt_succ hj)]
        split
        · exact h j (Nat.lt_of_succ_lt_succ hj) (by assumption)
        · exact ha
  have hNonneg : 0 ≤ s := (spreadPc d R).property.1.trans
    (Finset.le_sup' (f := recordedComparison o record e) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
  have hLeOne := (hs zero_le_one).mpr ⟨(spreadPc d R).property.2,
    fun j _ _ => (ordinaryWinner_label_mem ω o j).2⟩
  unfold recordedThreshold
  rw [recordedSites_eq hStep le_rfl]
  by_cases hF : prefixFrontier e (ordinaryPrimSites ω {o} n)
  · rw [ite_eq_left hF, Set.projIcc_of_mem zero_le_one (show s ∈ unitInterval from ⟨hNonneg, hLeOne⟩)]
    apply Subtype.ext
    change s = (completionThreshold ω o n e : ℝ)
    apply le_antisymm
    · exact (hs (completionThreshold ω o n e).property.1).mpr
        ((completionThreshold_le_iff (completionThreshold ω o n e).property.1 e).mp le_rfl hF)
    · exact (completionThreshold_le_iff hNonneg e).mpr (fun _ => (hs hNonneg).mp le_rfl)
  · simp [hF, completionThreshold]

private theorem measurable_countable_branch {Ω I V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [Countable I] {index : Ω → I} (hIndex : ∀ i, MeasurableSet {ω | index ω = i})
    {f : I → Ω → V} (hf : ∀ i, Measurable (f i)) : Measurable (fun ω => f (index ω) ω) := by
  intro s hs
  have heq : (fun ω => f (index ω) ω) ⁻¹' s = ⋃ i, {ω | index ω = i} ∩ (f i ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  rw [heq]
  exact .iUnion fun i => (hIndex i).inter (hf i hs)

private theorem measurable_completionRecord (o : Site d) (ℓ : ℝ) (m lambdaP : ℕ) :
    Measurable (fun ω : SpreadWgt d R => completionRecord ω o ℓ m lambdaP) := by
  have hStep (n : ℕ) : MeasurableSet {ω : SpreadWgt d R | completionStep ω o ℓ m lambdaP = some n} := by
    apply Measurable.setOf
    simp_rw [completionStep_eq_some_iff]
    exact (measurable_completionCandidate o ℓ m lambdaP n).and (.forall fun j =>
      measurable_const.imp (measurable_completionCandidate o ℓ m lambdaP j).not)
  have hWinner (j : ℕ) : Measurable (fun ω : SpreadWgt d R => ordinaryWinner ω o j) := by
    refine ((measurable_of_countable (fun e : Option (Site d × Site d) => e.getD (o, o))).comp
      (measurable_ordinaryPrimNext (measurable_ordinaryPrimSites o j))).prodMk ?_
    exact measurable_of_Iic fun a => (measurable_ordinaryWinner_le o j a).setOf
  let f (i : Option ℕ) (ω : SpreadWgt d R) : CompletedRecord d := match i with
    | none => (0, fun _ => ((o, o), 0))
    | some n => (n + 1, fun j => if j < n then ordinaryWinner ω o j else ((o, o), 0))
  refine measurable_countable_branch (index := fun ω => completionStep ω o ℓ m lambdaP) (f := f) ?_ ?_
  · intro i
    cases i with
    | some n => exact hStep n
    | none =>
      have heq : {ω : SpreadWgt d R | completionStep ω o ℓ m lambdaP = none} =
          (⋃ n, {ω | completionStep ω o ℓ m lambdaP = some n})ᶜ := by
        ext ω
        cases he : completionStep ω o ℓ m lambdaP <;> simp [he]
      rw [heq]
      exact (MeasurableSet.iUnion hStep).compl
  · intro i
    cases i with
    | none => exact measurable_const
    | some n =>
      refine measurable_const.prodMk (measurable_pi_iff.mpr fun j => ?_)
      by_cases hj : j < n
      · simpa only [f, ite_eq_left hj] using hWinner j
      · simp only [ite_eq_right hj]; exact measurable_const

private abbrev CompletionShape (d : ℕ) := ℕ × Finset (Site d) × Finset (Site d)

private def completionStratum (o : Site d) (ℓ : ℝ) (m lambdaP : ℕ)
    (η energyBound β : ℝ) (shape : CompletionShape d) : Set (SpreadWgt d R) :=
  let (n, P, G) := shape
  {ω | completedInHalfCube ω o ℓ m lambdaP n ∧ ordinaryPrimSites ω {o} n = P ∧
    P \ firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊ = G ∧ energy 2 G ≤ energyBound * (m : ℝ) ∧
    ∀ e : SpreadBond d R, bondAcross e (G : Set (Site d)) (P : Set (Site d))ᶜ →
      (completionThreshold ω o n e : ℝ) ≤ (spreadPc d R : ℝ) + β / Real.sqrt m}

private theorem completionStratum_subset_good {o : Site d} {ℓ : ℝ} {m lambdaP : ℕ}
    {η energyBound β : ℝ} {shape : CompletionShape d} :
    completionStratum o ℓ m lambdaP η energyBound β shape ⊆ goodCompletion (R := R) o ℓ m lambdaP η energyBound β := by
  rcases shape with ⟨n, P, G⟩
  rintro ω ⟨h, rfl, rfl, hEnergy, hThreshold⟩
  exact ⟨n, h, hEnergy, hThreshold⟩

private theorem completionStratum_record {o : Site d} {ℓ : ℝ} {m lambdaP : ℕ}
    {η energyBound β : ℝ} (hη : η ≤ 1) (shape : CompletionShape d) :
    ∃ T : Set (CompletedRecord d), MeasurableSet T ∧
      completionStratum (R := R) o ℓ m lambdaP η energyBound β shape =
        (fun ω => completionRecord ω o ℓ m lambdaP) ⁻¹' T := by
  rcases shape with ⟨n, P, G⟩
  let t := ⌊η * (m : ℝ)⌋₊
  let T : Set (CompletedRecord d) := {r | r.1 = n + 1 ∧
    ((P : Set (Site d)) ⊆ box o ⌊ℓ / 2⌋₊ ∧ m ≤ P.card ∧ P.card ≤ lambdaP * m) ∧
    recordedSites o r n = P ∧ P \ recordedEarlySites o r t = G ∧ energy 2 G ≤ energyBound * (m : ℝ) ∧
    ∀ e : SpreadBond d R, bondAcross e (G : Set (Site d)) (P : Set (Site d))ᶜ →
      (recordedThreshold o r n e : ℝ) ≤ (spreadPc d R : ℝ) + β / Real.sqrt m}
  have hT : MeasurableSet T := by
    have hEarly : Measurable (fun r => recordedEarlySites o r t) := by
      unfold recordedEarlySites
      split
      · exact measurable_const
      · exact measurable_recordedSites _ _
    apply Measurable.setOf
    exact ((measurable_of_countable (fun k : ℕ => k = n + 1)).comp measurable_fst).and
      (measurable_const.and (((measurable_of_countable (fun S : Finset (Site d) => S = P)).comp
        (measurable_recordedSites o n)).and (((measurable_of_countable
          (fun S : Finset (Site d) => P \ S = G)).comp hEarly).and (measurable_const.and
          (.forall fun e => measurable_const.imp ((continuous_subtype_val.measurable.comp
            (measurable_recordedThreshold o n e)).le' measurable_const))))))
  refine ⟨T, hT, Set.ext fun ω => ?_⟩
  have hn : (completionRecord ω o ℓ m lambdaP).1 = n + 1 ↔
      completionStep ω o ℓ m lambdaP = some n := by
    unfold completionRecord
    cases he : completionStep ω o ℓ m lambdaP <;> simp
  have hEarlyBound (h : completionStep ω o ℓ m lambdaP = some n) : t ≤ n + 1 := by
    have hMul := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) m) hη
    exact ((Nat.floor_mono hMul).trans_eq (Nat.floor_natCast m)).trans
      ((completionStep_eq_some_iff ..).mp h).1.1
  constructor
  · rintro ⟨⟨hStep, hHalf⟩, hP, hG, hEnergy, hThreshold⟩
    refine ⟨hn.mpr hStep, hP ▸ hHalf, (recordedSites_eq hStep le_rfl).trans hP, ?_, hEnergy, ?_⟩
    · rw [recordedEarlySites_eq hStep (hEarlyBound hStep), hG]
    · exact fun e he => recordedThreshold_eq hStep e ▸ hThreshold e he
  · rintro ⟨hCount, hHalf, hP, hG, hEnergy, hThreshold⟩
    have hStep := hn.mp hCount
    rw [recordedSites_eq hStep le_rfl] at hP
    refine ⟨⟨hStep, hP.symm ▸ hHalf⟩, hP, ?_, hEnergy, ?_⟩
    · exact (recordedEarlySites_eq hStep (hEarlyBound hStep)) ▸ hG
    · exact fun e he => recordedThreshold_eq hStep e ▸ hThreshold e he

private theorem measurableSet_completionStratum {o : Site d} {ℓ : ℝ} {m lambdaP : ℕ}
    {η energyBound β : ℝ} (hη : η ≤ 1) (shape : CompletionShape d) :
    MeasurableSet (completionStratum (R := R) o ℓ m lambdaP η energyBound β shape) := by
  obtain ⟨T, hT, hEq⟩ := completionStratum_record hη (R := R) (o := o) (ℓ := ℓ)
    (m := m) (lambdaP := lambdaP) (energyBound := energyBound) (β := β) shape
  rw [hEq]
  exact measurable_completionRecord o ℓ m lambdaP hT

private theorem labelInfo_le (E : Set (SpreadBond d R)) :
    labelInfo E ≤ (inferInstance : MeasurableSpace (SpreadWgt d R)) :=
  iSup₂_le fun e _ => (measurable_pi_apply e).comap_le

private theorem measurable_labelInfo {Y : Type*} [MeasurableSpace Y] {E : Set (SpreadBond d R)}
    {f : SpreadWgt d R → Y} (hf : Measurable f)
    (hStable : ∀ ⦃ω ω'⦄, Set.EqOn ω ω' E → f ω = f ω') :
    @Measurable _ _ (labelInfo E) _ f := by
  intro A hA
  refine measurableSet_labelInfo (hf hA) (fun ω ω' hEq h => ?_)
  change f ω' ∈ A
  rw [← hStable hEq]
  exact h

private theorem labelInfo_union (E F : Set (SpreadBond d R)) :
    labelInfo (E ∪ F) = labelInfo E ⊔ labelInfo F := by
  unfold labelInfo
  exact iSup_union

private theorem spreadLaw_indep_labels {E F : Set (SpreadBond d R)} (h : Disjoint E F) :
    Indep (labelInfo E) (labelInfo F) (spreadLaw d R) :=
  indep_iSup_of_disjoint (fun e => (measurable_pi_apply e).comap_le)
    (iIndepFun_infinitePi (P := fun _ : SpreadBond d R => (volume : Measure unitInterval))
      (X := fun _ u => u) (fun _ => measurable_id)).iIndep h

private theorem spreadLaw_real_inter {E F : Set (SpreadBond d R)} {A B : Set (SpreadWgt d R)}
    (h : Disjoint E F) (hA : MeasurableSet[labelInfo E] A) (hB : MeasurableSet[labelInfo F] B) :
    (spreadLaw d R).real (A ∩ B) = (spreadLaw d R).real A * (spreadLaw d R).real B := by
  exact (congrArg ENNReal.toReal ((Indep_iff ..).mp (spreadLaw_indep_labels h) A B hA hB)).trans
    ENNReal.toReal_mul

private theorem rectangle_labelInfo {E : Set (SpreadBond d R)} {I : Finset (SpreadBond d R)}
    {B : SpreadBond d R → Set unitInterval} (hI : (I : Set (SpreadBond d R)) ⊆ E)
    (hB : ∀ e ∈ I, MeasurableSet (B e)) : MeasurableSet[labelInfo E] (Set.pi (↑I) B) := by
  apply measurableSet_labelInfo (.pi I.countable_toSet hB)
  intro ω ω' hEq h e he
  exact hEq (hI he) ▸ h e he

private theorem rectangle_real (μ : SpreadBond d R → Measure unitInterval)
    [∀ e, IsProbabilityMeasure (μ e)] (I : Finset (SpreadBond d R)) (B : SpreadBond d R → Set unitInterval)
    (hB : ∀ e ∈ I, MeasurableSet (B e)) :
    (Measure.infinitePi μ).real (Set.pi (↑I) B) = ∏ e ∈ I, (μ e).real (B e) := by
  rw [Measure.real, Measure.infinitePi_pi _ hB, ENNReal.toReal_prod]
  rfl

private theorem eq_measure_on_labels {μ ν : Measure (SpreadWgt d R)} [IsFiniteMeasure μ]
    {E : Set (SpreadBond d R)} (hRect : ∀ I : Finset (SpreadBond d R), (I : Set _) ⊆ E →
      ∀ B : SpreadBond d R → Set unitInterval, (∀ e ∈ I, MeasurableSet (B e)) →
        μ (Set.pi (↑I) B) = ν (Set.pi (↑I) B)) {A : Set (SpreadWgt d R)}
    (hA : MeasurableSet[labelInfo E] A) : μ A = ν A := by
  let m (e : SpreadBond d R) := MeasurableSpace.comap (fun ω : SpreadWgt d R => ω e) inferInstance
  let rectangles := piiUnionInter (fun e => {S | MeasurableSet[m e] S}) E
  have hTrim : μ.trim (labelInfo_le E) = ν.trim (labelInfo_le E) := by
    apply Measure.ext_of_generateFrom_of_iUnion rectangles (fun _ => Set.univ)
    · exact (generateFrom_piiUnionInter_measurableSet m E).symm
    · exact isPiSystem_piiUnionInter _ (fun e => @MeasurableSpace.isPiSystem_measurableSet _ (m e)) _
    · exact @Set.iUnion_const (SpreadWgt d R) ℕ inferInstance Set.univ
    · intro i
      exact ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩
    · intro i; exact measure_ne_top _ _
    · rintro S ⟨I, hI, s, hs, rfl⟩
      have hx (e : I) : ∃ B : Set unitInterval, MeasurableSet B ∧
          (fun ω : SpreadWgt d R => ω e) ⁻¹' B = s e :=
        MeasurableSpace.measurableSet_comap.mp (hs e e.property)
      choose B hB hEq using hx
      let B' (e : SpreadBond d R) := if he : e ∈ I then B ⟨e, he⟩ else Set.univ
      have hRectEq : (⋂ e ∈ I, s e) = Set.pi (↑I) B' := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_pi, Finset.mem_coe]
        exact forall_congr' fun e => forall_congr' fun he => by
          rw [← hEq ⟨e, he⟩]; simp [B', he]
      have hB' e (he : e ∈ I) : MeasurableSet (B' e) := by simpa [B', he] using hB ⟨e, he⟩
      rw [hRectEq, trim_measurableSet_eq _ (rectangle_labelInfo hI hB'),
        trim_measurableSet_eq _ (rectangle_labelInfo hI hB')]
      exact hRect I hI B' hB'
  rw [← trim_measurableSet_eq (labelInfo_le E) hA, hTrim, trim_measurableSet_eq _ hA]

/-- Generate the continuation from fresh uniforms. The capture event only needs
labels outside the internal bonds of the completed prefixes. -/
private def continueLabel (U : Finset (Site d)) (threshold : SpreadWgt d R)
    (e : SpreadBond d R) (u : unitInterval) : unitInterval :=
  if e ∈ cubeBonds R (U : Set (Site d)) then 0
  else if prefixFrontier e U then Icc.convexComb (threshold e) 1 u else u

private theorem measurable_affine_label {Ω : Type*} [MeasurableSpace Ω] {a u : Ω → unitInterval}
    (ha : Measurable a) (hu : Measurable u) :
    Measurable (fun ω => Icc.convexComb (a ω) 1 (u ω)) := by
  have ha' := continuous_subtype_val.measurable.comp ha
  have hu' := continuous_subtype_val.measurable.comp hu
  exact ((measurable_const.sub hu').mul ha' |>.add (hu'.mul_const (1 : ℝ))).subtype_mk

private theorem measurable_continueLabels {U : Finset (Site d)} {θ : SpreadWgt d R → SpreadWgt d R}
    (hθ : Measurable θ) : Measurable (fun p : SpreadWgt d R × SpreadWgt d R =>
      fun e => continueLabel U (θ p.1) e (p.2 e)) := by
  apply measurable_pi_iff.mpr
  intro e
  unfold continueLabel
  split
  · exact measurable_const
  · split
    · exact measurable_affine_label ((measurable_pi_apply e).comp (hθ.comp measurable_fst))
        ((measurable_pi_apply e).comp measurable_snd)
    · exact (measurable_pi_apply e).comp measurable_snd

private theorem continuationLaw_eq_map (U : Finset (Site d)) (θ : SpreadWgt d R) :
    captureContinuationLaw R U (fun _ => 0) θ =
      (spreadLaw d R).map (fun fresh e => continueLabel U θ e (fresh e)) := by
  unfold spreadLaw
  rw [Measure.infinitePi_map_pi _ (f := continueLabel U θ) (fun e => by
    unfold continueLabel; split <;> [exact measurable_const; split]
    · exact Icc.continuous_convexComb _ _ |>.measurable
    · exact measurable_id)]
  unfold captureContinuationLaw
  dsimp only
  apply congrArg (fun f : SpreadBond d R → Measure unitInterval => Measure.infinitePi f)
  funext e
  unfold continueLabel cubeBonds
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  by_cases he : ∀ x ∈ e.val, x ∈ U
  · simp only [ite_eq_left he, Measure.map_const, measure_univ, one_smul]
  · by_cases hf : prefixFrontier e U
    · simp [he, hf]
    · simp only [ite_eq_right he, ite_eq_right hf]
      change (volume : Measure unitInterval) = (volume : Measure unitInterval).map id
      rw [Measure.map_id]

private local instance continuationLaw_probability (U : Finset (Site d)) (θ : SpreadWgt d R) :
    IsProbabilityMeasure (captureContinuationLaw R U (fun _ => 0) θ) := by
  rw [continuationLaw_eq_map]
  have hf : Measurable (fun fresh : SpreadWgt d R => fun e => continueLabel U θ e (fresh e)) :=
    (measurable_continueLabels (θ := fun _ => θ) measurable_const).comp (measurable_prodMk_left (x := θ))
  exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

private def continuationMixture (μ : Measure (SpreadWgt d R)) (U : Finset (Site d))
    (θ : SpreadWgt d R → SpreadWgt d R) : Measure (SpreadWgt d R) :=
  (μ.prod (spreadLaw d R)).map (fun p e => continueLabel U (θ p.1) e (p.2 e))

private theorem continuationMixture_apply (μ : Measure (SpreadWgt d R)) (U : Finset (Site d))
    {θ : SpreadWgt d R → SpreadWgt d R} (hθ : Measurable θ) {A : Set (SpreadWgt d R)}
    (hA : MeasurableSet A) : (continuationMixture μ U θ).real A =
      ∫ ω, (captureContinuationLaw R U (fun _ => 0) (θ ω)).real A ∂μ := by
  let f := fun p : SpreadWgt d R × SpreadWgt d R => fun e => continueLabel U (θ p.1) e (p.2 e)
  have hf : Measurable f := measurable_continueLabels hθ
  have hMap (ω : SpreadWgt d R) : (spreadLaw d R) (Prod.mk ω ⁻¹' (f ⁻¹' A)) =
      captureContinuationLaw R U (fun _ => 0) (θ ω) A := by
    rw [continuationLaw_eq_map]
    exact (Measure.map_apply (f := f ∘ Prod.mk ω) (hf.comp measurable_prodMk_left) hA).symm
  have hMeas := measurable_measure_prodMk_left (ν := spreadLaw d R) (hf hA)
  unfold continuationMixture
  rw [Measure.real, Measure.map_apply hf hA, Measure.prod_apply (hf hA), ← integral_toReal hMeas.aemeasurable]
  · simp_rw [hMap, Measure.real]
  · exact ae_of_all _ fun _ => measure_lt_top _ _

private theorem integrable_continuation_real (μ : Measure (SpreadWgt d R)) [IsFiniteMeasure μ]
    (U : Finset (Site d)) {θ : SpreadWgt d R → SpreadWgt d R} (hθ : Measurable θ)
    {A : Set (SpreadWgt d R)} (hA : MeasurableSet A) :
    Integrable (fun ω => (captureContinuationLaw R U (fun _ => 0) (θ ω)).real A) μ := by
  let f := fun p : SpreadWgt d R × SpreadWgt d R => fun e => continueLabel U (θ p.1) e (p.2 e)
  have hf : Measurable f := measurable_continueLabels hθ
  have hm : Measurable (fun ω => (captureContinuationLaw R U (fun _ => 0) (θ ω)).real A) := by
    convert (measurable_measure_prodMk_left (ν := spreadLaw d R) (hf hA)).ennreal_toReal using 1
    funext ω
    rw [Measure.real, continuationLaw_eq_map]
    exact congrArg ENNReal.toReal (Measure.map_apply (f := f ∘ Prod.mk ω)
      (hf.comp measurable_prodMk_left) hA)
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private theorem continuationLaw_rectangle (U : Finset (Site d)) (θ : SpreadWgt d R)
    (I : Finset (SpreadBond d R)) (B : SpreadBond d R → Set unitInterval)
    (hB : ∀ e ∈ I, MeasurableSet (B e)) :
    (captureContinuationLaw R U (fun _ => 0) θ).real (Set.pi (↑I) B) =
      ∏ e ∈ I, (volume : Measure unitInterval).real (continueLabel U θ e ⁻¹' B e) := by
  have hMeas (e : SpreadBond d R) : Measurable (continueLabel U θ e) := by
    unfold continueLabel
    split
    · exact measurable_const
    · split
      · exact (Icc.continuous_convexComb _ _).measurable
      · exact measurable_id
  have hf : Measurable (fun fresh : SpreadWgt d R => fun e => continueLabel U θ e (fresh e)) :=
    measurable_pi_iff.mpr fun e => (hMeas e).comp (measurable_pi_apply e)
  rw [continuationLaw_eq_map, map_measureReal_apply hf (.pi I.countable_toSet hB)]
  exact rectangle_real _ I _ (fun e he => hMeas e (hB e he))

private theorem exteriorCluster_stable {ω ω' : SpreadWgt d R} {W : Set (Site d)}
    (hEq : Set.EqOn ω ω' (cubeBonds R W)) (z : Site d) :
    exteriorCriticalCluster ω W z = exteriorCriticalCluster ω' W z := by
  have hp (u v : Site d) : (u ∈ W ∧ v ∈ W ∧ spreadOpened ω (spreadPc d R : ℝ) u v) ↔
      (u ∈ W ∧ v ∈ W ∧ spreadOpened ω' (spreadPc d R : ℝ) u v) := by
    refine and_congr_right fun hu => and_congr_right fun hv => and_congr_right fun ha => ?_
    have he : (⟨s(u, v), ha⟩ : SpreadBond d R) ∈ cubeBonds R W := by
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hu
      · exact hv
    rw [spreadWeight_eq_label ω ha, spreadWeight_eq_label ω' ha, hEq he]
  ext y
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨Relation.ReflTransGen.mono (fun u v => (hp u v).mp) _ _,
      Relation.ReflTransGen.mono (fun u v => (hp u v).mpr) _ _⟩

private theorem frontier_of_union {P₁ P₂ : Finset (Site d)} {Q₁ Q₂ : Set (Site d)}
    (hQ : Disjoint Q₁ Q₂) (h₁ : (P₁ : Set (Site d)) ⊆ Q₁ \ cubeRim R Q₁)
    (h₂ : (P₂ : Set (Site d)) ⊆ Q₂ \ cubeRim R Q₂) (e : SpreadBond d R) :
    prefixFrontier e (P₁ ∪ P₂) ↔ prefixFrontier e P₁ ∨ prefixFrontier e P₂ := by
  constructor
  · rintro ⟨⟨u, hu, huU⟩, ⟨v, hv, hvU⟩⟩
    rcases Finset.mem_union.mp huU with hu₁ | hu₂
    · exact Or.inl ⟨⟨u, hu, hu₁⟩, ⟨v, hv, fun h => hvU (Finset.mem_union_left _ h)⟩⟩
    · exact Or.inr ⟨⟨u, hu, hu₂⟩, ⟨v, hv, fun h => hvU (Finset.mem_union_right _ h)⟩⟩
  · rintro (⟨⟨u, hu, hu₁⟩, ⟨v, hv, hv₁⟩⟩ | ⟨⟨u, hu, hu₂⟩, ⟨v, hv, hv₂⟩⟩)
    · have hvQ := mem_cubeBonds_of_interior (h₁ hu₁) hu v hv
      exact ⟨⟨u, hu, Finset.mem_union_left _ hu₁⟩,
        ⟨v, hv, fun h => (Finset.mem_union.mp h).elim hv₁ (fun h₂' => Set.disjoint_left.mp hQ hvQ (h₂ h₂').1)⟩⟩
    · have hvQ := mem_cubeBonds_of_interior (h₂ hu₂) hu v hv
      exact ⟨⟨u, hu, Finset.mem_union_right _ hu₂⟩,
        ⟨v, hv, fun h => (Finset.mem_union.mp h).elim (fun h₁' => Set.disjoint_left.mp hQ (h₁ h₁').1 hvQ) hv₂⟩⟩

private theorem cubeBonds_disjoint {Q₁ Q₂ : Set (Site d)} (h : Disjoint Q₁ Q₂) :
    Disjoint (cubeBonds R Q₁) (cubeBonds R Q₂) := by
  refine Set.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e.val := e.val.inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
  exact Set.disjoint_left.mp h (he u hu) (he' u hu)

private theorem frontiers_in_cube {P : Finset (Site d)} {Q : Set (Site d)}
    (hP : (P : Set (Site d)) ⊆ Q \ cubeRim R Q) {e : SpreadBond d R}
    (he : prefixFrontier e P) : e ∈ cubeBonds R Q := by
  obtain ⟨u, hu, huP⟩ := he.1
  exact mem_cubeBonds_of_interior (hP huP) hu

private def contactPairs (R : ℕ) (G K : Finset (Site d)) : Finset (Site d × Site d) :=
  (G.product K).filter (fun e => spreadAdj R e.1 e.2)

private theorem mem_contactPairs {G K : Finset (Site d)} {e : Site d × Site d} :
    e ∈ contactPairs R G K ↔ e.1 ∈ G ∧ e.2 ∈ K ∧ spreadAdj R e.1 e.2 := by
  rcases e with ⟨a, b⟩
  simp only [contactPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, and_assoc]

private def contactBond {G K : Finset (Site d)} (e : contactPairs R G K) : SpreadBond d R :=
  ⟨s(e.val.1, e.val.2), (mem_contactPairs.mp e.property).2.2⟩

private def contactBonds (R : ℕ) (G K : Finset (Site d)) : Finset (SpreadBond d R) :=
  (contactPairs R G K).attach.image contactBond

private theorem contactBond_across {G K : Finset (Site d)} {e : SpreadBond d R}
    (he : e ∈ contactBonds R G K) : bondAcross e (G : Set (Site d)) (K : Set (Site d)) := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  have h := mem_contactPairs.mp a.property
  exact ⟨⟨a.val.1, Sym2.mem_mk_left _ _, h.1⟩, ⟨a.val.2, Sym2.mem_mk_right _ _, h.2.1⟩⟩

private theorem contactBonds_card {G K : Finset (Site d)} (hGK : Disjoint G K) :
    (contactBonds R G K).card = (contactPairs R G K).card := by
  unfold contactBonds
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro a b h
  apply Subtype.ext
  have hs := Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h)
  rcases hs with he | he
  · exact he
  · exact (Finset.disjoint_left.mp hGK (mem_contactPairs.mp a.property).1
      (by rw [he]; exact (mem_contactPairs.mp b.property).2.1)).elim

private theorem markedContactWeight_eq {G K : Finset (Site d)} (hGK : Disjoint G K) (b : ℝ) :
    markedContactWeight R G (K : Set (Site d)) b = 1 - (1 - b) ^ (contactBonds R G K).card := by
  have heq : {e : Site d × Site d | e.1 ∈ G ∧ e.2 ∈ (K : Set (Site d)) ∧ spreadAdj R e.1 e.2} =
      (contactPairs R G K : Set (Site d × Site d)) := Set.ext fun _ => mem_contactPairs.symm
  rw [markedContactWeight, heq, Set.ncard_coe_finset, contactBonds_card hGK]

private def markEvent (I : Finset (SpreadBond d R)) (b : unitInterval) : Set (SpreadWgt d R) :=
  {ω | ∃ e ∈ I, ω e ≤ b}

private theorem markEvent_real (I : Finset (SpreadBond d R)) (b : unitInterval) :
    (spreadLaw d R).real (markEvent I b) = 1 - (1 - (b : ℝ)) ^ I.card := by
  have hEq : (markEvent I b)ᶜ = Set.pi (↑I) (fun _ => Ioi b) := by
    ext ω
    simp [markEvent, Set.mem_pi]
  have hRect : MeasurableSet (Set.pi (↑I : Set (SpreadBond d R)) (fun _ => Ioi b)) :=
    .pi I.countable_toSet fun _ _ => measurableSet_Ioi
  have hMeas : MeasurableSet (markEvent I b) := MeasurableSet.of_compl (hEq ▸ hRect)
  have h := rectangle_real (fun _ : SpreadBond d R => (volume : Measure unitInterval)) I
    (fun _ => Ioi b) (fun _ _ => measurableSet_Ioi)
  rw [← hEq, measureReal_compl hMeas, probReal_univ] at h
  change 1 - (spreadLaw d R).real (markEvent I b) = _ at h
  simp only [Measure.real, unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr b.property.2),
    Finset.prod_const] at h
  unfold Measure.real
  linarith

private theorem markEvent_info (I : Finset (SpreadBond d R)) (b : unitInterval) :
    MeasurableSet[labelInfo (↑I : Set (SpreadBond d R))] (markEvent I b) := by
  have hEq : (markEvent I b)ᶜ = Set.pi (↑I) (fun _ => Ioi b) := by
    ext ω
    simp [markEvent, Set.mem_pi]
  exact MeasurableSet.of_compl (hEq ▸ rectangle_labelInfo Subset.rfl (fun _ _ => measurableSet_Ioi))

private def historyThreshold (o : Site d) (ℓ : ℝ) (m lambdaP n : ℕ)
    (ω : SpreadWgt d R) (e : SpreadBond d R) : unitInterval :=
  recordedThreshold o (completionRecord ω o ℓ m lambdaP) n e

private theorem measurable_historyThreshold (o : Site d) (ℓ : ℝ) (m lambdaP n : ℕ) :
    Measurable (historyThreshold (R := R) o ℓ m lambdaP n) :=
  measurable_pi_iff.mpr fun e => (measurable_recordedThreshold o n e).comp
    (measurable_completionRecord o ℓ m lambdaP)

private def jointThreshold (o₁ o₂ : Site d) (ℓ : ℝ) (m lambdaP n₁ n₂ : ℕ)
    (ω : SpreadWgt d R) (e : SpreadBond d R) : unitInterval :=
  if e ∈ cubeBonds R (box o₁ ⌊ℓ⌋₊) then historyThreshold o₁ ℓ m lambdaP n₁ ω e
  else historyThreshold o₂ ℓ m lambdaP n₂ ω e

private theorem measurable_jointThreshold (o₁ o₂ : Site d) (ℓ : ℝ) (m lambdaP n₁ n₂ : ℕ) :
    Measurable (jointThreshold (R := R) o₁ o₂ ℓ m lambdaP n₁ n₂) := by
  apply measurable_pi_iff.mpr
  intro e
  unfold jointThreshold
  split <;> exact (measurable_pi_apply e).comp (measurable_historyThreshold _ _ _ _ _)

private def affineLabelProbability (s : unitInterval) (B : Set unitInterval) : ℝ :=
  (volume : Measure unitInterval).real ((Icc.convexComb s 1) ⁻¹' B)

private theorem measurable_affineLabelProbability {B : Set unitInterval} (hB : MeasurableSet B) :
    Measurable (fun s => affineLabelProbability s B) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval))
    ((measurable_affine_label measurable_fst measurable_snd) hB)).ennreal_toReal

/-- Extend the single-record formula of Result 27 to the two local histories.
On each stratum the visited sets are fixed, and the thresholds depend on the
winning labels in the respective records. Finite rectangles factor across the
two cubes and the remaining bonds. -/
private theorem two_records_continuation (completedLaw : paperLemCompletedLaw) (mf : MeanField d R)
    {o₁ o₂ : Site d} {ℓ : ℝ} {m lambdaP : ℕ} {η energyBound β : ℝ}
    (hm : 1 ≤ m) (hLambda : 1 ≤ lambdaP) (hℓ : 0 ≤ ℓ) (hη : η ≤ 1)
    (hBoxes : Disjoint (box o₁ ⌊ℓ⌋₊) (box o₂ ⌊ℓ⌋₊))
    (s₁ s₂ : CompletionShape d) :
    let H₁ := completionStratum (R := R) o₁ ℓ m lambdaP η energyBound β s₁
    let H₂ := completionStratum (R := R) o₂ ℓ m lambdaP η energyBound β s₂
    let U := s₁.2.1 ∪ s₂.2.1
    let θ := jointThreshold (R := R) o₁ o₂ ℓ m lambdaP s₁.1 s₂.1
    ∀ {A : Set (SpreadWgt d R)}, MeasurableSet[labelInfo (cubeBonds R (U : Set (Site d)))ᶜ] A →
      (spreadLaw d R).real ((H₁ ∩ H₂) ∩ A) =
        ∫ ω in H₁ ∩ H₂, (captureContinuationLaw R U (fun _ => 0) (θ ω)).real A ∂spreadLaw d R := by
  rcases s₁ with ⟨n₁, P₁, G₁⟩
  rcases s₂ with ⟨n₂, P₂, G₂⟩
  dsimp only
  let μ := spreadLaw d R
  let Q₁ := box o₁ ⌊ℓ⌋₊
  let Q₂ := box o₂ ⌊ℓ⌋₊
  let E₁ := cubeBonds R Q₁
  let E₂ := cubeBonds R Q₂
  let H₁ := completionStratum (R := R) o₁ ℓ m lambdaP η energyBound β (n₁, P₁, G₁)
  let H₂ := completionStratum (R := R) o₂ ℓ m lambdaP η energyBound β (n₂, P₂, G₂)
  let U := P₁ ∪ P₂
  let E := (cubeBonds R (U : Set (Site d)))ᶜ
  let θ := jointThreshold (R := R) o₁ o₂ ℓ m lambdaP n₁ n₂
  change ∀ {A : Set (SpreadWgt d R)}, MeasurableSet[labelInfo E] A →
    μ.real ((H₁ ∩ H₂) ∩ A) = ∫ ω in H₁ ∩ H₂,
      (captureContinuationLaw R U (fun _ => 0) (θ ω)).real A ∂μ
  intro A hA
  have hθ := measurable_jointThreshold (R := R) o₁ o₂ ℓ m lambdaP n₁ n₂
  have hA' := labelInfo_le E A hA
  let ν := continuationMixture (μ.restrict (H₁ ∩ H₂)) U θ
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  rw [← continuationMixture_apply (μ.restrict (H₁ ∩ H₂)) U hθ hA', ← inter_comm,
    ← measureReal_restrict_apply hA']
  apply congrArg ENNReal.toReal
  change _ = ν A
  apply eq_measure_on_labels (E := E) _ hA
  intro I hI B hB
  have hMeasB := MeasurableSet.pi I.countable_toSet hB
  apply (measureReal_eq_measureReal_iff (by finiteness) (measure_ne_top ν _)).mp
  rw [measureReal_restrict_apply hMeasB, inter_comm, continuationMixture_apply _ U hθ hMeasB]
  let I₁ := I.filter (fun e => e ∈ E₁)
  let I₂ := I.filter (fun e => e ∈ E₂)
  let I₀ := I.filter (fun e => e ∉ E₁ ∧ e ∉ E₂)
  let rectangle (J : Finset (SpreadBond d R)) := Set.pi (↑J) B
  let A₁ := H₁ ∩ rectangle I₁
  let A₂ := H₂ ∩ rectangle I₂
  let a₀ := μ.real (rectangle I₀)
  have hD : Disjoint E₁ E₂ := cubeBonds_disjoint hBoxes
  have hJ₁ : I₁ ⊆ I := Finset.filter_subset _ _
  have hJ₂ : I₂ ⊆ I := Finset.filter_subset _ _
  have hJ₀ : I₀ ⊆ I := Finset.filter_subset _ _
  have hRectSplit : rectangle I = (rectangle I₁ ∩ rectangle I₂) ∩ rectangle I₀ := by
    ext ω
    simp only [rectangle, Set.mem_pi, Set.mem_inter_iff, Finset.mem_coe, I₁, I₂, I₀, Finset.mem_filter]
    constructor
    · exact fun h => ⟨⟨fun e he => h e he.1, fun e he => h e he.1⟩, fun e he => h e he.1⟩
    · rintro ⟨⟨h₁, h₂⟩, h₀⟩ e he
      by_cases he₁ : e ∈ E₁
      · exact h₁ e ⟨he, he₁⟩
      · by_cases he₂ : e ∈ E₂
        · exact h₂ e ⟨he, he₂⟩
        · exact h₀ e ⟨he, he₁, he₂⟩
  have hSet₁ := measurableSet_completionStratum (R := R) (o := o₁) (ℓ := ℓ)
    (m := m) (lambdaP := lambdaP) (energyBound := energyBound) (β := β) hη (n₁, P₁, G₁)
  have hSet₂ := measurableSet_completionStratum (R := R) (o := o₂) (ℓ := ℓ)
    (m := m) (lambdaP := lambdaP) (energyBound := energyBound) (β := β) hη (n₂, P₂, G₂)
  obtain ⟨T₁, hT₁, hRep₁⟩ := completionStratum_record (R := R) (o := o₁) (ℓ := ℓ)
    (m := m) (lambdaP := lambdaP) (energyBound := energyBound) (β := β) hη (n₁, P₁, G₁)
  obtain ⟨T₂, hT₂, hRep₂⟩ := completionStratum_record (R := R) (o := o₂) (ℓ := ℓ)
    (m := m) (lambdaP := lambdaP) (energyBound := energyBound) (β := β) hη (n₂, P₂, G₂)
  have hStable₁ ⦃ω ω'⦄ (he : Set.EqOn ω ω' E₁) (hw : ω ∈ H₁) :=
    (goodCompletion_stable hη he (completionStratum_subset_good hw)).2
  have hStable₂ ⦃ω ω'⦄ (he : Set.EqOn ω ω' E₂) (hw : ω ∈ H₂) :=
    (goodCompletion_stable hη he (completionStratum_subset_good hw)).2
  have hSt₁ ⦃ω ω'⦄ (he : Set.EqOn ω ω' E₁) : ω ∈ H₁ → ω' ∈ H₁ := by
    intro hw
    have heq := hStable₁ he hw
    rw [show H₁ = _ from hRep₁, Set.mem_preimage, ← heq]
    have hw' : ω ∈ (fun v => completionRecord v o₁ ℓ m lambdaP) ⁻¹' T₁ := hRep₁ ▸ hw
    exact hw'
  have hSt₂ ⦃ω ω'⦄ (he : Set.EqOn ω ω' E₂) : ω ∈ H₂ → ω' ∈ H₂ := by
    intro hw
    have heq := hStable₂ he hw
    rw [show H₂ = _ from hRep₂, Set.mem_preimage, ← heq]
    have hw' : ω ∈ (fun v => completionRecord v o₂ ℓ m lambdaP) ⁻¹' T₂ := hRep₂ ▸ hw
    exact hw'
  have hA₁ : MeasurableSet[labelInfo E₁] A₁ := (measurableSet_labelInfo hSet₁ hSt₁).inter
    (rectangle_labelInfo (fun e he => (Finset.mem_filter.mp he).2) (fun e he => hB e (hJ₁ he)))
  have hA₂ : MeasurableSet[labelInfo E₂] A₂ := (measurableSet_labelInfo hSet₂ hSt₂).inter
    (rectangle_labelInfo (fun e he => (Finset.mem_filter.mp he).2) (fun e he => hB e (hJ₂ he)))
  have hA₀ : MeasurableSet[labelInfo (E₁ ∪ E₂)ᶜ] (rectangle I₀) :=
    rectangle_labelInfo (fun e he => fun h => h.elim (Finset.mem_filter.mp he).2.1
      (Finset.mem_filter.mp he).2.2) (fun e he => hB e (hJ₀ he))
  have hGroup : MeasurableSet[labelInfo (E₁ ∪ E₂)] (A₁ ∩ A₂) := by
    rw [labelInfo_union]
    exact ((le_sup_left : labelInfo E₁ ≤ _) A₁ hA₁).inter ((le_sup_right : labelInfo E₂ ≤ _) A₂ hA₂)
  have hSplit : (H₁ ∩ H₂) ∩ rectangle I = (A₁ ∩ A₂) ∩ rectangle I₀ := by
    rw [hRectSplit]
    ext ω
    simp only [A₁, A₂, Set.mem_inter_iff]
    tauto
  have hActual : μ.real ((H₁ ∩ H₂) ∩ rectangle I) = μ.real A₁ * μ.real A₂ * a₀ := by
    rw [hSplit, spreadLaw_real_inter disjoint_compl_right hGroup hA₀, spreadLaw_real_inter hD hA₁ hA₂]
  let f (o : Site d) (n : ℕ) (J : Finset (SpreadBond d R)) (ω : SpreadWgt d R) :=
    ∏ e ∈ J, affineLabelProbability (historyThreshold o ℓ m lambdaP n ω e) (B e)
  have hFun (o : Site d) (n : ℕ) (J : Finset (SpreadBond d R)) (hJ : J ⊆ I) : Measurable (f o n J) :=
    Finset.measurable_prod _ fun e he => (measurable_affineLabelProbability (hB e (hJ he))).comp
      ((measurable_pi_apply e).comp (measurable_historyThreshold o ℓ m lambdaP n))
  have hSingle (o : Site d) (s : CompletionShape d) (J : Finset (SpreadBond d R)) (hJ : J ⊆ I)
      (hPU : s.2.1 ⊆ U)
      (hRep : MeasurableSet[completionRecordInfo R o ℓ m lambdaP]
        (completionStratum o ℓ m lambdaP η energyBound β s)) :
      let H := completionStratum (R := R) o ℓ m lambdaP η energyBound β s
      μ.real (H ∩ rectangle J) = ∫ ω in H, f o s.1 J ω ∂μ := by
    rcases s with ⟨n, P, G⟩
    dsimp only
    let H := completionStratum (R := R) o ℓ m lambdaP η energyBound β (n, P, G)
    have hH := measurableSet_completionStratum (R := R) (o := o) (ℓ := ℓ)
      (m := m) (lambdaP := lambdaP) (energyBound := energyBound) (β := β) hη (n, P, G)
    have hSuccess (ω) (hω : ω ∈ H) : completionStep ω o ℓ m lambdaP = some n ∧
        ordinaryPrimSites ω {o} n = P := ⟨hω.1.1, hω.2.1⟩
    have hOutside (ω) (hω : ω ∈ H) : ∃ n, completionStep ω o ℓ m lambdaP = some n ∧
        ∀ e ∈ J, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n := by
      obtain ⟨hs, hp⟩ := hSuccess ω hω
      refine ⟨n, hs, fun e he => ?_⟩
      have he' : e ∉ cubeBonds R (U : Set (Site d)) := hI (hJ he)
      change ¬ ∀ x ∈ e.val, x ∈ U at he'
      push Not at he'
      obtain ⟨x, hx, hxU⟩ := he'
      rw [hp]
      exact ⟨x, hx, fun h => hxU (hPU h)⟩
    change (spreadLaw d R).real (H ∩ {ω | ∀ e ∈ J, ω e ∈ B e}) = _
    rw [completedLaw d R mf o ℓ hℓ m lambdaP hm hLambda J B (fun e he => hB e (hJ he)) H hRep hOutside]
    apply setIntegral_congr_fun hH
    intro ω hω
    have hs := (hSuccess ω hω).1
    simp only [f, hs, Option.getD_some, historyThreshold, recordedThreshold_eq hs, affineLabelProbability]
    exact Finset.prod_congr rfl (fun e he => map_measureReal_apply
      (Icc.continuous_convexComb _ _).measurable (hB e (hJ he)))
  have hS₁ := hSingle o₁ (n₁, P₁, G₁) I₁ hJ₁ Finset.subset_union_left
    (hRep₁ ▸ MeasurableSpace.measurableSet_comap.mpr ⟨T₁, hT₁, rfl⟩)
  have hS₂ := hSingle o₂ (n₂, P₂, G₂) I₂ hJ₂ Finset.subset_union_right
    (hRep₂ ▸ MeasurableSpace.measurableSet_comap.mpr ⟨T₂, hT₂, rfl⟩)
  let g₁ := H₁.indicator (f o₁ n₁ I₁)
  let g₂ := H₂.indicator (f o₂ n₂ I₂)
  have hg₁ : Measurable g₁ := (hFun _ _ _ hJ₁).indicator hSet₁
  have hg₂ : Measurable g₂ := (hFun _ _ _ hJ₂).indicator hSet₂
  have hG₁ : @Measurable _ _ (labelInfo E₁) _ g₁ := by
    refine measurable_labelInfo hg₁ (fun ω ω' he => ?_)
    by_cases h : ω ∈ H₁
    · simp only [g₁, Set.indicator_of_mem h, Set.indicator_of_mem (hSt₁ he h), f,
        historyThreshold, hStable₁ he h]
    · have h' : ω' ∉ H₁ := fun h' => h (hSt₁ he.symm h')
      simp only [g₁, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have hG₂ : @Measurable _ _ (labelInfo E₂) _ g₂ := by
    refine measurable_labelInfo hg₂ (fun ω ω' he => ?_)
    by_cases h : ω ∈ H₂
    · simp only [g₂, Set.indicator_of_mem h, Set.indicator_of_mem (hSt₂ he h), f,
        historyThreshold, hStable₂ he h]
    · have h' : ω' ∉ H₂ := fun h' => h (hSt₂ he.symm h')
      simp only [g₂, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have hIndep : IndepFun g₁ g₂ μ :=
    indep_of_indep_of_le (spreadLaw_indep_labels hD) hG₁.comap_le hG₂.comap_le
  have hProd (ω : SpreadWgt d R) (hw : ω ∈ H₁ ∩ H₂) :
      (captureContinuationLaw R U (fun _ => 0) (θ ω)).real (rectangle I) =
        f o₁ n₁ I₁ ω * f o₂ n₂ I₂ ω * a₀ := by
    have hInterior₁ : (P₁ : Set (Site d)) ⊆ Q₁ \ cubeRim R Q₁ := by
      rw [← hw.1.2.1]
      exact (completionStep_eq_some_iff .. |>.mp hw.1.1.1).1.2.2.1
    have hInterior₂ : (P₂ : Set (Site d)) ⊆ Q₂ \ cubeRim R Q₂ := by
      rw [← hw.2.2.1]
      exact (completionStep_eq_some_iff .. |>.mp hw.2.1.1).1.2.2.1
    have hFront₁ {e : SpreadBond d R} (he : e ∈ E₁) :
        prefixFrontier e U ↔ prefixFrontier e P₁ := by
      rw [frontier_of_union hBoxes hInterior₁ hInterior₂]
      exact or_iff_left (fun h => Set.disjoint_left.mp hD he (frontiers_in_cube hInterior₂ h))
    have hFront₂ {e : SpreadBond d R} (he : e ∈ E₂) :
        prefixFrontier e U ↔ prefixFrontier e P₂ := by
      rw [frontier_of_union hBoxes hInterior₁ hInterior₂]
      exact or_iff_right (fun h => Set.disjoint_left.mp hD (frontiers_in_cube hInterior₁ h) he)
    have hLabel₁ {e : SpreadBond d R} (he : e ∈ E₁) (hnot : e ∈ E) :
        continueLabel U (θ ω) e = Icc.convexComb (historyThreshold o₁ ℓ m lambdaP n₁ ω e) 1 := by
      funext u
      simp only [continueLabel, ite_eq_right hnot, hFront₁ he, θ, jointThreshold]
      split
      · rfl
      · rename_i hf
        have hz : historyThreshold o₁ ℓ m lambdaP n₁ ω e = 0 := by
          rw [historyThreshold, recordedThreshold_eq hw.1.1.1, completionThreshold, hw.1.2.1, ite_eq_right hf]
        rw [hz, Icc.convexComb_zero_one]
    have hLabel₂ {e : SpreadBond d R} (he : e ∈ E₂) (hnot : e ∈ E) :
        continueLabel U (θ ω) e = Icc.convexComb (historyThreshold o₂ ℓ m lambdaP n₂ ω e) 1 := by
      funext u
      have hnE₁ : e ∉ E₁ := fun h => Set.disjoint_left.mp hD h he
      simp only [continueLabel, ite_eq_right hnot, hFront₂ he, θ, jointThreshold]
      split
      · rfl
      · rename_i hf
        have hz : historyThreshold o₂ ℓ m lambdaP n₂ ω e = 0 := by
          rw [historyThreshold, recordedThreshold_eq hw.2.1.1, completionThreshold, hw.2.2.1, ite_eq_right hf]
        rw [hz, Icc.convexComb_zero_one]
    have hLabel₀ {e : SpreadBond d R} (he₁ : e ∉ E₁) (he₂ : e ∉ E₂) (hnot : e ∈ E) :
        continueLabel U (θ ω) e = id := by
      have hnF : ¬ prefixFrontier e U := fun h =>
        ((frontier_of_union hBoxes hInterior₁ hInterior₂ e).mp h).elim
          (fun h => he₁ (frontiers_in_cube hInterior₁ h)) (fun h => he₂ (frontiers_in_cube hInterior₂ h))
      funext u
      exact by simp only [continueLabel, ite_eq_right hnot, ite_eq_right hnF, id_eq]
    have hI₂ : (I.filter fun e => e ∉ E₁).filter (fun e => e ∈ E₂) = I₂ := by
      ext e
      simp only [I₂, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun he => Set.disjoint_left.mp hD he h.2⟩, h.2⟩⟩
    have hI₀ : (I.filter fun e => e ∉ E₁).filter (fun e => e ∉ E₂) = I₀ := by
      ext e; simp [I₀, and_assoc]
    rw [continuationLaw_rectangle _ _ _ _ hB, ← Finset.prod_filter_mul_prod_filter_not I (fun e => e ∈ E₁),
      ← Finset.prod_filter_mul_prod_filter_not (I.filter fun e => e ∉ E₁) (fun e => e ∈ E₂), hI₂, hI₀]
    have hp₁ : (∏ e ∈ I₁, (volume : Measure unitInterval).real (continueLabel U (θ ω) e ⁻¹' B e)) = f o₁ n₁ I₁ ω :=
      Finset.prod_congr rfl fun e he => by rw [hLabel₁ (Finset.mem_filter.mp he).2 (hI (hJ₁ he))]; rfl
    have hp₂ : (∏ e ∈ I₂, (volume : Measure unitInterval).real (continueLabel U (θ ω) e ⁻¹' B e)) = f o₂ n₂ I₂ ω :=
      Finset.prod_congr rfl fun e he => by rw [hLabel₂ (Finset.mem_filter.mp he).2 (hI (hJ₂ he))]; rfl
    have hp₀ : (∏ e ∈ I₀, (volume : Measure unitInterval).real (continueLabel U (θ ω) e ⁻¹' B e)) = a₀ := by
      change _ = (spreadLaw d R).real (Set.pi (↑I₀) B)
      rw [spreadLaw, rectangle_real _ I₀ B (fun e he => hB e (hJ₀ he))]
      exact Finset.prod_congr rfl fun e he => by
        rw [hLabel₀ (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2 (hI (hJ₀ he)), Set.preimage_id]
    change _ = _
    rw [show I.filter (fun e => e ∈ E₁) = I₁ from rfl, hp₁, hp₂, hp₀, mul_assoc]
  change μ.real ((H₁ ∩ H₂) ∩ rectangle I) = _
  rw [hActual, hS₁, hS₂, ← integral_indicator hSet₁, ← integral_indicator hSet₂]
  change (∫ ω, g₁ ω ∂μ) * (∫ ω, g₂ ω ∂μ) * a₀ = _
  rw [← hIndep.integral_fun_mul_eq_mul_integral hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable,
    ← integral_mul_const, ← integral_indicator (hSet₁.inter hSet₂)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  change g₁ ω * g₂ ω * a₀ = (H₁ ∩ H₂).indicator (fun ω =>
    (captureContinuationLaw R U (fun _ => 0) (θ ω)).real (rectangle I)) ω
  by_cases h₁ : ω ∈ H₁
  · by_cases h₂ : ω ∈ H₂
    · simp only [g₁, g₂, Set.indicator_of_mem h₁, Set.indicator_of_mem h₂,
        Set.indicator_of_mem (show ω ∈ H₁ ∩ H₂ from ⟨h₁, h₂⟩)]
      exact (hProd ω ⟨h₁, h₂⟩).symm
    · simp [g₁, g₂, h₁, h₂]
  · simp [g₁, g₂, h₁]

private def exteriorEvent (U : Finset (Site d)) (z : Site d) (K : Finset (Site d)) : Set (SpreadWgt d R) :=
  {ω | exteriorCriticalCluster ω (U : Set (Site d))ᶜ z = (K : Set (Site d))}

private def openEntrance (P₁ P₂ K : Finset (Site d)) (q : ℝ) : Set (SpreadWgt d R) :=
  {ω | (∃ e : SpreadBond d R, bondAcross e (P₁ : Set (Site d)) K ∧ (ω e : ℝ) ≤ q) ∧
    (∃ e : SpreadBond d R, bondAcross e (P₂ : Set (Site d)) K ∧ (ω e : ℝ) ≤ q)}

/-- A fresh uniform at most `b` marks a late frontier bond that is open at `q`.
The two contact tests and the exterior cluster event use disjoint bonds. -/
private theorem continuation_entrance (P₁ P₂ G₁ G₂ K : Finset (Site d))
    (hG₁ : G₁ ⊆ P₁) (hG₂ : G₂ ⊆ P₂) (hP : Disjoint P₁ P₂)
    (z : Site d) (b : unitInterval) (q : ℝ) (θ : SpreadWgt d R) :
    let U := P₁ ∪ P₂
    let C := exteriorEvent (R := R) U z K
    let law := captureContinuationLaw R U (fun _ => 0) θ
    Disjoint K U →
    (∀ e : SpreadBond d R, (bondAcross e (G₁ : Set (Site d)) K ∨ bondAcross e (G₂ : Set (Site d)) K) →
      (θ e : ℝ) + (b : ℝ) ≤ q) →
    markedContactWeight R G₁ (K : Set (Site d)) b * markedContactWeight R G₂ (K : Set (Site d)) b *
      (spreadLaw d R).real C ≤ law.real (C ∩ openEntrance P₁ P₂ K q) := by
  dsimp only
  intro hK hThreshold
  let U := P₁ ∪ P₂
  let W := (U : Set (Site d))ᶜ
  let C := exteriorEvent (R := R) U z K
  let I₁ := contactBonds R G₁ K
  let I₂ := contactBonds R G₂ K
  let A₁ := markEvent I₁ b
  let A₂ := markEvent I₂ b
  let F := cubeBonds R W
  have hGU₁ : G₁ ⊆ U := hG₁.trans Finset.subset_union_left
  have hGU₂ : G₂ ⊆ U := hG₂.trans Finset.subset_union_right
  have hGK₁ := hK.symm.mono_left hGU₁
  have hGK₂ := hK.symm.mono_left hGU₂
  have hDis : Disjoint (I₁ : Set (SpreadBond d R)) (I₂ : Set (SpreadBond d R)) := by
    refine Set.disjoint_left.mpr fun e he₁ he₂ => ?_
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp he₁
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp he₂
    have hEq := Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val (ha.trans hc.symm))
    have ha' := mem_contactPairs.mp a.property
    have hc' := mem_contactPairs.mp c.property
    rcases hEq with hEq | hEq
    · exact Finset.disjoint_left.mp hP (hG₁ ha'.1) (hG₂ (by rw [hEq]; exact hc'.1))
    · exact Finset.disjoint_left.mp hGK₁ ha'.1 (by rw [hEq]; exact hc'.2.1)
  have hF : Disjoint ((I₁ : Set (SpreadBond d R)) ∪ (I₂ : Set (SpreadBond d R))) F := by
    refine Set.disjoint_left.mpr fun e he hF => ?_
    rcases he with he | he
    · obtain ⟨u, hu, huG⟩ := (contactBond_across (G := G₁) (K := K) he).1
      exact hF u hu (hGU₁ huG)
    · obtain ⟨u, hu, huG⟩ := (contactBond_across (G := G₂) (K := K) he).1
      exact hF u hu (hGU₂ huG)
  have hC : MeasurableSet C := measurableSet_exteriorCluster_eq W z K
  have hCF : MeasurableSet[labelInfo F] C := by
    apply measurableSet_labelInfo hC
    intro ω ω' he hw
    change exteriorCriticalCluster ω' W z = _
    rw [← exteriorCluster_stable he z]
    exact hw
  have hA₁ := markEvent_info I₁ b
  have hA₂ := markEvent_info I₂ b
  have hA : MeasurableSet[labelInfo ((I₁ : Set (SpreadBond d R)) ∪ (I₂ : Set (SpreadBond d R)))]
      (A₁ ∩ A₂) := by
    rw [labelInfo_union]
    exact ((le_sup_left : labelInfo (↑I₁ : Set (SpreadBond d R)) ≤ _) A₁ hA₁).inter
      ((le_sup_right : labelInfo (↑I₂ : Set (SpreadBond d R)) ≤ _) A₂ hA₂)
  have hSize : (spreadLaw d R).real ((A₁ ∩ A₂) ∩ C) =
      markedContactWeight R G₁ (K : Set (Site d)) b * markedContactWeight R G₂ (K : Set (Site d)) b *
        (spreadLaw d R).real C := by
    rw [spreadLaw_real_inter hF hA hCF, spreadLaw_real_inter hDis hA₁ hA₂,
      markedContactWeight_eq hGK₁, markedContactWeight_eq hGK₂, markEvent_real, markEvent_real]
  have hEnt : MeasurableSet (openEntrance (R := R) P₁ P₂ K q) := by
    have h (P : Finset (Site d)) : Measurable fun ω : SpreadWgt d R =>
        ∃ e : SpreadBond d R, bondAcross e (P : Set (Site d)) K ∧ (ω e : ℝ) ≤ q :=
      .exists fun e => measurable_const.and
        ((continuous_subtype_val.measurable.comp (measurable_pi_apply e)).le' measurable_const)
    exact ((h P₁).and (h P₂)).setOf
  let f := fun fresh : SpreadWgt d R => fun e => continueLabel U θ e (fresh e)
  have hf : Measurable f := (measurable_continueLabels (θ := fun _ => θ) measurable_const).comp
    (measurable_prodMk_left (x := θ))
  change _ ≤ (captureContinuationLaw R U (fun _ => 0) θ).real (C ∩ openEntrance P₁ P₂ K q)
  rw [← hSize, continuationLaw_eq_map, map_measureReal_apply hf (hC.inter hEnt)]
  apply measureReal_mono (h₂ := measure_ne_top (spreadLaw d R) _)
  rintro fresh ⟨⟨h₁, h₂⟩, hC'⟩
  have hFkeep : Set.EqOn fresh (f fresh) F := by
    intro e he
    have hi : e ∉ cubeBonds R (U : Set (Site d)) := by
      intro hi
      obtain ⟨u, hu⟩ : ∃ u, u ∈ e.val := e.val.inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
      exact he u hu (hi u hu)
    have hb : ¬ prefixFrontier e U := fun ⟨⟨u, hu, huU⟩, _⟩ => he u hu huU
    simp only [f, continueLabel, ite_eq_right hi, ite_eq_right hb]
  have hopen (e : SpreadBond d R) (h : bondAcross e (U : Set (Site d)) K) (hb : fresh e ≤ b)
      (hs : (θ e : ℝ) + (b : ℝ) ≤ q) : (f fresh e : ℝ) ≤ q := by
    obtain ⟨v, hv, hvK⟩ := h.2
    have hvU : v ∉ U := fun h => Finset.disjoint_left.mp hK hvK h
    have hi : e ∉ cubeBonds R (U : Set (Site d)) := fun hi => hvU (hi v hv)
    have hz : prefixFrontier e U := ⟨h.1, v, hv, hvU⟩
    rw [show f fresh e = Icc.convexComb (θ e) 1 (fresh e) from by
      simp only [f, continueLabel, ite_eq_right hi, ite_eq_left hz]]
    change (1 - (fresh e : ℝ)) * (θ e : ℝ) + (fresh e : ℝ) * 1 ≤ q
    change (fresh e : ℝ) ≤ (b : ℝ) at hb
    have hp := mul_nonneg (fresh e).property.1 (θ e).property.1
    nlinarith
  refine ⟨?_, ?_⟩
  · change exteriorCriticalCluster (f fresh) W z = _
    rw [← exteriorCluster_stable hFkeep z]
    exact hC'
  obtain ⟨e₁, he₁, hb₁⟩ := h₁
  obtain ⟨e₂, he₂, hb₂⟩ := h₂
  have hAcross₁ := contactBond_across (G := G₁) (K := K) he₁
  have hAcross₂ := contactBond_across (G := G₂) (K := K) he₂
  obtain ⟨u₁, hu₁, huG₁⟩ := hAcross₁.1
  obtain ⟨u₂, hu₂, huG₂⟩ := hAcross₂.1
  exact ⟨⟨e₁, ⟨⟨u₁, hu₁, hG₁ huG₁⟩, hAcross₁.2⟩,
      hopen e₁ ⟨⟨u₁, hu₁, hGU₁ huG₁⟩, hAcross₁.2⟩ hb₁ (hThreshold _ (Or.inl hAcross₁))⟩,
    ⟨e₂, ⟨⟨u₂, hu₂, hG₂ huG₂⟩, hAcross₂.2⟩,
      hopen e₂ ⟨⟨u₂, hu₂, hGU₂ huG₂⟩, hAcross₂.2⟩ hb₂ (hThreshold _ (Or.inr hAcross₂))⟩⟩

private theorem continuation_frontier_closed (U : Finset (Site d)) (θ : SpreadWgt d R)
    (hθ : ∀ e, prefixFrontier e U → spreadPc d R ≤ θ e ∧ θ e < 1) :
    ∀ᵐ ω ∂captureContinuationLaw R U (fun _ => 0) θ, ∀ e, prefixFrontier e U → spreadPc d R < ω e := by
  let f := fun fresh : SpreadWgt d R => fun e => continueLabel U θ e (fresh e)
  have hf : Measurable f := (measurable_continueLabels (θ := fun _ => θ) measurable_const).comp
    (measurable_prodMk_left (x := θ))
  rw [continuationLaw_eq_map, ae_map_iff hf.aemeasurable]
  · have hae := spreadLaw_coordinate_ae (d := d) (R := R) (fun u => u ≠ 0) (by rw [ae_iff]; simp)
    filter_upwards [hae] with fresh hFresh e he
    obtain ⟨v, hv, hvU⟩ := he.2
    have hi : e ∉ cubeBonds R (U : Set (Site d)) := fun h => hvU (h v hv)
    change (spreadPc d R : ℝ) < (f fresh e : ℝ)
    rw [show f fresh e = Icc.convexComb (θ e) 1 (fresh e) from by
      simp only [f, continueLabel, ite_eq_right hi, ite_eq_left he]]
    change (spreadPc d R : ℝ) < (1 - (fresh e : ℝ)) * (θ e : ℝ) + (fresh e : ℝ) * 1
    have hu : 0 < (fresh e : ℝ) := lt_of_le_of_ne (fresh e).property.1 (fun h => hFresh e (Subtype.ext h.symm))
    have hs : (θ e : ℝ) < 1 := (hθ e he).2
    have hp := mul_pos hu (sub_pos.mpr hs)
    have hpc : (spreadPc d R : ℝ) ≤ θ e := (hθ e he).1
    nlinarith
  · apply Measurable.setOf
    exact .forall fun e => measurable_const.imp
      (Measurable.lt measurable_const (measurable_pi_apply e))

private abbrev ExteriorFinset (U : Finset (Site d)) :=
  {K : Finset (Site d) // K.Nonempty ∧ (K : Set (Site d)) ⊆ (U : Set (Site d))ᶜ}

private def exteriorRepresentative {U : Finset (Site d)} (K : ExteriorFinset U) : K.val :=
  ⟨K.property.1.choose, K.property.1.choose_spec⟩

private def captureEvent (P₁ P₂ K : Finset (Site d)) (Q₁ Q₂ : Set (Site d)) : Set (SpreadWgt d R) :=
  {ω | capturedByRim ω P₁ K (cubeRim R Q₁) ∧ capturedByRim ω P₂ K (cubeRim R Q₂)}

private def candidateEvent (P₁ P₂ G₁ G₂ : Finset (Site d)) (Q₁ Q₂ : Set (Site d))
    (K : ExteriorFinset (P₁ ∪ P₂)) : Set (SpreadWgt d R) :=
  if (contactPairs R G₁ K.val).Nonempty ∧ (contactPairs R G₂ K.val).Nonempty then
    exteriorEvent (P₁ ∪ P₂) (exteriorRepresentative K).val K.val ∩ captureEvent P₁ P₂ K.val Q₁ Q₂
  else ∅

private def captureUnion (P₁ P₂ G₁ G₂ : Finset (Site d)) (Q₁ Q₂ : Set (Site d)) : Set (SpreadWgt d R) :=
  ⋃ K : ExteriorFinset (P₁ ∪ P₂), candidateEvent P₁ P₂ G₁ G₂ Q₁ Q₂ K

private theorem measurableSet_candidateEvent (P₁ P₂ G₁ G₂ : Finset (Site d)) (Q₁ Q₂ : Set (Site d))
    (K : ExteriorFinset (P₁ ∪ P₂)) : MeasurableSet (candidateEvent (R := R) P₁ P₂ G₁ G₂ Q₁ Q₂ K) := by
  unfold candidateEvent
  split
  · exact (measurableSet_exteriorCluster_eq _ _ _).inter
      (((measurable_capturedByRim P₁ K.val (cubeRim R Q₁)).and
        (measurable_capturedByRim P₂ K.val (cubeRim R Q₂))).setOf)
  · exact MeasurableSet.empty

private theorem measurableSet_captureUnion {P₁ P₂ G₁ G₂ : Finset (Site d)} {Q₁ Q₂ : Set (Site d)}
    (hQ : Disjoint Q₁ Q₂) (hP₁ : (P₁ : Set (Site d)) ⊆ Q₁) (hP₂ : (P₂ : Set (Site d)) ⊆ Q₂) :
    MeasurableSet[labelInfo (cubeBonds R ((P₁ ∪ P₂ : Finset (Site d)) : Set (Site d)))ᶜ]
      (captureUnion P₁ P₂ G₁ G₂ Q₁ Q₂) := by
  refine measurableSet_labelInfo (.iUnion fun K => measurableSet_candidateEvent P₁ P₂ G₁ G₂ Q₁ Q₂ K)
    (fun ω ω' hEq hw => ?_)
  obtain ⟨K, hK⟩ := Set.mem_iUnion.mp hw
  apply Set.mem_iUnion.mpr
  refine ⟨K, ?_⟩
  by_cases h : (contactPairs R G₁ K.val).Nonempty ∧ (contactPairs R G₂ K.val).Nonempty
  · simp only [candidateEvent, ite_eq_left h] at hK ⊢
    have hExterior : Set.EqOn ω ω' (cubeBonds R (((P₁ ∪ P₂ : Finset (Site d)) : Set (Site d)))ᶜ) := by
      intro e he
      apply hEq
      intro he'
      obtain ⟨u, hu⟩ : ∃ u, u ∈ e.val := e.val.inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
      exact he u hu (he' u hu)
    have heq := exteriorCluster_stable hExterior (exteriorRepresentative K).val
    have hOther₂ : Disjoint Q₁ (P₂ : Set (Site d)) := hQ.mono_right hP₂
    have hOther₁ : Disjoint Q₂ (P₁ : Set (Site d)) := hQ.symm.mono_right hP₁
    have hEq' : Set.EqOn ω ω' (cubeBonds R ((P₂ ∪ P₁ : Finset (Site d)) : Set (Site d)))ᶜ := by
      simpa only [Finset.union_comm P₂ P₁] using hEq
    refine ⟨?_, capturedByRim_stable hP₁ hOther₂ hEq hK.2.1,
      capturedByRim_stable hP₂ hOther₁ hEq' hK.2.2⟩
    change exteriorCriticalCluster ω' _ _ = _
    rw [← heq]
    exact hK.1
  · simp [candidateEvent, h] at hK

private theorem exteriorFinset_disjoint {U : Finset (Site d)} (K : ExteriorFinset U) : Disjoint K.val U :=
  Finset.disjoint_left.mpr (fun _ hx hu => K.property.2 hx hu)

private theorem candidateEvents_disjoint {P₁ P₂ G₁ G₂ : Finset (Site d)} {Q₁ Q₂ : Set (Site d)}
    (hQ : Disjoint Q₁ Q₂) (hP₁ : (P₁ : Set (Site d)) ⊆ Q₁)
    (hP₂ : (P₂ : Set (Site d)) ⊆ Q₂ \ cubeRim R Q₂) (hG₂ : G₂ ⊆ P₂)
    {ω : SpreadWgt d R} (hClosed : ∀ e, prefixFrontier e (P₁ ∪ P₂) → spreadPc d R < ω e)
    {K L : ExteriorFinset (P₁ ∪ P₂)}
    (hK : ω ∈ candidateEvent P₁ P₂ G₁ G₂ Q₁ Q₂ K)
    (hL : ω ∈ candidateEvent P₁ P₂ G₁ G₂ Q₁ Q₂ L) : K = L := by
  have hOutside {J : ExteriorFinset (P₁ ∪ P₂)} (h : (contactPairs R G₂ J.val).Nonempty) :
      ∃ y ∈ J.val, y ∉ Q₁ := by
    obtain ⟨⟨u, v⟩, he⟩ := h
    have he' := mem_contactPairs.mp he
    refine ⟨v, he'.2.1, fun hv => ?_⟩
    have hu := hP₂ (hG₂ he'.1)
    exact Set.disjoint_left.mp hQ hv (by_contra fun hvQ => hu.2 ⟨hu.1, v, hvQ, he'.2.2⟩)
  unfold candidateEvent at hK hL
  split at hK <;> split at hL <;> try contradiction
  rename_i hk hl
  have hfull {J : ExteriorFinset (P₁ ∪ P₂)}
      (h : ω ∈ exteriorEvent (P₁ ∪ P₂) (exteriorRepresentative J).val J.val) :
      (J.val : Set (Site d)) = spreadCluster ω (spreadPc d R : ℝ) (exteriorRepresentative J).val :=
    h.symm.trans (exteriorCluster_eq_full (J.property.2 (exteriorRepresentative J).property) hClosed)
  apply Subtype.ext
  exact captures_same_cluster hP₁ ((exteriorFinset_disjoint K).symm.mono_left Finset.subset_union_left)
    ((exteriorFinset_disjoint L).symm.mono_left Finset.subset_union_left) (hfull hK.1) (hfull hL.1)
    (hOutside hk.2) (hOutside hl.2) hK.2.1 hL.2.1

private theorem captureUnion_connects {P₁ P₂ G₁ G₂ : Finset (Site d)} {Q₁ Q₂ : Set (Site d)}
    {ω : SpreadWgt d R} {o₁ o₂ : Site d} {n₁ n₂ : ℕ}
    (hω : Function.Injective ω) (hClosed : ∀ e, prefixFrontier e (P₁ ∪ P₂) → spreadPc d R < ω e)
    (hP₁ : ordinaryPrimSites ω {o₁} n₁ = P₁) (hP₂ : ordinaryPrimSites ω {o₂} n₂ = P₂)
    (hCap : ω ∈ captureUnion P₁ P₂ G₁ G₂ Q₁ Q₂) : Relation.ReflTransGen (freeForestEdge ω) o₁ o₂ := by
  obtain ⟨K, hK⟩ := Set.mem_iUnion.mp hCap
  unfold candidateEvent at hK
  split at hK <;> try contradiction
  let hx := exteriorRepresentative K
  have hCluster : ω ∈ exteriorEvent (P₁ ∪ P₂) hx.val K.val := hK.1
  obtain ⟨⟨t₁, ht₁, _⟩, ⟨t₂, ht₂, _⟩⟩ := hK.2
  obtain ⟨u, hu⟩ := ht₁
  obtain ⟨v, hv⟩ := ht₂
  obtain ⟨huS, huK⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvS, hvK⟩ := Finset.mem_inter.mp hv
  rw [← hP₁, ← ordinaryPrimSites_add] at huS
  rw [← hP₂, ← ordinaryPrimSites_add] at hvS
  have hFull : (K.val : Set (Site d)) = spreadCluster ω (spreadPc d R : ℝ) hx.val :=
    (show exteriorCriticalCluster ω ((P₁ ∪ P₂ : Finset (Site d)) : Set (Site d))ᶜ hx.val = _ from hCluster).symm.trans
      (exteriorCluster_eq_full (K.property.2 hx.property) hClosed)
  have hFinite : (spreadCluster ω (spreadPc d R : ℝ) hx.val).Finite := hFull ▸ K.val.finite_toSet
  let : Std.Symm (freeForestEdge ω) := ⟨fun _ _ => freeForestEdge_symm⟩
  exact (ordinaryPrimSites_connected hω _ _ _ huS).trans
    ((symm (finite_cluster_forest_connected hω hFinite (hFull ▸ (show u ∈ (K.val : Set (Site d)) from huK)))).trans
      ((finite_cluster_forest_connected hω hFinite (hFull ▸ (show v ∈ (K.val : Set (Site d)) from hvK))).trans
        (symm (ordinaryPrimSites_connected hω _ _ _ hvS))))

private theorem markedContactWeight_nonneg (G : Finset (Site d)) (K : Set (Site d)) (b : unitInterval) :
    0 ≤ markedContactWeight R G K (b : ℝ) := by
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr b.property.2) (sub_le_self _ b.property.1))

private theorem markedContactWeight_eq_zero {G K : Finset (Site d)} (h : ¬ (contactPairs R G K).Nonempty)
    (b : unitInterval) : markedContactWeight R G (K : Set (Site d)) (b : ℝ) = 0 := by
  have hEmpty : contactPairs R G K = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hEq : {e : Site d × Site d | e.1 ∈ G ∧ e.2 ∈ (K : Set (Site d)) ∧ spreadAdj R e.1 e.2} =
      (contactPairs R G K : Set (Site d × Site d)) := Set.ext fun _ => mem_contactPairs.symm
  unfold markedContactWeight
  rw [hEq, hEmpty, Finset.coe_empty, Set.ncard_empty]
  exact sub_self 1

private theorem sharedMarkedContactWeight_le_sum {U : Finset (Site d)} (G₁ G₂ : Finset (Site d))
    (b : unitInterval) {ω : SpreadWgt d R}
    (hFinite : ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite) :
    ENNReal.ofReal (sharedMarkedContactWeight ω (U : Set (Site d))ᶜ G₁ G₂ b) ≤
      ∑' K : ExteriorFinset U, (exteriorEvent (R := R) U (exteriorRepresentative K).val K.val).indicator
        (fun _ => ENNReal.ofReal (markedContactWeight R G₁ (K.val : Set (Site d)) b *
          markedContactWeight R G₂ (K.val : Set (Site d)) b)) ω := by
  let W := (U : Set (Site d))ᶜ
  let clusters := Set.range (fun z : W => exteriorCriticalCluster ω W z.val)
  let w (K : Set (Site d)) := markedContactWeight R G₁ K (b : ℝ) * markedContactWeight R G₂ K (b : ℝ)
  let f (K : ExteriorFinset U) := (exteriorEvent (R := R) U (exteriorRepresentative K).val K.val).indicator
    (fun _ => ENNReal.ofReal (w K.val)) ω
  change ENNReal.ofReal (∑' K : clusters, w K.val) ≤ ∑' K, f K
  by_cases hsum : Summable (fun K : clusters => w K.val)
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (markedContactWeight_nonneg ..)
      (markedContactWeight_nonneg ..)) hsum]
    have hF (K : clusters) : K.val.Finite := by
      obtain ⟨z, hz⟩ := K.property
      rw [← hz]
      exact (hFinite z.val).subset (fun _ hy => Relation.ReflTransGen.mono (fun _ _ he => he.2.2) _ _ hy.2.2)
    let toFin (K : clusters) : ExteriorFinset U := ⟨(hF K).toFinset, by
      obtain ⟨z, hz⟩ := K.property
      refine ⟨⟨z.val, (hF K).mem_toFinset.mpr ?_⟩, fun y hy => ?_⟩
      · rw [← hz]; exact ⟨z.property, z.property, .refl⟩
      · have hy' := (hF K).mem_toFinset.mp hy
        rw [← hz] at hy'
        exact hy'.2.1⟩
    have hCoe (K : clusters) : ((toFin K).val : Set (Site d)) = K.val := (hF K).coe_toFinset
    have hinj : Function.Injective toFin := by
      intro K L h
      apply Subtype.ext
      rw [← hCoe K, ← hCoe L, h]
    have hf (K : clusters) : ENNReal.ofReal (w K.val) = f (toFin K) := by
      obtain ⟨z, hz⟩ := K.property
      change exteriorCriticalCluster ω W z.val = K.val at hz
      have hx : (exteriorRepresentative (toFin K)).val ∈ exteriorCriticalCluster ω W z.val := by
        rw [hz, ← hCoe K]
        exact (exteriorRepresentative (toFin K)).property
      have hEvent : ω ∈ exteriorEvent (R := R) U (exteriorRepresentative (toFin K)).val (toFin K).val := by
        change exteriorCriticalCluster ω W (exteriorRepresentative (toFin K)).val = _
        rw [hCoe, ← hz]
        exact Set.ext fun _ => exteriorCluster_transport hx
      change _ = (exteriorEvent U (exteriorRepresentative (toFin K)).val (toFin K).val).indicator
        (fun _ => ENNReal.ofReal (w (toFin K).val)) ω
      rw [Set.indicator_of_mem hEvent, hCoe]
    calc
      _ = ∑' K : clusters, f (toFin K) := tsum_congr hf
      _ ≤ ∑' K, f K := ENNReal.tsum_comp_le_tsum_of_injective hinj f
  · simp [tsum_eq_zero_of_not_summable hsum]

/-- The captured-cluster events are disjoint up to the null event of a critical
frontier bond. Summing the entrance estimates recovers the ordinary exterior sum. -/
private theorem captureUnion_lower {P₁ P₂ G₁ G₂ : Finset (Site d)} {Q₁ Q₂ : Set (Site d)}
    (hQ : Disjoint Q₁ Q₂) (hP₁ : (P₁ : Set (Site d)) ⊆ Q₁)
    (hP₂ : (P₂ : Set (Site d)) ⊆ Q₂ \ cubeRim R Q₂) (hP : Disjoint P₁ P₂)
    (hG₁ : G₁ ⊆ P₁) (hG₂ : G₂ ⊆ P₂)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    (θ : SpreadWgt d R) (b : unitInterval) (q a L : ℝ) (ha : 0 ≤ a) (hL : 0 < L) :
    let U := P₁ ∪ P₂
    let μ := spreadLaw d R
    let law := captureContinuationLaw R U (fun _ => 0) θ
    (∀ e, prefixFrontier e U → spreadPc d R ≤ θ e ∧ θ e < 1) →
    (∀ K : ExteriorFinset U, ∀ e : SpreadBond d R,
      (bondAcross e (G₁ : Set (Site d)) K.val ∨ bondAcross e (G₂ : Set (Site d)) K.val) →
        (θ e : ℝ) + (b : ℝ) ≤ q) →
    (∀ K : ExteriorFinset U,
      let C := exteriorEvent (R := R) U (exteriorRepresentative K).val K.val
      let A := C ∩ openEntrance P₁ P₂ K.val q
      a * law.real A ≤ law.real (A ∩ captureEvent P₁ P₂ K.val Q₁ Q₂)) →
    L ≤ ∫ ω, sharedMarkedContactWeight ω (U : Set (Site d))ᶜ G₁ G₂ b ∂μ →
    a * L ≤ law.real (captureUnion P₁ P₂ G₁ G₂ Q₁ Q₂) := by
  dsimp only
  intro hθ hLate hComp hSoft
  let U := P₁ ∪ P₂
  let μ := spreadLaw d R
  let law := captureContinuationLaw R U (fun _ => 0) θ
  let A (K : ExteriorFinset U) := candidateEvent (R := R) P₁ P₂ G₁ G₂ Q₁ Q₂ K
  let C (K : ExteriorFinset U) := exteriorEvent (R := R) U (exteriorRepresentative K).val K.val
  let w (K : ExteriorFinset U) := markedContactWeight R G₁ (K.val : Set (Site d)) (b : ℝ) *
    markedContactWeight R G₂ (K.val : Set (Site d)) (b : ℝ)
  let f (K : ExteriorFinset U) := (C K).indicator (fun _ => ENNReal.ofReal (w K))
  let S := fun ω : SpreadWgt d R => sharedMarkedContactWeight ω (U : Set (Site d))ᶜ G₁ G₂ b
  have hNonneg (K : ExteriorFinset U) : 0 ≤ w K :=
    mul_nonneg (markedContactWeight_nonneg ..) (markedContactWeight_nonneg ..)
  have hInt : Integrable S μ := by
    by_contra hn
    exact hL.not_ge ((show L ≤ ∫ ω, S ω ∂μ from hSoft).trans_eq (integral_undef hn))
  have hSnonneg : 0 ≤ᵐ[μ] S := ae_of_all _ fun ω => tsum_nonneg (fun _ =>
    mul_nonneg (markedContactWeight_nonneg ..) (markedContactWeight_nonneg ..))
  have hClosed := continuation_frontier_closed U θ hθ
  have hPair : Pairwise (fun K J => AEDisjoint law (A K) (A J)) := by
    intro K J hne
    change law (A K ∩ A J) = 0
    have hNull : ∀ᵐ ω ∂law, ω ∉ A K ∩ A J := by
      filter_upwards [hClosed] with ω hω h
      exact hne (candidateEvents_disjoint hQ hP₁ hP₂ hG₂ hω h.1 h.2)
    have hzero := ae_iff.mp hNull
    simp only [not_not] at hzero
    exact hzero
  have hMeasure : law (captureUnion P₁ P₂ G₁ G₂ Q₁ Q₂) = ∑' K, law (A K) :=
    measure_iUnion₀ hPair (fun K => (measurableSet_candidateEvent ..).nullMeasurableSet)
  have hF (K : ExteriorFinset U) : Measurable (f K) :=
    measurable_const.indicator (measurableSet_exteriorCluster_eq ..)
  have hTerm (K : ExteriorFinset U) : ENNReal.ofReal a * (∫⁻ ω, f K ω ∂μ) ≤ law (A K) := by
    have hC (K : ExteriorFinset U) : MeasurableSet (C K) := measurableSet_exteriorCluster_eq ..
    rw [show (∫⁻ ω, f K ω ∂μ) = ENNReal.ofReal (w K) * μ (C K) from lintegral_indicator_const (hC K) _]
    have hLower : a * (w K * μ.real (C K)) ≤ law.real (A K) := by
      by_cases h : (contactPairs R G₁ K.val).Nonempty ∧ (contactPairs R G₂ K.val).Nonempty
      · have hEntry : w K * μ.real (C K) ≤ law.real (C K ∩ openEntrance P₁ P₂ K.val q) :=
          continuation_entrance P₁ P₂ G₁ G₂ K.val hG₁ hG₂ hP
            (exteriorRepresentative K).val b q θ (exteriorFinset_disjoint K) (hLate K)
        have hSmall := (mul_le_mul_of_nonneg_left hEntry ha).trans (hComp K)
        change _ ≤ law.real (candidateEvent P₁ P₂ G₁ G₂ Q₁ Q₂ K)
        rw [candidateEvent, ite_eq_left h]
        exact hSmall.trans (measureReal_mono (h₂ := measure_ne_top law _) (fun _ hx => ⟨hx.1.1, hx.2⟩))
      · have hz : w K = 0 := by
          by_cases h₁ : (contactPairs R G₁ K.val).Nonempty
          · simp [w, markedContactWeight_eq_zero (fun h₂ => h ⟨h₁, h₂⟩) b]
          · simp [w, markedContactWeight_eq_zero h₁ b]
        simp [hz, measureReal_nonneg]
    have hE := ENNReal.ofReal_le_ofReal hLower
    rwa [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (hNonneg K), ofReal_measureReal, ofReal_measureReal] at hE
  apply (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
  rw [ENNReal.ofReal_mul ha, ofReal_measureReal, hMeasure]
  calc
    ENNReal.ofReal a * ENNReal.ofReal L ≤ ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (S ω) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hSnonneg]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hSoft) _
    _ ≤ ENNReal.ofReal a * ∑' K, ∫⁻ ω, f K ω ∂μ := by
      rw [← lintegral_tsum (fun K => (hF K).aemeasurable)]
      exact mul_le_mul_right (lintegral_mono_ae (hFinite.mono fun ω hω =>
        sharedMarkedContactWeight_le_sum (U := U) G₁ G₂ b hω)) _
    _ ≤ ∑' K, law (A K) := by rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum hTerm

private def forestEvent (o₁ o₂ : Site d) : Set (SpreadWgt d R) :=
  {ω | Relation.ReflTransGen (freeForestEdge ω) o₁ o₂}

private theorem measurableSet_forestEvent (o₁ o₂ : Site d) : MeasurableSet (forestEvent (R := R) o₁ o₂) := by
  apply Measurable.setOf
  apply measurable_reachable _ o₁ o₂
  intro a b
  exact measurable_const.and (measurable_reachable (fun u v =>
    (measurable_const.and ((measurable_spreadWeight u v).le' (measurable_spreadWeight a b))).and
      measurable_const) a b).not

private theorem fixedPath_positive (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    (x : Site d) : 0 < (spreadLaw d R).real (forestEvent 0 x) := by
  have path := spreadAdj_reachable mf.range_pos x
  have hPath : ∃ I : Finset (SpreadBond d R), ∀ ω : SpreadWgt d R,
      (∀ e ∈ I, ω e ≤ spreadPc d R) → x ∈ spreadCluster ω (spreadPc d R : ℝ) 0 := by
    induction path with
    | refl => exact ⟨∅, fun _ _ => .refl⟩
    | @tail u v _ he ih =>
      obtain ⟨I, hI⟩ := ih
      let e : SpreadBond d R := ⟨s(u, v), he⟩
      refine ⟨insert e I, fun ω hω => (hI ω (fun f hf => hω f (Finset.mem_insert_of_mem hf))).tail ⟨he, ?_⟩⟩
      rw [spreadWeight_eq_label ω he]
      exact hω e (Finset.mem_insert_self e I)
  obtain ⟨I, hI⟩ := hPath
  let A := Set.pi (↑I : Set (SpreadBond d R)) (fun _ => Iic (spreadPc d R))
  have hA : (spreadLaw d R).real A = (spreadPc d R : ℝ) ^ I.card := by
    change (Measure.infinitePi (fun _ : SpreadBond d R => (volume : Measure unitInterval))).real A = _
    rw [show A = _ from rfl, rectangle_real _ I _ (fun _ _ => measurableSet_Iic)]
    simp [Measure.real, unitInterval.volume_Iic, (spreadPc d R).property.1]
  have hLe : (spreadLaw d R).real A ≤ (spreadLaw d R).real (forestEvent 0 x) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [spreadLaw_ae_injective (d := d) (R := R), hFinite] with ω hω hFin hA'
    exact finite_cluster_forest_connected hω (hFin 0) (hI ω hA')
  exact (hA.symm ▸ pow_pos (spreadPc_pos mf) I.card).trans_le hLe

private theorem bounded_forestLower (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    (r₀ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ x : Site d, rad x ≤ r₀ →
      c * k 6 x ≤ (spreadLaw d R).real (forestEvent 0 x) := by
  obtain ⟨z, _, hMin⟩ := Set.exists_min_image (box (0 : Site d) r₀)
    (fun x => (spreadLaw d R).real (forestEvent 0 x)) (box_finite 0 r₀) ⟨0, by simp [box, rad]⟩
  refine ⟨_, fixedPath_positive mf hFinite z, fun x hx => ?_⟩
  have hK : k 6 x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (sub_nonpos.mpr (Nat.cast_le.mpr mf.dim_gt_six.le))
  exact (mul_le_of_le_one_right (fixedPath_positive mf hFinite z).le hK).trans
    (hMin x (by simpa [box] using hx))

private theorem real_bound_across_partition {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (μ : Measure Ω) [IsFiniteMeasure μ] {H : I → Set Ω} {A : Set Ω} {c : ℝ}
    (hc : 0 ≤ c) (hH : ∀ i, MeasurableSet (H i)) (hA : MeasurableSet A)
    (hD : Pairwise (fun i j => Disjoint (H i) (H j)))
    (h : ∀ i, c * μ.real (H i) ≤ μ.real (H i ∩ A)) : c * μ.real (⋃ i, H i) ≤ μ.real A := by
  apply (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
  rw [ENNReal.ofReal_mul hc, ofReal_measureReal, ofReal_measureReal, measure_iUnion hD hH,
    ← ENNReal.tsum_mul_left]
  have hDi : Pairwise (fun i j => Disjoint (H i ∩ A) (H j ∩ A)) :=
    fun _ _ hne => (hD hne).mono Set.inter_subset_left Set.inter_subset_left
  calc
    (∑' i, ENNReal.ofReal c * μ (H i)) ≤ ∑' i, μ (H i ∩ A) := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hi := ENNReal.ofReal_le_ofReal (h i)
      rwa [ENNReal.ofReal_mul hc, ofReal_measureReal (measure_ne_top μ _),
        ofReal_measureReal (measure_ne_top μ _)] at hi
    _ = μ (⋃ i, H i ∩ A) := (measure_iUnion hDi (fun i => (hH i).inter hA)).symm
    _ ≤ μ A := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)

private theorem completionStratum_unique {o : Site d} {ℓ : ℝ} {m lambdaP : ℕ} {η energyBound β : ℝ}
    {ω : SpreadWgt d R} {s t : CompletionShape d}
    (hs : ω ∈ completionStratum o ℓ m lambdaP η energyBound β s)
    (ht : ω ∈ completionStratum o ℓ m lambdaP η energyBound β t) : s = t := by
  rcases s with ⟨n, P, G⟩
  rcases t with ⟨n', P', G'⟩
  obtain ⟨⟨hs, _⟩, rfl, rfl, _⟩ := hs
  obtain ⟨⟨ht, _⟩, hP, hG, _⟩ := ht
  obtain rfl := Option.some.inj (hs.symm.trans ht)
  subst P' G'
  rfl

private theorem goodCompletion_eq_iUnion (o : Site d) (ℓ : ℝ) (m lambdaP : ℕ) (η energyBound β : ℝ) :
    goodCompletion (R := R) o ℓ m lambdaP η energyBound β =
      ⋃ s : CompletionShape d, completionStratum o ℓ m lambdaP η energyBound β s := by
  ext ω
  constructor
  · rintro ⟨n, hn, hRest⟩
    exact Set.mem_iUnion.mpr ⟨(n, ordinaryPrimSites ω {o} n,
      ordinaryPrimSites ω {o} n \ firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊), hn, rfl, rfl, hRest⟩
  · intro h
    obtain ⟨_, hs⟩ := Set.mem_iUnion.mp h
    exact completionStratum_subset_good hs

private theorem completionStratum_softSetBounds {o : Site d} {ℓ : ℝ} {m lambdaP : ℕ}
    {η energyBound β lambdaStar : ℝ} {ω : SpreadWgt d R} {n : ℕ} {P G : Finset (Site d)}
    (h : ω ∈ completionStratum o ℓ m lambdaP η energyBound β (n, P, G))
    (hη : 0 ≤ η) (hLambda : (lambdaP : ℝ) ≤ lambdaStar) (hEnergy : energyBound ≤ lambdaStar) :
    softSetBounds G P lambdaStar η (m : ℝ) := by
  obtain ⟨⟨_, _, hSize₁, hSize₂⟩, hP, hG, hE, _⟩ := h
  rw [hP] at hSize₁ hSize₂
  have hDel : P \ G ⊆ firstOrdinarySites ω o ⌊η * (m : ℝ)⌋₊ := by
    intro z hz
    rw [← hG] at hz
    exact not_not.mp (fun hn => (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, hn⟩))
  refine ⟨hG ▸ Finset.sdiff_subset, Nat.cast_le.mpr hSize₁,
    (by exact_mod_cast hSize₂ : (P.card : ℝ) ≤ (lambdaP : ℝ) * (m : ℝ)).trans
      (mul_le_mul_of_nonneg_right hLambda (Nat.cast_nonneg _)), ?_,
    hE.trans (mul_le_mul_of_nonneg_right hEnergy (Nat.cast_nonneg _))⟩
  have ht (t : ℕ) : (firstOrdinarySites ω o t).card ≤ t := by
    cases t with
    | zero => simp [firstOrdinarySites]
    | succ t =>
      simpa [firstOrdinarySites, Nat.add_comm] using ordinaryPrimSites_card_le ω {o} t
  exact (Nat.cast_le.mpr ((Finset.card_le_card hDel).trans (ht _))).trans
    (Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg _)))

private theorem completionThreshold_bounds {ω : SpreadWgt d R} {o : Site d} {ℓ : ℝ}
    {m lambdaP n : ℕ} (hStep : completionStep ω o ℓ m lambdaP = some n)
    (hpc : (spreadPc d R : ℝ) < 1) (hω : ∀ e, ω e < 1) {e : SpreadBond d R}
    (he : prefixFrontier e (ordinaryPrimSites ω {o} n)) :
    spreadPc d R ≤ completionThreshold ω o n e ∧ completionThreshold ω o n e < 1 := by
  refine ⟨((completionThreshold_le_iff (completionThreshold ω o n e).property.1 e).mp le_rfl he).1, ?_⟩
  have hWin (j : ℕ) : (ordinaryWinner ω o j).2 < 1 := by
    dsimp only [ordinaryWinner, spreadWeight]
    split
    · exact hω _
    · norm_num
  rw [← recordedThreshold_eq hStep, recordedThreshold, recordedSites_eq hStep le_rfl, ite_eq_left he]
  change max 0 (min 1 _) < (1 : ℝ)
  have hMax : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (recordedComparison o (completionRecord ω o ℓ m lambdaP) e) < 1 := by
    rw [Finset.sup'_lt_iff]
    rintro (j | j) hj
    · exact hpc
    · change (if prefixFrontier e (recordedSites o (completionRecord ω o ℓ m lambdaP) j) then
          ((completionRecord ω o ℓ m lambdaP).2 j).2 else 0) < 1
      have hj' : j < n := Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj)
      split
      · simpa [completionRecord, hStep, hj'] using hWin j
      · norm_num
  exact max_lt (by norm_num) (min_lt_of_right_lt hMax)

private theorem halfCube_capturePrefix {ω : SpreadWgt d R} {o : Site d} {ℓ n : ℕ} {P : Finset (Site d)}
    (hP : ordinaryPrimSites ω {o} n = P) (hHalf : (P : Set (Site d)) ⊆ box o ⌊(ℓ : ℝ) / 2⌋₊) :
    capturePrefix R P (box o ℓ) (1 / 2 * (ℓ : ℝ)) := by
  have hHalfLe : (⌊(ℓ : ℝ) / 2⌋₊ : ℝ) ≤ (ℓ : ℝ) / 2 := Nat.floor_le (by positivity)
  refine ⟨fun u hu => ?_, ⟨ω, o, n, hP⟩, fun u hu v hv => ?_⟩
  · have hℓ : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg _
    exact Nat.cast_le.mp ((Nat.cast_le.mpr (hHalf hu)).trans (hHalfLe.trans (by linarith)))
  · have hu' := (Nat.cast_le.mpr (hHalf hu)).trans hHalfLe
    have hv' : (ℓ : ℝ) < (rad (v - o) : ℝ) := Nat.cast_lt.mpr (lt_of_not_ge hv)
    have hTriangle := dist_triangle v u o
    rw [dist_comm v u] at hTriangle
    simp only [dist_eq_norm, ← WP2.ModelChecks.rad_eq_norm] at hTriangle
    linarith

private theorem competing_for_two (competing : paperLemCompeting) (mf : MeanField d R)
    {Aq : ℝ} (hAq : 0 < Aq) : ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (o₁ o₂ : Site d) (P₁ P₂ : Finset (Site d)),
    Disjoint (box o₁ ℓ) (box o₂ ℓ) →
    capturePrefix R P₁ (box o₁ ℓ) (1 / 2 * (ℓ : ℝ)) →
    capturePrefix R P₂ (box o₂ ℓ) (1 / 2 * (ℓ : ℝ)) →
    ∀ θ : SpreadWgt d R, (∀ e, prefixFrontier e (P₁ ∪ P₂) → spreadPc d R ≤ θ e ∧ θ e < 1) →
    ∀ q : ℝ, (spreadPc d R : ℝ) < q → q ≤ (spreadPc d R : ℝ) + Aq / (ℓ : ℝ) ^ (2 : ℕ) →
    ∀ K : ExteriorFinset (P₁ ∪ P₂),
      let law := captureContinuationLaw R (P₁ ∪ P₂) (fun _ => 0) θ
      let H := exteriorEvent (R := R) (P₁ ∪ P₂) (exteriorRepresentative K).val K.val ∩ openEntrance P₁ P₂ K.val q
      Real.exp (-C * (ℓ : ℝ) ^ (-4 : ℤ) * ((P₁.card : ℝ) + (P₂.card : ℝ))) * law.real H ≤
        law.real (H ∩ captureEvent P₁ P₂ K.val (box o₁ ℓ) (box o₂ ℓ)) := by
  obtain ⟨ℓ₀, hℓ₀, C, hC, hComp⟩ := competing d R mf (1 / 2) Aq (by norm_num) hAq
  refine ⟨ℓ₀, hℓ₀, C, hC, fun ℓ hℓ o₁ o₂ P₁ P₂ hQ hP₁ hP₂ θ hθ q hq hq' K => ?_⟩
  let o : Fin 2 → Site d := ![o₁, o₂]
  let P : Fin 2 → Finset (Site d) := ![P₁, P₂]
  have hBoxes (i j : Fin 2) (h : i ≠ j) : Disjoint (box (o i) ℓ) (box (o j) ℓ) := by
    fin_cases i <;> fin_cases j <;> first | contradiction | exact hQ | exact hQ.symm
  have hPref (i : Fin 2) : capturePrefix R (P i) (box (o i) ℓ) (1 / 2 * (ℓ : ℝ)) := by
    fin_cases i
    · exact hP₁
    · exact hP₂
  have hU : Finset.univ.biUnion P = P₁ ∪ P₂ := by
    ext u
    simp [P, Fin.exists_fin_two]
  have hK : (K.val : Set (Site d)) ⊆ ((Finset.univ.biUnion P : Finset (Site d)) : Set (Site d))ᶜ :=
    hU.symm ▸ K.property.2
  have hBound := (hComp ℓ hℓ 2 (by decide) (by decide) o P hBoxes hPref (fun _ => 0) θ
    (hU.symm ▸ hθ) K.val hK (exteriorRepresentative K) q hq hq').2
  simpa [hU, Fin.forall_fin_two, Fin.sum_univ_two, o, P, exteriorEvent, openEntrance, captureEvent] using hBound

private theorem completionSize_comparison {ε : ℝ} (hε : 0 < ε) {r : ℕ}
    (hr : 16 * max 1 ⌈2 / ε⌉₊ ≤ r) :
    let ℓ := r / 8
    let m := completionSize ε (ℓ : ℝ)
    1 ≤ m ∧ (ε / (2 * 16 ^ (4 : ℕ))) * (r : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ ε * (r : ℝ) ^ (4 : ℕ) := by
  let ℓ := r / 8
  have hr16 : 16 ≤ r := (Nat.mul_le_mul_left _ (le_max_left _ _)).trans hr
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by dsimp [ℓ]; omega)
  have hrLe : (r : ℝ) / 16 ≤ ℓ := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show r ≤ ℓ * 16 by dsimp [ℓ]; omega)
  have hℓLe : (ℓ : ℝ) ≤ r := Nat.cast_le.mpr (Nat.div_le_self _ _)
  have hεℓ : 2 / ε ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [ℓ] at *; omega))
  have hTwo : 2 ≤ ε * (ℓ : ℝ) ^ (4 : ℕ) := by
    have hm := (div_le_iff₀ hε).mp hεℓ
    have hp : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ (4 : ℕ) := by
      simpa using (pow_right_mono₀ hℓ1 (show 1 ≤ (4 : ℕ) by decide))
    exact (by linarith : 2 ≤ ε * (ℓ : ℝ)).trans (mul_le_mul_of_nonneg_left hp hε.le)
  have hFloor : (ε * (ℓ : ℝ) ^ (4 : ℕ)) / 2 ≤ (completionSize ε ℓ : ℝ) := by
    have h := Nat.lt_floor_add_one (ε * (ℓ : ℝ) ^ (4 : ℕ))
    change _ ≤ (⌊ε * (ℓ : ℝ) ^ (4 : ℕ)⌋₊ : ℝ)
    linarith
  refine ⟨Nat.le_floor (show (↑(1 : ℕ) : ℝ) ≤ ε * (ℓ : ℝ) ^ (4 : ℕ) by
    push_cast; linarith), ?_, ?_⟩
  · calc
      _ = ε * ((r : ℝ) / 16) ^ (4 : ℕ) / 2 := by ring
      _ ≤ ε * (ℓ : ℝ) ^ (4 : ℕ) / 2 := by gcongr
      _ ≤ _ := hFloor
  · exact (Nat.floor_le (by positivity)).trans (by gcongr)

private theorem threshold_scale {m : ℕ} {r cm β : ℝ} (hr : 0 < r) (hcm : 0 < cm) (hβ : 0 ≤ β)
    (hm : cm * r ^ (4 : ℕ) ≤ (m : ℝ)) :
    β / Real.sqrt m ≤ (β / Real.sqrt cm) * r ^ (-2 : ℤ) := by
  have hr' : 0 ≤ r ^ (2 : ℕ) := by positivity
  have h := Real.sqrt_le_sqrt hm
  have hs : Real.sqrt (r ^ (4 : ℕ)) = r ^ (2 : ℕ) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sqrt_sq hr']
  rw [Real.sqrt_mul hcm.le, hs] at h
  rw [zpow_neg, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left hβ (mul_pos (Real.sqrt_pos.2 hcm) (by positivity)) h

private theorem forest_power_comparison {d : ℕ} {r m cm : ℝ} (hr : 0 < r) (hcm : 0 < cm)
    (hm : cm * r ^ (4 : ℕ) ≤ m) :
    cm ^ (2 : ℕ) * r ^ (6 - (d : ℝ)) ≤
      (r ^ (-2 : ℤ)) ^ (2 : ℕ) * m ^ (2 : ℕ) * r ^ (2 - (d : ℝ)) := by
  calc
    _ = (r ^ (-2 : ℤ)) ^ (2 : ℕ) * (cm * r ^ (4 : ℕ)) ^ (2 : ℕ) * r ^ (2 - (d : ℝ)) := by
      rw [show (6 - (d : ℝ)) = ((4 : ℕ) : ℝ) + (2 - (d : ℝ)) by norm_num; ring,
        Real.rpow_add hr, Real.rpow_natCast, zpow_neg]
      field_simp
    _ ≤ _ := by gcongr

private theorem forestLower_large (completedLaw : paperLemCompletedLaw)
    (location : paperLemCompletedLocation) (prefixBound : paperLemCompletedPrefix)
    (twoSoft : paperLemTwoSoftSets) (competing : paperLemCompeting) (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ x : Site d, r₀ ≤ rad x →
      c * k 6 x ≤ (spreadLaw d R).real (forestEvent 0 x) := by
  obtain ⟨lambdaP, hLambdaP, ε, energyBound, cHist, hε, hEnergy, hHist, hHistories⟩ :=
    forestLower_two_histories location prefixBound d R mf
  let lambdaStar := max (lambdaP : ℝ) (max energyBound 1)
  have hLambda : (lambdaP : ℝ) ≤ lambdaStar := le_max_left _ _
  have hEnergyStar : energyBound ≤ lambdaStar := (le_max_left _ _).trans (le_max_right _ _)
  have hStar : 1 ≤ lambdaStar := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨η₀, hη₀, hSoft⟩ := twoSoft d R mf lambdaStar hStar
  let η := min η₀ (1 / 8)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη₁ : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hηSmall : η < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨β, hβ, rHist, hrHist, hHistory⟩ := hHistories η hη hηSmall
  let cm := ε / (2 * 16 ^ (4 : ℕ))
  have hcm : 0 < cm := by dsimp [cm]; positivity
  have hcmε : cm ≤ ε := div_le_self hε.le (by norm_num)
  obtain ⟨cSoft, hcSoft, hSoft⟩ := hSoft 1 zero_lt_one
  obtain ⟨rSoft, _, hSoft⟩ := hSoft cm ε hcm hcmε η hη (min_le_left _ _)
  let β' := β / Real.sqrt cm
  let Aq := β' + 1
  have hAq : 0 < Aq := by dsimp [Aq, β']; positivity
  obtain ⟨ℓCapture, hℓCapture, C, hC, hCompeting⟩ := competing_for_two competing mf hAq
  let a := Real.exp (-C * (2 * (lambdaP : ℝ) * ε))
  have ha : 0 < a := Real.exp_pos _
  have hpc := spreadPc_lt_one mf hFinite
  have hWeights : ∀ᵐ ω ∂spreadLaw d R, ∀ e, ω e < 1 := by
    apply spreadLaw_coordinate_ae (fun u => u < 1)
    have h : ∀ᵐ u ∂(volume : Measure unitInterval), u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [h] with u hu
    change (u : ℝ) < 1
    exact lt_of_le_of_ne u.property.2 (fun h => hu (Subtype.ext h))
  let r₀ := max rHist (max rSoft (16 * max ℓCapture (max 1 ⌈2 / ε⌉₊)))
  refine ⟨a * cSoft * cm ^ 2 * cHist ^ 2, by positivity, r₀, fun x hx => ?_⟩
  have hRad : rad ((0 : Site d) - x) = rad x := by
    exact_mod_cast (show (rad ((0 : Site d) - x) : ℝ) = (rad x : ℝ) by
      simp [WP2.ModelChecks.rad_eq_norm])
  let r := (rad x : ℝ)
  let ℓ := rad x / 8
  let m := completionSize ε (ℓ : ℝ)
  have hrHist' : rHist ≤ rad x := (le_max_left _ _).trans hx
  have hr : 0 < r := Nat.cast_pos.mpr (by omega)
  have hr₁ : 1 ≤ r := by
    change (1 : ℝ) ≤ (rad x : ℝ)
    exact_mod_cast (hrHist.trans hrHist')
  have hrSoft : rSoft ≤ rad ((0 : Site d) - x) := hRad.symm ▸
    ((le_max_left rSoft _).trans ((le_max_right rHist _).trans hx))
  have hLarge : 16 * max ℓCapture (max 1 ⌈2 / ε⌉₊) ≤ rad x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hℓ : ℓCapture ≤ ℓ := by dsimp [ℓ]; omega
  have hℓpos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓr : (ℓ : ℝ) ≤ r := Nat.cast_le.mpr (Nat.div_le_self _ _)
  obtain ⟨hm, hmLower, hmUpper⟩ := completionSize_comparison hε
    ((Nat.mul_le_mul_left 16 (le_max_right ℓCapture _)).trans hLarge)
  have hSizeUpper : (m : ℝ) ≤ ε * (ℓ : ℝ) ^ (4 : ℕ) := Nat.floor_le (by positivity)
  have hHalfRadius : ⌊(ℓ : ℝ) / 2⌋₊ ≤ ⌊r / 10⌋₊ := by
    have hℓ8 : (ℓ : ℝ) * 8 ≤ r := by
      dsimp only [r]
      exact_mod_cast (show ℓ * 8 ≤ rad x by dsimp [ℓ]; omega)
    exact Nat.floor_mono (by linarith)
  let b : unitInterval := ⟨r ^ (-2 : ℤ), by
    rw [zpow_neg]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hr₁)⟩⟩
  let q := (spreadPc d R : ℝ) + Aq * (b : ℝ)
  have hb : 0 < (b : ℝ) := zpow_pos hr _
  have hq : (spreadPc d R : ℝ) < q := lt_add_of_pos_right _ (mul_pos hAq hb)
  have hqUpper : q ≤ (spreadPc d R : ℝ) + Aq / (ℓ : ℝ) ^ (2 : ℕ) := by
    dsimp only [q, b]
    rw [zpow_neg, ← div_eq_mul_inv]
    gcongr
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hℓr 2
  have hThresholdSize : β / Real.sqrt m ≤ β' * (b : ℝ) := threshold_scale hr hcm hβ.le hmLower
  have hBoxes := forestCubes_disjoint (0 : Site d) x (by rw [hRad]; omega)
  rw [hRad] at hBoxes
  let μ := spreadLaw d R
  let H₁ := goodCompletion (R := R) (0 : Site d) (ℓ : ℝ) m lambdaP η energyBound β
  let H₂ := goodCompletion (R := R) x (ℓ : ℝ) m lambdaP η energyBound β
  have hHistoryMass : cHist ^ 2 ≤ μ.real (H₁ ∩ H₂) := by
    simpa only [hRad] using hHistory 0 x (hRad.symm ▸ hrHist')
  let H (s : CompletionShape d × CompletionShape d) :=
    completionStratum (R := R) (0 : Site d) (ℓ : ℝ) m lambdaP η energyBound β s.1 ∩
    completionStratum (R := R) x (ℓ : ℝ) m lambdaP η energyBound β s.2
  have hH (s : CompletionShape d × CompletionShape d) : MeasurableSet (H s) :=
    (measurableSet_completionStratum hη₁ s.1).inter (measurableSet_completionStratum hη₁ s.2)
  have hHD : Pairwise (fun s t => Disjoint (H s) (H t)) := fun s t hne => Set.disjoint_left.mpr
    fun ω hs ht => hne (Prod.ext (completionStratum_unique hs.1 ht.1) (completionStratum_unique hs.2 ht.2))
  have hUnion : (⋃ s, H s) = H₁ ∩ H₂ := by
    change _ = goodCompletion 0 (ℓ : ℝ) m lambdaP η energyBound β ∩
      goodCompletion x (ℓ : ℝ) m lambdaP η energyBound β
    rw [goodCompletion_eq_iUnion, goodCompletion_eq_iUnion]
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, H]
    exact ⟨fun ⟨s, h₁, h₂⟩ => ⟨⟨s.1, h₁⟩, ⟨s.2, h₂⟩⟩, fun ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ => ⟨(s, t), hs, ht⟩⟩
  let L := cSoft * (b : ℝ) ^ (2 : ℕ) * (m : ℝ) ^ (2 : ℕ) * r ^ (2 - (d : ℝ))
  have hL : 0 < L := by dsimp [L]; positivity
  have hFiber (s : CompletionShape d × CompletionShape d) :
      (a * L) * μ.real (H s) ≤ μ.real (H s ∩ forestEvent 0 x) := by
    rcases s with ⟨⟨n₁, P₁, G₁⟩, ⟨n₂, P₂, G₂⟩⟩
    let s : CompletionShape d × CompletionShape d := ((n₁, P₁, G₁), (n₂, P₂, G₂))
    change (a * L) * μ.real (H s) ≤ μ.real (H s ∩ forestEvent 0 x)
    by_cases hNonempty : (H s).Nonempty
    · obtain ⟨past, hpast⟩ := hNonempty
      have hInterior₁ : (P₁ : Set (Site d)) ⊆ box 0 ℓ \ cubeRim R (box 0 ℓ) := by
        rw [← hpast.1.2.1]
        simpa only [Nat.floor_natCast] using ((completionStep_eq_some_iff ..).mp hpast.1.1.1).1.2.2.1
      have hInterior₂ : (P₂ : Set (Site d)) ⊆ box x ℓ \ cubeRim R (box x ℓ) := by
        rw [← hpast.2.2.1]
        simpa only [Nat.floor_natCast] using ((completionStep_eq_some_iff ..).mp hpast.2.1.1).1.2.2.1
      have hP₁ : (P₁ : Set (Site d)) ⊆ box 0 ℓ := fun u hu => (hInterior₁ hu).1
      have hP₂ : (P₂ : Set (Site d)) ⊆ box x ℓ := fun u hu => (hInterior₂ hu).1
      have hDisP : Disjoint P₁ P₂ := Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
        Set.disjoint_left.mp hBoxes (hP₁ h₁) (hP₂ h₂))
      have hBounds₁ := completionStratum_softSetBounds hpast.1 hη.le hLambda hEnergyStar
      have hBounds₂ := completionStratum_softSetBounds hpast.2 hη.le hLambda hEnergyStar
      have hHalf₁ : (P₁ : Set (Site d)) ⊆ box 0 ⌊(ℓ : ℝ) / 2⌋₊ := hpast.1.2.1 ▸ hpast.1.1.2.1
      have hHalf₂ : (P₂ : Set (Site d)) ⊆ box x ⌊(ℓ : ℝ) / 2⌋₊ := hpast.2.2.1 ▸ hpast.2.1.2.1
      have hPref₁ := halfCube_capturePrefix hpast.1.2.1 hHalf₁
      have hPref₂ := halfCube_capturePrefix hpast.2.2.1 hHalf₂
      let U := P₁ ∪ P₂
      let A := captureUnion (R := R) P₁ P₂ G₁ G₂ (box 0 ℓ) (box x ℓ)
      let θ := jointThreshold (R := R) (0 : Site d) x (ℓ : ℝ) m lambdaP n₁ n₂
      have hA := measurableSet_captureUnion (R := R) (G₁ := G₁) (G₂ := G₂) hBoxes hP₁ hP₂
      have hASoft : L ≤ ∫ ω, sharedMarkedContactWeight ω (U : Set (Site d))ᶜ G₁ G₂ b ∂μ := by
        have h := hSoft 0 x hrSoft (m : ℝ) (by simpa only [hRad] using hmLower)
          (by simpa only [hRad] using hmUpper) P₁ P₂ G₁ G₂
          (fun u hu => by rw [hRad]; exact (hHalf₁ hu).trans hHalfRadius)
          (fun u hu => by rw [hRad]; exact (hHalf₂ hu).trans hHalfRadius) hBounds₁ hBounds₂
        simpa only [L, b, r, hRad, one_mul] using h
      have hAPos (ω : SpreadWgt d R) (hw : ω ∈ H s) (hω : ∀ e, ω e < 1) :
          a * L ≤ (captureContinuationLaw R U (fun _ => 0) (θ ω)).real A := by
        have hbonds : Disjoint (cubeBonds R (box (0 : Site d) ℓ)) (cubeBonds R (box x ℓ)) :=
          cubeBonds_disjoint hBoxes
        have hθ₁ (e : SpreadBond d R) (he : prefixFrontier e P₁) :
            θ ω e = completionThreshold ω 0 n₁ e := by
          have hh := frontiers_in_cube hInterior₁ he
          unfold θ jointThreshold
          rw [Nat.floor_natCast, ite_eq_left hh]
          exact recordedThreshold_eq hw.1.1.1 e
        have hθ₂ (e : SpreadBond d R) (he : prefixFrontier e P₂) :
            θ ω e = completionThreshold ω x n₂ e := by
          have hh : e ∉ cubeBonds R (box 0 ℓ) := fun hh =>
            Set.disjoint_left.mp hbonds hh (frontiers_in_cube hInterior₂ he)
          unfold θ jointThreshold
          rw [Nat.floor_natCast, ite_eq_right hh]
          exact recordedThreshold_eq hw.2.1.1 e
        have hθ (e : SpreadBond d R) (he : prefixFrontier e U) : spreadPc d R ≤ θ ω e ∧ θ ω e < 1 := by
          rcases (frontier_of_union hBoxes hInterior₁ hInterior₂ e).mp he with he | he
          · rw [hθ₁ e he]
            exact completionThreshold_bounds hw.1.1.1 hpc hω (hw.1.2.1.symm ▸ he)
          · rw [hθ₂ e he]
            exact completionThreshold_bounds hw.2.1.1 hpc hω (hw.2.2.1.symm ▸ he)
        have hθLate (K : ExteriorFinset U) (e : SpreadBond d R)
            (he : bondAcross e (G₁ : Set (Site d)) K.val ∨ bondAcross e (G₂ : Set (Site d)) K.val) :
            (θ ω e : ℝ) + (b : ℝ) ≤ q := by
          have hLate : (θ ω e : ℝ) ≤ (spreadPc d R : ℝ) + β / Real.sqrt m := by
            rcases he with he | he
            · obtain ⟨u, hu, huG⟩ := he.1
              obtain ⟨v, hv, hvK⟩ := he.2
              have hvP : v ∉ P₁ := fun h => K.property.2 hvK (Finset.mem_union_left _ h)
              rw [hθ₁ e ⟨⟨u, hu, hBounds₁.1 huG⟩, v, hv, hvP⟩]
              exact hw.1.2.2.2.2 e ⟨he.1, v, hv, hvP⟩
            · obtain ⟨u, hu, huG⟩ := he.1
              obtain ⟨v, hv, hvK⟩ := he.2
              have hvP : v ∉ P₂ := fun h => K.property.2 hvK (Finset.mem_union_right _ h)
              rw [hθ₂ e ⟨⟨u, hu, hBounds₂.1 huG⟩, v, hv, hvP⟩]
              exact hw.2.2.2.2.2 e ⟨he.1, v, hv, hvP⟩
          dsimp only [q, Aq]
          linarith
        have hCard : (P₁.card : ℝ) + (P₂.card : ℝ) ≤ (2 * (lambdaP : ℝ) * ε) * (ℓ : ℝ) ^ (4 : ℕ) := by
          have h₁ : (P₁.card : ℝ) ≤ (lambdaP : ℝ) * (m : ℝ) := by
            rw [← hw.1.2.1]
            exact_mod_cast hw.1.1.2.2.2
          have h₂ : (P₂.card : ℝ) ≤ (lambdaP : ℝ) * (m : ℝ) := by
            rw [← hw.2.2.1]
            exact_mod_cast hw.2.1.2.2.2
          have h₃ := mul_le_mul_of_nonneg_left hSizeUpper (Nat.cast_nonneg (α := ℝ) lambdaP)
          linarith
        have hExponent : (ℓ : ℝ) ^ (-4 : ℤ) * ((P₁.card : ℝ) + (P₂.card : ℝ)) ≤ 2 * (lambdaP : ℝ) * ε := by
          have h := mul_le_mul_of_nonneg_left hCard (zpow_pos hℓpos (-4 : ℤ)).le
          have heq : (ℓ : ℝ) ^ (-4 : ℤ) * ((2 * (lambdaP : ℝ) * ε) * (ℓ : ℝ) ^ (4 : ℕ)) =
              2 * (lambdaP : ℝ) * ε := by
            rw [zpow_neg]
            field_simp
          exact h.trans_eq heq
        have hCaptureFactor : a ≤ Real.exp (-C * (ℓ : ℝ) ^ (-4 : ℤ) * ((P₁.card : ℝ) + (P₂.card : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_left hExponent hC.le
          linarith
        apply captureUnion_lower hBoxes hP₁ hInterior₂ hDisP hBounds₁.1 hBounds₂.1 hFinite (θ ω) b q a L ha.le hL
          hθ hθLate _ hASoft
        intro K
        exact (mul_le_mul_of_nonneg_right hCaptureFactor measureReal_nonneg).trans
          (hCompeting ℓ hℓ 0 x P₁ P₂ hBoxes hPref₁ hPref₂ (θ ω) hθ q hq hqUpper K)
      have hmA := labelInfo_le (cubeBonds R (U : Set (Site d)))ᶜ A hA
      have hRestrict : ∀ᵐ ω ∂μ.restrict (H s),
          a * L ≤ (captureContinuationLaw R U (fun _ => 0) (θ ω)).real A := by
        filter_upwards [ae_restrict_mem (hH s), ae_restrict_of_ae hWeights] with ω hw hω
        exact hAPos ω hw hω
      have hIntegral := integral_mono_ae (integrable_const (a * L))
        (integrable_continuation_real (μ.restrict (H s)) U (measurable_jointThreshold ..) hmA) hRestrict
      change ∫ ω in H s, a * L ∂μ ≤ _ at hIntegral
      rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real (H s))] at hIntegral
      have hRecord := two_records_continuation completedLaw mf (energyBound := energyBound) (β := β)
        hm hLambdaP (Nat.cast_nonneg ℓ) hη₁
        (by simpa only [Nat.floor_natCast] using hBoxes) s.1 s.2 hA
      have hEvent : μ.real (H s ∩ A) ≤ μ.real (H s ∩ forestEvent 0 x) := by
        apply ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
        filter_upwards [spreadLaw_ae_injective (d := d) (R := R)] with ω hω hw
        have hClosed (e : SpreadBond d R) (he : prefixFrontier e U) : spreadPc d R < ω e := by
          rcases (frontier_of_union hBoxes hInterior₁ hInterior₂ e).mp he with he | he
          · exact ((completionStep_eq_some_iff ..).mp hw.1.1.1.1).1.2.2.2 e (hw.1.1.2.1.symm ▸ he)
          · exact ((completionStep_eq_some_iff ..).mp hw.1.2.1.1).1.2.2.2 e (hw.1.2.2.1.symm ▸ he)
        exact ⟨hw.1, captureUnion_connects hω hClosed hw.1.1.2.1 hw.1.2.2.1 hw.2⟩
      exact (hIntegral.trans_eq hRecord.symm).trans hEvent
    · rw [Set.not_nonempty_iff_eq_empty.mp hNonempty, Set.empty_inter, measureReal_empty, mul_zero]
  have hLower := real_bound_across_partition μ (mul_nonneg ha.le hL.le) hH
    (measurableSet_forestEvent 0 x) hHD hFiber
  rw [hUnion] at hLower
  have hDim : (6 - (d : ℝ)) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr mf.dim_gt_six.le)
  have hKernel : k 6 x ≤ r ^ (6 - (d : ℝ)) := Real.rpow_le_rpow_of_nonpos hr (by dsimp [r]; linarith) hDim
  have hPow := forest_power_comparison (d := d) hr hcm hmLower
  calc
    _ ≤ (a * cSoft * cm ^ 2 * cHist ^ 2) * r ^ (6 - (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hKernel (by positivity)
    _ = a * cSoft * (cm ^ 2 * r ^ (6 - (d : ℝ))) * cHist ^ 2 := by ring
    _ ≤ (a * L) * cHist ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hPow (mul_nonneg ha.le hcSoft.le)
      simpa only [L, b, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg cHist)
    _ ≤ (a * L) * μ.real (H₁ ∩ H₂) := mul_le_mul_of_nonneg_left hHistoryMass (by positivity)
    _ ≤ _ := hLower

/-- The forest lower bound (paper lines 2405–2472). Result 7 at `δ = 0`
supplies critical finiteness for lines 2455–2456 and 2460–2464. -/
theorem forestLower_of_inputs :
    paperLemPercolationInputs → paperLemCompletedLaw → paperLemCompletedLocation →
    paperLemCompletedPrefix → paperLemTwoSoftSets → paperLemOneSoftSet →
    paperLemCompeting → paperPropForestLower := by
  intro percolation completedLaw location prefixBound twoSoft _oneSoft competing d R mf
  have hFinite := criticalFiniteness_of_percolationInputs percolation d R mf
  obtain ⟨cLarge, hLarge, r₀, hFar⟩ :=
    forestLower_large completedLaw location prefixBound twoSoft competing mf hFinite
  obtain ⟨cSmall, hSmall, hNear⟩ := bounded_forestLower mf hFinite r₀
  refine ⟨min cLarge cSmall, lt_min hLarge hSmall, fun x => ?_⟩
  have hK : 0 ≤ k 6 x := Real.rpow_nonneg (by positivity) _
  rcases le_total r₀ (rad x) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hK).trans (hFar x h)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hK).trans (hNear x h)

end MSF.Highdim

end
