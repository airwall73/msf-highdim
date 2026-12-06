import MSF.Highdim.ProofPropPoint
import MSF.Highdim.ProofPropUpper

/-! Exploration at a fixed level, Lemma 9 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open scoped Classical

open private connectedIn cubeTwoPointBounds rootMass twoPointIn weakVisitProb
  from MSF.Highdim.StatementsA
open private measurable_reflTransGen measurable_weakPrimAt measurable_weakPrimNext measurable_weakWeight
  weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private arrival_off_domain conv_eq_sum_at_source conv_tsum_at_source kernel_two_pos K_nonneg
  mem_weakPrimVisited_iff oneR_nonneg parent_mem_preContact phi_nonneg prefix_off_domain
  rad_le_of_spreadAdj rad_triangle weakPrimEdge_minimizes from MSF.Highdim.ProofDyadicDensity
open private cubeBonds measurableSet_labelInfo measurable_spreadOpened spreadLaw_probability
  spreadLaw_real_inter spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private contactSet_update incidentEdge spreadPc_lt_one_of_meanField weakExit_map_eval weakMarginal
  weakPrimNext_congr weakWeight_incident weakWeight_update_of_ne from MSF.Highdim.ProofPropPoint
open private measurable_weakLabels reachable_translate resampleLabels spreadAdj_translate
  spreadWeight_translate translateBond translateBond_injective translateLabels weakLabels
  weakLabels_map weakLabels_weight weakThreshold weakThreshold_edge from MSF.Highdim.ProofPropUpper

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure

local instance explorationOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

variable {d R : ℕ} {D : Finset (Site d)}

private theorem measurable_visited (o : D) (n : ℕ) :
    Measurable fun ω : WeakExitWgt R D => weakPrimVisited ω o n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (fun a : Finset (Site d) × Option (Site d × Site d) =>
      match a.2 with | some e => insert e.2 a.1 | none => a.1)).comp
      (ih.prodMk (measurable_weakPrimNext ih))

private theorem measurable_winner (o : D) (n : ℕ) :
    Measurable fun ω : WeakExitWgt R D => weakPrimEdge ω o n :=
  measurable_weakPrimNext (measurable_visited o n)

private theorem visited_mono (ω : WeakExitWgt R D) (o : D) : Monotone (weakPrimVisited ω o) := by
  intro n m h z hz
  obtain ⟨j, hj, hAt⟩ := (mem_weakPrimVisited_iff ω o z n).mp hz
  exact (mem_weakPrimVisited_iff ω o z m).mpr ⟨j, hj.trans h, hAt⟩

private theorem at_succ_iff {ω : WeakExitWgt R D} {o : D} {n : ℕ} {z : Site d} :
    weakPrimAt ω o (n + 1) = some z ↔ ∃ u, weakPrimEdge ω o n = some (u, z) := by
  cases h : weakPrimEdge ω o n with
  | none => simp [weakPrimAt, h]
  | some e => rcases e with ⟨u, v⟩; simp [weakPrimAt, h, eq_comm]

/-- A fixed visited set determines which labels can affect the history through
the next comparison (lines 1281–1286). -/
private theorem history_congr {ω η : WeakExitWgt R D} (o : D) (n : ℕ)
    (h : ∀ u ∈ weakPrimVisited ω o n, ∀ v, spreadAdj R u v →
      spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v) :
    weakPrimVisited ω o n = weakPrimVisited η o n ∧ weakPrimEdge ω o n = weakPrimEdge η o n := by
  have hSeen : weakPrimVisited ω o n = weakPrimVisited η o n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hPrev u (hu : u ∈ weakPrimVisited ω o n) := h u (visited_mono ω o (Nat.le_succ n) hu)
      have hs := ih hPrev
      have he : weakPrimNext ω (weakPrimVisited ω o n) = weakPrimNext η (weakPrimVisited ω o n) :=
        weakPrimNext_congr fun u v hu _ ha => hPrev u hu v ha
      rw [weakPrimVisited, weakPrimVisited, ← hs, he]
  refine ⟨hSeen, ?_⟩
  unfold weakPrimEdge
  rw [← hSeen]
  exact weakPrimNext_congr fun u v hu _ ha => h u hu v ha

private def priorSites (ω : WeakExitWgt R D) (o : D) : ℕ → Finset (Site d)
  | 0 => ∅
  | n + 1 => weakPrimVisited ω o n

private theorem priorSites_mono (ω : WeakExitWgt R D) (o : D) : Monotone (priorSites ω o) := by
  intro n m h
  cases n with
  | zero => exact Finset.empty_subset _
  | succ n =>
    cases m with
    | zero => omega
    | succ m => exact visited_mono ω o (by omega : n ≤ m)

private theorem at_not_mem_priorSites {ω : WeakExitWgt R D} {o : D} {z : Site d} {n : ℕ}
    (h : weakPrimAt ω o n = some z) : z ∉ priorSites ω o n := by
  cases n with
  | zero => simp [priorSites]
  | succ n =>
    obtain ⟨u, hu⟩ := at_succ_iff.mp h
    exact (weakPrimEdge_minimizes hu).1.2.2.1

private theorem at_time_unique {ω : WeakExitWgt R D} {o : D} {z : Site d} {n m : ℕ}
    (hn : weakPrimAt ω o n = some z) (hm : weakPrimAt ω o m = some z) : n = m := by
  have hLe {i j : ℕ} (hi : weakPrimAt ω o i = some z) (hj : weakPrimAt ω o j = some z) : i ≤ j := by
    apply le_of_not_gt
    intro h
    cases i with
    | zero => omega
    | succ i =>
      exact at_not_mem_priorSites hi ((mem_weakPrimVisited_iff ω o z i).mpr ⟨j, by omega, hj⟩)
  exact le_antisymm (hLe hn hm) (hLe hm hn)

/-- An entrance at the root, across the boundary of the allowed region, or
across an edge above the level being tested. -/
private def entersAt (ω : WeakExitWgt R D) (o : D) (q : ℝ) (A : Set (Site d))
    (z : Site d) : ℕ → Prop
  | 0 => z = o.val
  | n + 1 => ∃ u, weakPrimEdge ω o n = some (u, z) ∧
      (u ∉ A ∨ q < spreadWeight (weakExitExtend ω) u z)

private theorem entersAt_visit {ω : WeakExitWgt R D} {o : D} {q : ℝ} {A : Set (Site d)}
    {z : Site d} {n : ℕ} (h : entersAt ω o q A z n) : weakPrimAt ω o n = some z := by
  cases n with
  | zero => exact congrArg some h.symm
  | succ n => exact at_succ_iff.mpr (h.imp fun _ hu => hu.1)

private theorem entersAt_prior_subset {ω : WeakExitWgt R D} {o : D} {q : ℝ} {A : Set (Site d)}
    {z : Site d} {n : ℕ} (h : entersAt ω o q A z n) : priorSites ω o n ⊆ D := by
  cases n with
  | zero => exact Finset.empty_subset _
  | succ n => obtain ⟨u, hu, _⟩ := h; exact (weakPrimEdge_minimizes hu).1.1

/-- Follow the attachment edges back to the first entrance along this path.
Every edge of the remaining path lies in the region unvisited at that entrance
(lines 1278–1291 and 1321–1328). -/
private theorem visit_has_entrance (ω : WeakExitWgt R D) (o : D) (q : ℝ)
    (A : Set (Site d)) (n : ℕ) (y : Site d) (hy : y ∈ A) (hAt : weakPrimAt ω o n = some y) :
    ∃ i ≤ n, ∃ z, entersAt ω o q A z i ∧
      connectedIn (A \ (priorSites ω o i : Set (Site d))) (spreadOpened (weakExitExtend ω) q) z y := by
  induction n using Nat.strong_induction_on generalizing y with
  | h n ih =>
    by_cases hEnter : entersAt ω o q A y n
    · have hm : y ∈ A \ (priorSites ω o n : Set (Site d)) := ⟨hy, at_not_mem_priorSites hAt⟩
      exact ⟨n, le_rfl, y, hEnter, hm, hm, .refl⟩
    cases n with
    | zero => exact (hEnter (Option.some.inj hAt).symm).elim
    | succ n =>
      obtain ⟨u, hu⟩ := at_succ_iff.mp hAt
      have hMin := (weakPrimEdge_minimizes hu).1
      have huA : u ∈ A := by by_contra h; exact hEnter ⟨u, hu, Or.inl h⟩
      have hOpen : spreadOpened (weakExitExtend ω) q u y :=
        ⟨hMin.2.2.2, le_of_not_gt (fun h => hEnter ⟨u, hu, Or.inr h⟩)⟩
      obtain ⟨j, hj, hAtU⟩ := (mem_weakPrimVisited_iff ω o u n).mp hMin.2.1
      obtain ⟨i, hi, z, hEntrance, hz, hu', hPath⟩ := ih j (by omega) u huA hAtU
      have hy' : y ∈ A \ (priorSites ω o i : Set (Site d)) :=
        ⟨hy, fun h => at_not_mem_priorSites hAt (priorSites_mono ω o (by omega : i ≤ n + 1) h)⟩
      exact ⟨i, by omega, z, hEntrance, hz, hy', hPath.tail ⟨hu', hy', hOpen⟩⟩

private theorem weakWeight_eq_of_eqOn {ω η : WeakExitWgt R D} {E : Set (SpreadBond d R)}
    (h : EqOn ω η {e | e.val ∈ E}) {u v : Site d} (hu : u ∈ D) (ha : spreadAdj R u v)
    (he : (⟨s(u, v), ha⟩ : SpreadBond d R) ∈ E) :
    spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v := by
  rw [weakWeight_incident ω hu ha, weakWeight_incident η hu ha, h he]

private theorem weakExit_real_inter {E F : Set (SpreadBond d R)} {H T : Set (WeakExitWgt R D)}
    (h : Disjoint E F) (hH : MeasurableSet H) (hT : MeasurableSet T)
    (hHist : ∀ ⦃ω η⦄, EqOn ω η {e : IncidentBond R D | e.val ∈ E} → ω ∈ H → η ∈ H)
    (hTest : ∀ ⦃ω η⦄, EqOn ω η {e : IncidentBond R D | e.val ∈ F} → ω ∈ T → η ∈ T) :
    (weakExitLaw R D).real (H ∩ T) = (weakExitLaw R D).real H * (weakExitLaw R D).real T := by
  rw [← weakLabels_map D, map_measureReal_apply (measurable_weakLabels D) (hH.inter hT),
    map_measureReal_apply (measurable_weakLabels D) hH, map_measureReal_apply (measurable_weakLabels D) hT]
  change (spreadLaw d R).real (_ ∩ _) = _
  exact spreadLaw_real_inter h
    (measurableSet_labelInfo (measurable_weakLabels D hH) fun ω η he =>
      hHist (fun e hE => congrArg (Icc.convexComb (weakThreshold (D : Set (Site d)) e.val) 1) (he hE)))
    (measurableSet_labelInfo (measurable_weakLabels D hT) fun ω η he =>
      hTest (fun e hF => congrArg (Icc.convexComb (weakThreshold (D : Set (Site d)) e.val) 1) (he hF)))

private def connection (A : Set (Site d)) (q : ℝ) (z y : Site d) : Set (WeakExitWgt R D) :=
  {ω | connectedIn A (spreadOpened (weakExitExtend ω) q) z y}

private theorem measurable_connection (A : Set (Site d)) (q : ℝ) (z y : Site d) :
    MeasurableSet (connection (D := D) (R := R) A q z y) :=
  (measurable_const.and (measurable_const.and (measurable_reflTransGen
    (fun u v => measurable_const.and (measurable_const.and (measurable_const.and
      ((measurable_weakWeight u v).le' measurable_const)))) z y))).setOf

private theorem connection_congr {ω η : WeakExitWgt R D} {A : Set (Site d)} {q : ℝ} {z y : Site d}
    (h : ∀ u ∈ A, ∀ v ∈ A, spreadAdj R u v →
      spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v)
    (hc : ω ∈ connection A q z y) : η ∈ connection A q z y := by
  refine ⟨hc.1, hc.2.1, Relation.ReflTransGen.mono (fun u v he => ?_) z y hc.2.2⟩
  exact ⟨he.1, he.2.1, he.2.2.1, (h u he.1 v he.2.1 he.2.2.1) ▸ he.2.2.2⟩

private theorem connection_probability {A : Set (Site d)} (hA : A ⊆ (D : Set (Site d)))
    (q : ℝ) (z y : Site d) :
    (weakExitLaw R D).real (connection A q z y) = twoPointIn R A q z y := by
  rw [← weakLabels_map D, map_measureReal_apply (measurable_weakLabels D) (measurable_connection A q z y)]
  congr 1
  ext ω
  have he u (hu : u ∈ A) v (hv : v ∈ A) (ha : spreadAdj R u v) :
      spreadWeight (weakExitExtend (weakLabels D ω)) u v = spreadWeight ω u v := by
    rw [weakLabels_weight ω (hA hu) ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
    simp only [resampleLabels, weakThreshold_edge (D : Set (Site d)) (hA hu) ha,
      ite_eq_left (hA hv), Icc.convexComb_zero_one]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨Relation.ReflTransGen.mono (fun u v h => ⟨h.1, h.2.1, h.2.2.1,
      (he u h.1 v h.2.1 h.2.2.1) ▸ h.2.2.2⟩) z y,
    Relation.ReflTransGen.mono (fun u v h => ⟨h.1, h.2.1, h.2.2.1,
      (he u h.1 v h.2.1 h.2.2.1).symm ▸ h.2.2.2⟩) z y⟩

private def entranceRecord (o : D) (q : ℝ) (A : Set (Site d)) (P : Finset (Site d))
    (z : Site d) : Set (WeakExitWgt R D) :=
  {ω | z ∈ A ∧ ∃ n, priorSites ω o n = P ∧ entersAt ω o q A z n}

private theorem measurable_entranceRecord (o : D) (q : ℝ) (A : Set (Site d))
    (P : Finset (Site d)) (z : Site d) : MeasurableSet (entranceRecord (R := R) o q A P z) := by
  have hPrior (n : ℕ) : Measurable (fun ω : WeakExitWgt R D => priorSites ω o n) := by
    cases n with
    | zero => exact measurable_const
    | succ n => exact measurable_visited o n
  have hEnter (n : ℕ) : Measurable (fun ω : WeakExitWgt R D => entersAt ω o q A z n) := by
    cases n with
    | zero => exact measurable_const
    | succ n =>
      exact .exists fun u => ((measurable_winner o n).eq_const (some (u, z))).and
        (measurable_const.or (measurable_const.lt (measurable_weakWeight u z)))
  exact (measurable_const.and (.exists fun n => ((hPrior n).eq_const P).and (hEnter n))).setOf

private theorem entranceRecord_stable {ω η : WeakExitWgt R D} {o : D} {q : ℝ} {A : Set (Site d)}
    {P : Finset (Site d)} {z : Site d} (hP : P ⊆ D)
    (hEq : EqOn ω η {e | e.val ∈ (cubeBonds R (A \ (P : Set (Site d))))ᶜ})
    (h : ω ∈ entranceRecord o q A P z) : η ∈ entranceRecord o q A P z := by
  obtain ⟨hz, n, hn, he⟩ := h
  refine ⟨hz, n, ?_⟩
  cases n with
  | zero => exact ⟨hn, he⟩
  | succ n =>
    have hWeights u (hu : u ∈ weakPrimVisited ω o n) v (ha : spreadAdj R u v) :
        spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v := by
      have huP : u ∈ P := hn ▸ hu
      refine weakWeight_eq_of_eqOn hEq (hP huP) ha fun hIns => ?_
      exact (hIns u (Sym2.mem_mk_left u v)).2 huP
    obtain ⟨hSeen, hEdge⟩ := history_congr o n hWeights
    obtain ⟨u, hu, huA⟩ := he
    have hWin := (weakPrimEdge_minimizes hu).1
    refine ⟨hSeen.symm.trans hn, u, hEdge.symm.trans hu, huA.imp_right ?_⟩
    exact fun hHeavy => (hWeights u hWin.2.1 z hWin.2.2.2) ▸ hHeavy

/-- Sum over the visited-set records for a fixed entrance. The context can
also fix the contact set, as in the cube estimate. -/
private theorem entrance_probability_le {ι : Type*} [Fintype ι] (o : D) (q : ℝ)
    (A : ι → Set (Site d)) (H : ι → Finset (Site d) → Set (WeakExitWgt R D))
    (hA : ∀ i, A i ⊆ (D : Set (Site d))) (hH : ∀ i P, MeasurableSet (H i P))
    (hDis : ∀ ⦃i j⦄, i ≠ j → ∀ P P', Disjoint (H i P) (H j P'))
    (hStable : ∀ i P ⦃ω η⦄, EqOn ω η {e | e.val ∈ (cubeBonds R (A i))ᶜ} → ω ∈ H i P → η ∈ H i P)
    (z y : Site d) (M : Set (WeakExitWgt R D)) {w : ℝ} (hw : 0 ≤ w)
    (hMass : ∀ (i : ι) (P : ↥D.powerset), H i P.val ∩ entranceRecord o q (A i) P.val z ⊆ M)
    (hBound : ∀ (i : ι) (P : ↥D.powerset), z ∈ A i \ (P.val : Set (Site d)) →
      y ∈ A i \ (P.val : Set (Site d)) → twoPointIn R (A i \ (P.val : Set (Site d))) q z y ≤ w) :
    (weakExitLaw R D).real (⋃ p : ι × ↥D.powerset,
      (H p.1 p.2.val ∩ entranceRecord o q (A p.1) p.2.val z) ∩
        connection (A p.1 \ (p.2.val : Set (Site d))) q z y) ≤ w * (weakExitLaw R D).real M := by
  let μ := weakExitLaw R D
  let E (p : ι × ↥D.powerset) := H p.1 p.2.val ∩ entranceRecord o q (A p.1) p.2.val z
  let B (p : ι × ↥D.powerset) := A p.1 \ (p.2.val : Set (Site d))
  let T (p : ι × ↥D.powerset) := connection (D := D) (R := R) (B p) q z y
  have hE p : MeasurableSet (E p) := (hH p.1 p.2.val).inter (measurable_entranceRecord ..)
  have hPairwise : Pairwise (fun p p' => Disjoint (E p) (E p')) := by
    intro p p' hp
    refine Set.disjoint_left.mpr fun ω h h' => hp ?_
    have hFirst : p.1 = p'.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hDis hne p.2.val p'.2.val) h.1 h'.1
    obtain ⟨_, n, hn, hz⟩ := h.2
    obtain ⟨_, n', hn', hz'⟩ := h'.2
    rw [← at_time_unique (entersAt_visit hz) (entersAt_visit hz')] at hn'
    exact Prod.ext hFirst (Subtype.ext (hn.symm.trans hn'))
  have hEach p : μ.real (E p ∩ T p) ≤ w * μ.real (E p) := by
    have hInt (u v : Site d) (hu : u ∈ B p) (hv : v ∈ B p) (ha : spreadAdj R u v) :
        (⟨s(u, v), ha⟩ : SpreadBond d R) ∈ cubeBonds R (B p) := by
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · exact hv
    rw [weakExit_real_inter (E := (cubeBonds R (B p))ᶜ) (F := cubeBonds R (B p))
      disjoint_compl_left (hE p) (measurable_connection ..)
      (fun _ _ he h => ⟨hStable p.1 p.2.val (fun _ h' => he (fun hB => h' (fun x hx => (hB x hx).1))) h.1,
        entranceRecord_stable (Finset.mem_powerset.mp p.2.property) he h.2⟩)
      (fun _ _ he h => connection_congr (fun u hu v hv ha =>
        weakWeight_eq_of_eqOn he (hA p.1 hu.1) ha (hInt u v hu hv ha)) h), mul_comm]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    by_cases hzy : z ∈ B p ∧ y ∈ B p
    · rw [connection_probability (fun _ hx => hA p.1 hx.1)]
      exact hBound p.1 p.2 hzy.1 hzy.2
    · have hEmpty : T p = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hzy ⟨h.1, h.2.1⟩
      change μ.real (T p) ≤ w
      simpa only [hEmpty, measureReal_empty] using hw
  calc
    μ.real (⋃ p, E p ∩ T p) ≤ ∑ p, μ.real (E p ∩ T p) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ p, w * μ.real (E p) := Finset.sum_le_sum fun p _ => hEach p
    _ = w * μ.real (⋃ p, E p) := by
      rw [measureReal_iUnion_fintype hPairwise hE (fun _ => measure_ne_top μ _), Finset.mul_sum]
    _ ≤ w * μ.real M := mul_le_mul_of_nonneg_left (measureReal_mono (iUnion_subset fun p =>
      hMass p.1 p.2) (measure_ne_top μ _)) hw

private def arrival (o : D) (b : ℝ) (z : Site d) : Set (WeakExitWgt R D) :=
  {ω | z ∈ D ∧ z ≠ o.val ∧ ∃ n u, u ∈ D ∧ weakPrimEdge ω o n = some (u, z) ∧
    (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u z}

private def seedOrArrival (o : D) (b : ℝ) (z : Site d) : Set (WeakExitWgt R D) :=
  {ω | z = o.val ∨ ω ∈ arrival o b z}

private theorem seedOrArrival_probability (o : D) (b : ℝ) (z : Site d) :
    (weakExitLaw R D).real (seedOrArrival o b z) = rootMass o.val z + a_b R o b z := by
  by_cases hz : z = o.val
  · have h : seedOrArrival (R := R) o b z = univ := eq_univ_of_forall fun _ => Or.inl hz
    rw [h]
    simp [rootMass, hz, a_b, Measure.real]
  · have h : seedOrArrival (R := R) o b z = arrival o b z := Set.ext fun _ => or_iff_right hz
    rw [h]
    simp [rootMass, hz, arrival, a_b]

private theorem heavy_mem_arrival {ω : WeakExitWgt R D} {o : D} {b : ℝ} {n : ℕ} {u z : Site d}
    (hz : z ∈ D) (he : weakPrimEdge ω o n = some (u, z))
    (hHeavy : (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u z) :
    ω ∈ arrival o b z := by
  have hMin := (weakPrimEdge_minimizes he).1
  have hRoot : o.val ∈ weakPrimVisited ω o n := visited_mono ω o (Nat.zero_le n) (by simp [weakPrimVisited])
  exact ⟨hz, fun h => hMin.2.2.1 (h ▸ hRoot), n, u, hMin.1 hMin.2.1, he, hHeavy⟩

private theorem root_add_arrival_off_domain (o : D) (b : ℝ) (z : Site d) (hz : z ∉ D) :
    (rootMass o.val + a_b R o b) z = 0 := by
  have hne : z ≠ o.val := fun h => hz (h.symm ▸ o.property)
  simp [rootMass, hne, arrival_off_domain o b hz]

private theorem critical_twoPoint_le (mf : MeanField d R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Set (Site d)) (z y : Site d),
      twoPointIn R A (spreadPc d R : ℝ) z y ≤ C * k 2 (y - z) := by
  obtain ⟨c, C, hc, hcC, hMF⟩ := mf.bounds
  refine ⟨C, hc.trans_le hcC, fun A z y => ?_⟩
  let E : Set (SpreadWgt d R) := {ω | y - z ∈ spreadCluster ω (spreadPc d R : ℝ) 0}
  have hE : MeasurableSet E := (measurable_reflTransGen (measurable_spreadOpened _) _ _).setOf
  have hMap : (spreadLaw d R).map (translateLabels z) = spreadLaw d R :=
    Measure.map_infinitePi_infinitePi_of_inj (translateBond_injective z)
  have hm : Measurable (translateLabels (R := R) z) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (translateBond z e)
  have hL : (spreadLaw d R).real ((translateLabels z) ⁻¹' E) = t_c R (y - z) := by
    rw [← map_measureReal_apply hm hE, hMap]
    rfl
  calc
    _ ≤ (spreadLaw d R).real ((translateLabels z) ⁻¹' E) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      change Relation.ReflTransGen (spreadOpened (translateLabels z ω) (spreadPc d R : ℝ)) 0 (y - z)
      have hPath := reachable_translate z (u := 0) (v := y - z)
        (r₁ := spreadOpened (translateLabels z ω) (spreadPc d R : ℝ))
        (r₂ := spreadOpened ω (spreadPc d R : ℝ))
        (fun u v => by simp only [spreadOpened, spreadWeight_translate, spreadAdj_translate])
      apply hPath.mpr
      rw [add_zero, show z + (y - z) = y by abel]
      exact Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hω.2.2
    _ = t_c R (y - z) := hL
    _ ≤ _ := (hMF _).2

/-- Interior visits, display `eq:g` (lines 1277–1296). -/
theorem exploration_visit_bound (mf : MeanField d R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset (Site d)) (o : D) (y : Site d),
      weakVisitProb R o y ≤ C * conv (k 2) (rootMass o.val + a_b R o 0) y := by
  obtain ⟨C, hC, hPoint⟩ := critical_twoPoint_le mf
  refine ⟨C, hC, fun D o y => ?_⟩
  let μ := weakExitLaw R D
  let q : ℝ := spreadPc d R
  let E (z : Site d) := ⋃ P : Unit × ↥D.powerset,
    ((univ : Set (WeakExitWgt R D)) ∩ entranceRecord o q (D : Set (Site d)) P.2.val z) ∩
      connection ((D : Set (Site d)) \ (P.2.val : Set (Site d))) q z y
  have hCover : {ω : WeakExitWgt R D | y ∈ D ∧ ∃ n, weakPrimAt ω o n = some y} ⊆ ⋃ z ∈ D, E z := by
    rintro ω ⟨hy, n, hn⟩
    obtain ⟨i, _, z, hi, hp⟩ := visit_has_entrance ω o q (D : Set (Site d)) n y hy hn
    let P : ↥D.powerset := ⟨priorSites ω o i, Finset.mem_powerset.mpr (entersAt_prior_subset hi)⟩
    exact mem_iUnion₂.mpr ⟨z, hp.1.1, mem_iUnion.mpr ⟨((), P), ⟨trivial, hp.1.1, i, rfl, hi⟩, hp⟩⟩
  have hE z : μ.real (E z) ≤ (C * k 2 (y - z)) * (rootMass o.val z + a_b R o 0 z) := by
    rw [← seedOrArrival_probability o 0 z]
    refine entrance_probability_le o q (fun _ : Unit => (D : Set (Site d))) (fun _ _ => univ)
      (fun _ => Subset.rfl) (fun _ _ => MeasurableSet.univ)
      (by intro a b h; exact (h (Subsingleton.elim a b)).elim)
      (fun _ _ _ _ _ _ => trivial) z y _ (mul_nonneg hC.le (kernel_two_pos _).le) ?_
      (fun _ _ _ _ => hPoint _ z y)
    rintro _ _ ω ⟨_, hz, n, _, he⟩
    cases n with
    | zero => exact Or.inl he
    | succ n =>
      obtain ⟨u, hu, hout | hHeavy⟩ := he
      · exact (hout ((weakPrimEdge_minimizes hu).1.1 (weakPrimEdge_minimizes hu).1.2.1)).elim
      · exact Or.inr (heavy_mem_arrival hz hu (by simpa only [add_zero] using hHeavy))
  rw [conv_eq_sum_at_source _ _ (root_add_arrival_off_domain o 0), Finset.mul_sum]
  calc
    weakVisitProb R o y ≤ μ.real (⋃ z ∈ D, E z) := measureReal_mono hCover (measure_ne_top μ _)
    _ ≤ ∑ z ∈ D, μ.real (E z) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun z _ => (hE z).trans_eq (by simp only [Pi.add_apply]; ring)

private theorem mem_prefix_iff {ω : WeakExitWgt R D} {o : D} {b : ℝ} {u : Site d} :
    u ∈ V_b ω o b ↔ ∃ n, weakPrimAt ω o n = some u ∧
      ∀ x ∈ weakPrimVisited ω o n, x ∉ S_b ω b := by
  refine exists_congr fun n => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h x hx
    obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o x n).mp hx
    exact h i hi x hAt
  · intro h i hi x hAt
    exact h x ((mem_weakPrimVisited_iff ω o x n).mpr ⟨i, hi, hAt⟩)

private theorem measurable_contact (b : ℝ) (x : Site d) :
    Measurable (fun ω : WeakExitWgt R D => x ∈ S_b ω b) :=
  measurable_const.or (measurable_const.and (.exists fun y => measurable_const.and
    (measurable_reflTransGen (fun u v => measurable_const.and (measurable_const.and
      ((measurable_weakWeight u v).le' measurable_const))) x y)))

private theorem measurable_arrival (o : D) (b : ℝ) (z : Site d) :
    MeasurableSet (arrival (R := R) o b z) :=
  (measurable_const.and (measurable_const.and (.exists fun n => .exists fun u =>
    measurable_const.and (((measurable_winner o n).eq_const (some (u, z))).and
      (measurable_const.lt (measurable_weakWeight u z)))))).setOf

/-- The event (A_e) of lines 1298–1305, with the first endpoint visited
strictly before contact. -/
private def parentFirst (o : D) (b : ℝ) (u z : Site d) : Set (WeakExitWgt R D) :=
  {ω | ∃ n, weakPrimAt ω o n = some u ∧ z ∉ weakPrimVisited ω o n ∧
    ∀ x ∈ weakPrimVisited ω o n, x ∉ S_b ω b}

private theorem measurable_parentFirst (o : D) (b : ℝ) (u z : Site d) :
    MeasurableSet (parentFirst (R := R) o b u z) :=
  (Measurable.exists fun n => ((measurable_weakPrimAt o n).eq_const (some u)).and
    (((measurable_finset_iff.mp (measurable_visited o n) z).not).and (.forall fun x =>
      (measurable_finset_iff.mp (measurable_visited o n) x).imp (measurable_contact b x).not))).setOf

private theorem parentFirst_of_heavy {ω : WeakExitWgt R D} {o : D} {b : ℝ} {n : ℕ} {u z : Site d}
    (he : weakPrimEdge ω o n = some (u, z))
    (hHeavy : (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u z) :
    ω ∈ parentFirst o b u z := by
  have hWin := (weakPrimEdge_minimizes he).1
  obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o u n).mp hWin.2.1
  obtain ⟨j, hAt', hBefore⟩ := mem_prefix_iff.mp (parent_mem_preContact he hHeavy)
  have hj := at_time_unique hAt' hAt
  exact ⟨i, hAt, fun hz => hWin.2.2.1 (visited_mono ω o hi hz), hj ▸ hBefore⟩

private theorem parentFirst_stable {ω η : WeakExitWgt R D} {o : D} {b : ℝ} {u z : Site d}
    (hWeights : ∀ x y, s(x, y) ≠ s(u, z) →
      spreadWeight (weakExitExtend ω) x y = spreadWeight (weakExitExtend η) x y)
    (hS : S_b ω b = S_b η b) (h : ω ∈ parentFirst o b u z) : η ∈ parentFirst o b u z := by
  obtain ⟨n, hn, hz, hBefore⟩ := h
  have hSame : weakPrimAt ω o n = weakPrimAt η o n ∧
      weakPrimVisited ω o n = weakPrimVisited η o n := by
    cases n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      have hu' : u ∉ weakPrimVisited ω o n := at_not_mem_priorSites hn
      have hz' : z ∉ weakPrimVisited ω o n := fun h => hz (visited_mono ω o (Nat.le_succ n) h)
      obtain ⟨hSeen, hEdge⟩ := history_congr o n fun x hx y _ => hWeights x y fun hxy => by
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu' hx
        · exact hz' hx
      refine ⟨by rw [weakPrimAt, weakPrimAt, hEdge], ?_⟩
      change (match weakPrimEdge ω o n with
        | some e => insert e.2 (weakPrimVisited ω o n) | none => weakPrimVisited ω o n) = _
      rw [hEdge, hSeen]
      rfl
  exact ⟨n, hSame.1 ▸ hn, hSame.2 ▸ hz, fun x hx => hS ▸ hBefore x (hSame.2.symm ▸ hx)⟩

private theorem parentFirst_reset {ω : WeakExitWgt R D} (o : D) {b : ℝ} {u z : Site d}
    (hu : u ∈ D) (ha : spreadAdj R u z) (hq : (spreadPc d R : ℝ) + b < 1)
    (he : (spreadPc d R : ℝ) + b < (ω (incidentEdge hu ha) : ℝ)) :
    Function.update ω (incidentEdge hu ha) 1 ∈ parentFirst o b u z ↔ ω ∈ parentFirst o b u z := by
  have hSet := contactSet_update ω (incidentEdge hu ha) 1 he hq
  have hWeight x y (h : s(x, y) ≠ s(u, z)) := weakWeight_update_of_ne ω (incidentEdge hu ha) 1 h
  exact ⟨parentFirst_stable hWeight hSet,
    parentFirst_stable (fun x y h => (hWeight x y h).symm) hSet.symm⟩

/-- The one-bond estimate of lines 1298–1314. -/
private theorem interior_bin_le (o : D) {u z : Site d} (hu : u ∈ D) (hz : z ∈ D)
    (ha : spreadAdj R u z) {b : ℝ} (hb : 0 < b) (hTop : (spreadPc d R : ℝ) + 2 * b < 1) :
    (weakExitLaw R D).real {ω | ∃ n, weakPrimEdge ω o n = some (u, z) ∧
      (spreadPc d R : ℝ) + b < spreadWeight (weakExitExtend ω) u z ∧
      spreadWeight (weakExitExtend ω) u z ≤ (spreadPc d R : ℝ) + 2 * b} ≤
      (2 / (1 - (spreadPc d R : ℝ))) * b * f_b R o b u := by
  let μ := weakExitLaw R D
  let e := incidentEdge hu ha
  let pc : ℝ := spreadPc d R
  have hpc : 0 ≤ pc := (spreadPc d R).property.1
  have hq : pc + b < 1 := by linarith only [hb, hTop]
  have hDen : 0 < 1 - pc := by linarith only [hb, hTop]
  let a : unitInterval := ⟨pc + b, by positivity, hq.le⟩
  let c : unitInterval := ⟨pc + 2 * b, by positivity, hTop.le⟩
  let H := (fun ω : WeakExitWgt R D => Function.update ω e 1) ⁻¹' parentFirst o b u z
  have hH : MeasurableSet H := (measurable_update_left.comp measurable_id) (measurable_parentFirst o b u z)
  have hMarg : weakMarginal e = volume := by
    unfold weakMarginal
    refine ite_eq_right (fun ⟨x, hx, hOut⟩ => hOut ?_)
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu
    · exact hz
  have hInter (U : Set unitInterval) (hU : MeasurableSet U) :
      μ.real (H ∩ (fun ω => ω e) ⁻¹' U) = μ.real H * (volume : Measure unitInterval).real U := by
    have hMass : μ.real ((fun ω => ω e) ⁻¹' U) = (volume : Measure unitInterval).real U := by
      rw [← map_measureReal_apply (measurable_pi_apply e) hU, weakExit_map_eval, hMarg]
    rw [← hMass]
    refine weakExit_real_inter (E := ({e.val} : Set (SpreadBond d R))ᶜ) (F := {e.val})
      disjoint_compl_left hH (measurable_pi_apply e hU) ?_ ?_
    · intro ω η hEq hω
      have hReset : Function.update ω e 1 = Function.update η e 1 := by
        funext f
        by_cases hf : f = e
        · subst f; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hf, Function.update_of_ne hf]
          exact hEq (fun h => hf (Subtype.ext (mem_singleton_iff.mp h)))
      change Function.update η e 1 ∈ parentFirst o b u z
      rw [← hReset]
      exact hω
    · intro ω η hEq hω
      change η e ∈ U
      rw [← hEq (mem_singleton e.val)]
      exact hω
  have hBand : (volume : Measure unitInterval).real (Ioc a c) = b := by
    rw [Measure.real, unitInterval.volume_Ioc]
    have hWidth : (c : ℝ) - (a : ℝ) = b := by change pc + 2 * b - (pc + b) = b; ring
    rw [hWidth, ENNReal.toReal_ofReal hb.le]
  have hTail : (volume : Measure unitInterval).real (Ioi a) = 1 - (pc + b) := by
    rw [Measure.real, unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr a.property.2)]
  have hTailSubset : H ∩ (fun ω => ω e) ⁻¹' Ioi a ⊆ {ω | u ∈ V_b ω o b} := by
    rintro ω ⟨h, he⟩
    obtain ⟨n, hn, _, hBefore⟩ := (parentFirst_reset o hu ha hq he).mp h
    exact mem_prefix_iff.mpr ⟨n, hn, hBefore⟩
  have hLower : ((1 - pc) / 2) * μ.real H ≤ f_b R o b u := by
    calc
      _ ≤ μ.real H * (1 - (pc + b)) := by
        rw [mul_comm ((1 - pc) / 2)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hTop]) measureReal_nonneg
      _ = μ.real (H ∩ (fun ω => ω e) ⁻¹' Ioi a) := by rw [hInter _ measurableSet_Ioi, hTail]
      _ ≤ _ := measureReal_mono hTailSubset (measure_ne_top μ _)
  have hBandSubset : {ω | ∃ n, weakPrimEdge ω o n = some (u, z) ∧
      pc + b < spreadWeight (weakExitExtend ω) u z ∧ spreadWeight (weakExitExtend ω) u z ≤ pc + 2 * b}
      ⊆ H ∩ (fun ω => ω e) ⁻¹' Ioc a c := by
    rintro ω ⟨n, he, hlo, hhi⟩
    have hFirst := parentFirst_of_heavy he hlo
    rw [weakWeight_incident ω hu ha] at hlo hhi
    exact ⟨(parentFirst_reset o hu ha hq hlo).mpr hFirst, hlo, hhi⟩
  calc
    _ ≤ μ.real (H ∩ (fun ω => ω e) ⁻¹' Ioc a c) := measureReal_mono hBandSubset (measure_ne_top μ _)
    _ = μ.real H * b := by rw [hInter _ measurableSet_Ioc, hBand]
    _ = (2 / (1 - pc)) * b * (((1 - pc) / 2) * μ.real H) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hLower (by positivity)

private theorem oneR_apply_sub (u z : Site d) :
    oneR R (z - u) = if spreadAdj R u z then 1 else 0 := by
  have ha := spreadAdj_translate (R := R) u 0 (z - u)
  rw [add_zero, show u + (z - u) = z by abel] at ha
  simp only [oneR, ha.symm]

/-- The arrival-bin inequality, display `eq:bins-final` (lines 1298–1316). -/
theorem exploration_bin_bound (mf : MeanField d R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset (Site d)) (o : D) (b : ℝ),
      0 < b → (spreadPc d R : ℝ) + 2 * b < 1 → ∀ z : Site d,
      a_b R o b z - a_b R o (2 * b) z ≤ C * b * conv (oneR R) (f_b R o b) z := by
  let pc : ℝ := spreadPc d R
  let C := 2 / (1 - pc)
  have hC : 0 < C := div_pos (by norm_num) (sub_pos.mpr (spreadPc_lt_one_of_meanField mf))
  refine ⟨C, hC, fun D o b hb hTop z => ?_⟩
  let μ := weakExitLaw R D
  let E (u : Site d) : Set (WeakExitWgt R D) := {ω | ∃ n, weakPrimEdge ω o n = some (u, z) ∧
    pc + b < spreadWeight (weakExitExtend ω) u z ∧ spreadWeight (weakExitExtend ω) u z ≤ pc + 2 * b}
  have hSupport u (hu : u ∉ D) : f_b R o b u = 0 := by
    have hEmpty : {ω : WeakExitWgt R D | u ∈ V_b ω o b} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω h => ?_
      obtain ⟨n, hn, hp⟩ := h
      exact hp n le_rfl u hn (Or.inl hu)
    simp [f_b, hEmpty]
  rw [conv_eq_sum_at_source _ _ hSupport, Finset.mul_sum]
  by_cases hz : z ∈ D
  · have hMono : arrival (R := R) o (2 * b) z ⊆ arrival o b z := by
      rintro ω ⟨hz', hne, n, u, hu, he, hHeavy⟩
      exact ⟨hz', hne, n, u, hu, he, (show pc + b ≤ pc + 2 * b by linarith only [hb]).trans_lt hHeavy⟩
    have hCover : arrival (R := R) o b z \ arrival o (2 * b) z ⊆ ⋃ u ∈ D.filter (spreadAdj R · z), E u := by
      rintro ω ⟨⟨hz', hne, n, u, hu, he, hHeavy⟩, hOut⟩
      refine mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, (weakPrimEdge_minimizes he).1.2.2.2⟩,
        n, he, hHeavy, le_of_not_gt fun hHi => hOut ⟨hz', hne, n, u, hu, he, hHi⟩⟩
    change μ.real (arrival o b z) - μ.real (arrival o (2 * b) z) ≤ _
    rw [← measureReal_sdiff hMono (measurable_arrival o (2 * b) z) (measure_ne_top μ _)]
    calc
      _ ≤ μ.real (⋃ u ∈ D.filter (spreadAdj R · z), E u) := measureReal_mono hCover (measure_ne_top μ _)
      _ ≤ ∑ u ∈ D.filter (spreadAdj R · z), μ.real (E u) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ u ∈ D.filter (spreadAdj R · z), C * b * f_b R o b u := Finset.sum_le_sum fun u h =>
        interior_bin_le o (Finset.mem_filter.mp h).1 hz (Finset.mem_filter.mp h).2 hb hTop
      _ = _ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : spreadAdj R u z <;> simp [oneR_apply_sub, h]
  · simp only [arrival_off_domain o b hz, arrival_off_domain o (2 * b) hz, sub_self]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (mul_nonneg hC.le hb.le)
      (mul_nonneg measureReal_nonneg (oneR_nonneg R (z - u)))

private theorem contact_of_open_step {ω : WeakExitWgt R D} {b : ℝ} {u v : Site d}
    (hu : u ∈ D) (he : spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + b) u v)
    (hv : v ∈ S_b ω b) : u ∈ S_b ω b := by
  rcases hv with hOut | ⟨_, y, hy, hp⟩
  · exact Or.inr ⟨hu, v, hOut, .single ⟨hu, he⟩⟩
  · exact Or.inr ⟨hu, y, hy, hp.head ⟨hu, he⟩⟩

/-- A fixed contact set is determined by labels on bonds with an endpoint
in that set (line 1320). -/
private theorem contact_congr {ω η : WeakExitWgt R D} (b : ℝ)
    (h : ∀ u ∈ D, ∀ v ∈ S_b ω b, spreadAdj R u v →
      spreadWeight (weakExitExtend ω) u v = spreadWeight (weakExitExtend η) u v) :
    S_b ω b = S_b η b := by
  apply le_antisymm
  · rintro x (hx | ⟨_, y, hy, hp⟩)
    · exact Or.inl hx
    have hBoth : x ∈ S_b ω b ∧ x ∈ S_b η b := by
      refine hp.head_induction_on ⟨Or.inl hy, Or.inl hy⟩ ?_
      intro u v he _ ih
      exact ⟨contact_of_open_step he.1 he.2 ih.1,
        contact_of_open_step he.1 ⟨he.2.1, (h u he.1 v ih.1 he.2.1) ▸ he.2.2⟩ ih.2⟩
    exact hBoth.2
  · rintro x (hx | ⟨_, y, hy, hp⟩)
    · exact Or.inl hx
    refine hp.head_induction_on (Or.inl hy) ?_
    intro u v he _ hv
    exact contact_of_open_step he.1 ⟨he.2.1, (h u he.1 v hv he.2.1).symm ▸ he.2.2⟩ hv

private theorem measurable_contact_eq (b : ℝ) (P : Finset (Site d)) :
    Measurable fun ω : WeakExitWgt R D => C_b ω b = (P : Set (Site d)) := by
  simp_rw [Set.ext_iff]
  exact .forall fun x => ((measurable_contact b x).and measurable_const).iff measurable_const

private theorem visited_eq_insert_prior {ω : WeakExitWgt R D} {o : D} {z : Site d} {n : ℕ}
    (hAt : weakPrimAt ω o n = some z) : weakPrimVisited ω o n = insert z (priorSites ω o n) := by
  cases n with
  | zero => rw [← Option.some.inj hAt]; rfl
  | succ n =>
    obtain ⟨u, hu⟩ := at_succ_iff.mp hAt
    change (match weakPrimEdge ω o n with
      | some e => insert e.2 (weakPrimVisited ω o n) | none => weakPrimVisited ω o n) = _
    rw [hu]
    rfl

private theorem prior_subset_visited (ω : WeakExitWgt R D) (o : D) {i n : ℕ} (h : i ≤ n) :
    priorSites ω o i ⊆ weakPrimVisited ω o n := by
  cases i with
  | zero => exact Finset.empty_subset _
  | succ i => exact visited_mono ω o (by omega : i ≤ n)

private def inInnerLayers (R r : ℕ) (y z : Site d) : Prop :=
  z ∈ box y r ∧ r < rad (z - y) + R

private theorem rad_sub_rev (y z : Site d) : rad (y - z) = rad (z - y) := by
  exact_mod_cast (show (rad (y - z) : ℝ) = (rad (z - y) : ℝ) by
    rw [WP2.ModelChecks.rad_eq_norm, norm_sub_rev, ← WP2.ModelChecks.rad_eq_norm])

private theorem in_centered_box {y z : Site d} {r s : ℕ} (h : z ∈ box y r) (hrs : r ≤ s) :
    y - z ∈ box 0 s := by
  change rad (y - z - 0) ≤ s
  rw [sub_zero, rad_sub_rev]
  exact (show rad (z - y) ≤ r from h).trans hrs

private theorem face_kernel_le (hd : 1 ≤ d) {ℓ r : ℕ} (hℓ : 2 * R + 2 ≤ ℓ) (hr : ℓ ≤ r)
    {y z : Site d} (hz : inInnerLayers R r y z) :
    k 1 (y - z) ≤ (2 : ℝ) ^ ((d : ℝ) - 1) * (ℓ : ℝ) ^ (1 - (d : ℝ)) := by
  have hDist : ℓ ≤ 2 * (1 + rad (y - z)) := by
    rw [rad_sub_rev]
    have := hz.2
    omega
  have hDist' : (ℓ : ℝ) ≤ 2 * (1 + (rad (y - z) : ℝ)) := by exact_mod_cast hDist
  have hPos : 0 < (ℓ : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  calc
    _ ≤ ((ℓ : ℝ) / 2) ^ (1 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hPos (by linarith only [hDist']) (sub_nonpos.mpr hd')
    _ = _ := by
      rw [Real.div_rpow (Nat.cast_nonneg _) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub, mul_comm]

/-- The estimate at one radius before averaging, as displayed in lines 1330–1333. -/
private theorem face_at_radius (hd : 1 ≤ d) (o : D) (b : ℝ) (y : Site d) {ℓ r : ℕ}
    (hℓ : 2 * R + 2 ≤ ℓ) (hr : ℓ ≤ r) (hr' : r ≤ 2 * ℓ) {C : ℝ} (hC : 0 < C)
    (hLocal : ∀ A ⊆ box y r, ∀ z ∈ A, y ∈ A →
      twoPointIn R A ((spreadPc d R : ℝ) + b) z y ≤ C * k 2 (y - z) ∧
      (r < rad (z - y) + R → twoPointIn R A ((spreadPc d R : ℝ) + b) z y ≤ C * k 1 (y - z))) :
    f_b R o b y ≤ C * conv (K_ℓ ℓ) (rootMass o.val + a_b R o b) y +
      (C * (2 : ℝ) ^ ((d : ℝ) - 1) * (ℓ : ℝ) ^ (1 - (d : ℝ))) *
        ∑ z ∈ D, if inInnerLayers R r y z then f_b R o b z else 0 := by
  let μ := weakExitLaw R D
  let q := (spreadPc d R : ℝ) + b
  let W := C * (2 : ℝ) ^ ((d : ℝ) - 1) * (ℓ : ℝ) ^ (1 - (d : ℝ))
  have hW : 0 ≤ W := by positivity
  let A (c : ↥D.powerset) := box y r ∩ ((D : Set (Site d)) \ (c.val : Set (Site d)))
  let H (c : ↥D.powerset) (P : Finset (Site d)) : Set (WeakExitWgt R D) :=
    {ω | C_b ω b = (c.val : Set (Site d)) ∧ ∀ x ∈ P, x ∉ c.val}
  let E (z : Site d) := ⋃ p : ↥D.powerset × ↥D.powerset,
    (H p.1 p.2.val ∩ entranceRecord o q (A p.1) p.2.val z) ∩
      connection (A p.1 \ (p.2.val : Set (Site d))) q z y
  let M (z : Site d) := if inInnerLayers R r y z then {ω : WeakExitWgt R D | z ∈ V_b ω o b}
    else seedOrArrival o b z
  let w (z : Site d) := if z ∈ box y r then if inInnerLayers R r y z then W else C * k 2 (y - z) else 0
  have hH c P : MeasurableSet (H c P) := ((measurable_contact_eq b c.val).and measurable_const).setOf
  have hDis {c c' : ↥D.powerset} (hne : c ≠ c') P P' : Disjoint (H c P) (H c' P') := by
    refine Set.disjoint_left.mpr fun ω h h' => hne ?_
    exact Subtype.ext (Finset.coe_injective (h.1.symm.trans h'.1))
  have hStable c P ⦃ω η⦄ (he : EqOn ω η {e : IncidentBond R D | e.val ∈ (cubeBonds R (A c))ᶜ})
      (h : ω ∈ H c P) : η ∈ H c P := by
    have hContact : S_b ω b = S_b η b := contact_congr b fun u hu v hv ha =>
      weakWeight_eq_of_eqOn he hu ha fun hIn => by
        have hvA := hIn v (Sym2.mem_mk_right u v)
        have hvC : v ∈ C_b ω b := ⟨hv, hvA.2.1⟩
        exact hvA.2.2 (h.1 ▸ hvC)
    have hc : C_b η b = (c.val : Set (Site d)) := by
      rw [C_b, ← hContact]
      exact h.1
    exact ⟨hc, h.2⟩
  have hCover : {ω : WeakExitWgt R D | y ∈ V_b ω o b} ⊆ ⋃ z ∈ D, E z := by
    intro ω hω
    obtain ⟨n, hn, hBefore⟩ := mem_prefix_iff.mp hω
    let F := D.filter fun x => x ∈ S_b ω b
    let c : ↥D.powerset := ⟨F, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    have hEq : C_b ω b = (c.val : Set (Site d)) := by ext x; simp [C_b, c, F, and_comm]
    have hAvoid x (hx : x ∈ weakPrimVisited ω o n) : x ∉ c.val := by
      intro h
      have hxC : x ∈ C_b ω b := hEq.symm ▸ h
      exact hBefore x hx hxC.1
    have hySeen := (mem_weakPrimVisited_iff ω o y n).mpr ⟨n, le_rfl, hn⟩
    have hyD : y ∈ D := by by_contra h; exact hBefore y hySeen (Or.inl h)
    have hyBox : y ∈ box y r := by change rad (y - y) ≤ r; simp [WP2.rad]
    obtain ⟨i, hi, z, hEn, hp⟩ := visit_has_entrance ω o q (A c) n y ⟨hyBox, hyD, hAvoid y hySeen⟩ hn
    let P : ↥D.powerset := ⟨priorSites ω o i, Finset.mem_powerset.mpr (entersAt_prior_subset hEn)⟩
    have hc : ω ∈ H c P.val := ⟨hEq, fun x hx => hAvoid x (prior_subset_visited ω o hi hx)⟩
    exact mem_iUnion₂.mpr ⟨z, hp.1.1.2.1, mem_iUnion.mpr ⟨(c, P), ⟨hc, hp.1.1, i, rfl, hEn⟩, hp⟩⟩
  have hMass (z : Site d) (c : ↥D.powerset) (P : ↥D.powerset) :
      H c P.val ∩ entranceRecord o q (A c) P.val z ⊆ M z := by
    rintro ω ⟨⟨hEq, hAvoid⟩, hz, n, hn, hEn⟩
    by_cases hRim : inInnerLayers R r y z
    · simp only [M, ite_eq_left hRim]
      have hAt := entersAt_visit hEn
      refine mem_prefix_iff.mpr ⟨n, hAt, fun x hx hS => ?_⟩
      rw [visited_eq_insert_prior hAt, hn, Finset.mem_insert] at hx
      have hxD : x ∈ D := hx.elim (fun h => h.symm ▸ hz.2.1) (fun h => Finset.mem_powerset.mp P.property h)
      have hxC : x ∈ C_b ω b := ⟨hS, hxD⟩
      have hx' : x ∈ (c.val : Set (Site d)) := hEq ▸ hxC
      exact hx.elim (fun h => h.symm ▸ hz.2.2) (hAvoid x) hx'
    · simp only [M, ite_eq_right hRim]
      cases n with
      | zero => exact Or.inl hEn
      | succ n =>
        obtain ⟨u, he, hWhy⟩ := hEn
        have hWin := (weakPrimEdge_minimizes he).1
        have huA : u ∈ A c := by
          refine ⟨?_, hWin.1 hWin.2.1, hAvoid u (hn ▸ hWin.2.1)⟩
          have hDeep : rad (z - y) + R ≤ r := le_of_not_gt fun h => hRim ⟨hz.1, h⟩
          have hDist : rad (u - y) ≤ rad (u - z) + rad (z - y) := by exact_mod_cast rad_triangle u z y
          have hStep : rad (u - z) ≤ R := rad_le_of_spreadAdj hWin.2.2.2
          change rad (u - y) ≤ r
          omega
        exact Or.inr (heavy_mem_arrival hz.2.1 he (hWhy.resolve_left fun h => h huA))
  have hE z : μ.real (E z) ≤ w z * μ.real (M z) := by
    have hw : 0 ≤ w z := by
      dsimp only [w]
      split
      · split
        · exact hW
        · exact mul_nonneg hC.le (kernel_two_pos _).le
      · exact le_rfl
    refine entrance_probability_le o q A H (fun _ _ hz => hz.2.1) hH
      (fun _ _ h => hDis h) hStable z y _ hw (hMass z) ?_
    intro c P hz hy
    have h := hLocal _ (fun _ hx => hx.1.1) z hz hy
    dsimp only [w]
    rw [ite_eq_left hz.1.1]
    by_cases hRim : inInnerLayers R r y z
    · rw [ite_eq_left hRim]
      exact (h.2 hRim.2).trans ((mul_le_mul_of_nonneg_left (face_kernel_le hd hℓ hr hRim) hC.le).trans_eq
        (by dsimp only [W]; ring))
    · rw [ite_eq_right hRim]
      exact h.1
  change μ.real {ω | y ∈ V_b ω o b} ≤ C * conv (K_ℓ ℓ) (rootMass o.val + a_b R o b) y + W * _
  rw [conv_eq_sum_at_source _ _ (root_add_arrival_off_domain o b), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  calc
    _ ≤ μ.real (⋃ z ∈ D, E z) := measureReal_mono hCover (measure_ne_top μ _)
    _ ≤ ∑ z ∈ D, μ.real (E z) := measureReal_biUnion_finset_le _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z _ => (hE z).trans ?_
      have hK : 0 ≤ C * ((rootMass o.val + a_b R o b) z * K_ℓ ℓ (y - z)) := by
        rw [Pi.add_apply, ← seedOrArrival_probability o b z]
        exact mul_nonneg hC.le (mul_nonneg measureReal_nonneg (K_nonneg ℓ _))
      by_cases hz : z ∈ box y r
      · dsimp only [w]
        rw [ite_eq_left hz]
        by_cases hRim : inInnerLayers R r y z
        · simpa only [M, ite_eq_left hRim, f_b] using le_add_of_nonneg_left hK
        · have hz' := in_centered_box hz (show r ≤ 3 * ℓ by omega)
          simp only [M, ite_eq_right hRim, mul_zero, add_zero,
            K_ℓ, Set.indicator_of_mem hz', Pi.add_apply]
          change C * k 2 (y - z) * (weakExitLaw R D).real (seedOrArrival o b z) ≤ C * (_ * k 2 (y - z))
          rw [seedOrArrival_probability]
          exact le_of_eq (by ring)
      · have hRim : ¬ inInnerLayers R r y z := fun h => hz h.1
        simp only [w, ite_eq_right hz, zero_mul, ite_eq_right hRim, mul_zero, add_zero]
        exact hK

private theorem inner_layers_sum (o : D) (b : ℝ) (y : Site d) (ℓ : ℕ) :
    (∑ r ∈ Finset.Ico ℓ (2 * ℓ), ∑ z ∈ D, if inInnerLayers R r y z then f_b R o b z else 0) ≤
      (R : ℝ) * ∑ z ∈ D, if y - z ∈ box 0 (3 * ℓ) then f_b R o b z else 0 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter]
  by_cases hz : y - z ∈ box 0 (3 * ℓ)
  · have hSub : (Finset.Ico ℓ (2 * ℓ)).filter (fun r => inInnerLayers R r y z) ⊆
        Finset.Ico (rad (z - y)) (rad (z - y) + R) := by
      intro r hr
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hr).2
    have hCard := Finset.card_le_card hSub
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hCard
    rw [Finset.sum_const, nsmul_eq_mul, ite_eq_left hz]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) measureReal_nonneg
  · have hEmpty : (Finset.Ico ℓ (2 * ℓ)).filter (fun r => inInnerLayers R r y z) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => hz ?_
      have h := Finset.mem_filter.mp hr
      have hr' := (Finset.mem_Ico.mp h.1).2
      exact in_centered_box h.2.1 (by omega)
    simp [hz, hEmpty]

/-- The face inequality, display `eq:face` (lines 1318–1336). -/
theorem exploration_face_bound (hd : 1 ≤ d) {c_cube : ℝ} (hc : 0 < c_cube)
    (cube : cubeTwoPointBounds d R c_cube) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset (Site d)) (o : D) (b : ℝ), 0 < b →
      ∀ ℓ : ℕ, 2 * R + 2 ≤ ℓ → (ℓ : ℝ) ≤ Real.sqrt (c_cube / b) / 2 →
      ∀ y : Site d, f_b R o b y ≤ C * conv (K_ℓ ℓ) (rootMass o.val + a_b R o b) y +
        C * conv (φ_ℓ ℓ) (f_b R o b) y := by
  obtain ⟨C, hC, hLocal⟩ := cube
  let J := C * (2 : ℝ) ^ ((d : ℝ) - 1)
  have hJ : 0 ≤ J := by positivity
  refine ⟨C + J * R, by positivity, fun D o b hb ℓ hℓ hMax y => ?_⟩
  let I := Finset.Ico ℓ (2 * ℓ)
  let K := conv (K_ℓ ℓ) (rootMass o.val + a_b R o b) y
  let Φ := conv (φ_ℓ ℓ) (f_b R o b) y
  let S (r : ℕ) := ∑ z ∈ D, if inInnerLayers R r y z then f_b R o b z else 0
  let F := ∑ z ∈ D, if y - z ∈ box 0 (3 * ℓ) then f_b R o b z else 0
  have hℓPos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEach (r : ℕ) (hr : r ∈ I) : f_b R o b y ≤ C * K +
      J * (ℓ : ℝ) ^ (1 - (d : ℝ)) * S r := by
    obtain ⟨hrLo, hrHi⟩ := Finset.mem_Ico.mp hr
    have hRad : (r : ℝ) ≤ Real.sqrt (c_cube / b) := by
      have hr' : (r : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast hrHi.le
      linarith only [hr', hMax]
    have hSquare : (r : ℝ) ^ 2 ≤ c_cube / b := by
      rw [← Real.sq_sqrt (div_nonneg hc.le hb.le)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hRad 2
    have hSmall : b * (r : ℝ) ^ 2 ≤ c_cube := by
      rw [mul_comm]
      exact (le_div_iff₀ hb).mp hSquare
    refine face_at_radius hd o b y hℓ hrLo hrHi.le hC fun A hA z hz hy => ?_
    have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    simpa only [Nat.floor_natCast] using hLocal y (r : ℝ) b hrOne (by positivity) hSmall A
      (by simpa only [Nat.floor_natCast] using hA) z hz y hy
  have hI : I.card = ℓ := by dsimp only [I]; rw [Nat.card_Ico]; omega
  have hTotal : (ℓ : ℝ) * f_b R o b y ≤ (ℓ : ℝ) * (C * K) +
      J * (ℓ : ℝ) ^ (1 - (d : ℝ)) * ∑ r ∈ I, S r := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hI, Finset.mul_sum]
      using (Finset.sum_le_sum (s := I) hEach)
  have hΦ : Φ = (ℓ : ℝ) ^ (-(d : ℝ)) * F := by
    dsimp only [Φ, F]
    rw [conv_eq_sum_at_source _ _ (fun _ h => prefix_off_domain o b h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : y - z ∈ box 0 (3 * ℓ)
    · rw [φ_ℓ, Set.indicator_of_mem hz, ite_eq_left hz, mul_comm]
    · simp only [φ_ℓ, Set.indicator_of_notMem hz, ite_eq_right hz, mul_zero]
  have hPow : (ℓ : ℝ) ^ (1 - (d : ℝ)) = (ℓ : ℝ) * (ℓ : ℝ) ^ (-(d : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hℓPos, Real.rpow_one]
  have hAvg : f_b R o b y ≤ C * K + (J * R) * Φ := by
    apply (mul_le_mul_iff_right₀ hℓPos).mp
    calc
      _ ≤ (ℓ : ℝ) * (C * K) + J * (ℓ : ℝ) ^ (1 - (d : ℝ)) * ∑ r ∈ I, S r := hTotal
      _ ≤ (ℓ : ℝ) * (C * K) + J * (ℓ : ℝ) ^ (1 - (d : ℝ)) * ((R : ℝ) * F) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (inner_layers_sum o b y ℓ) (by positivity))
      _ = (ℓ : ℝ) * (C * K + (J * R) * Φ) := by rw [hΦ, hPow]; ring
  have hK : 0 ≤ K := by
    change 0 ≤ conv (K_ℓ ℓ) (rootMass o.val + a_b R o b) y
    rw [conv_tsum_at_source]
    refine tsum_nonneg fun z => mul_nonneg ?_ (K_nonneg ℓ _)
    rw [Pi.add_apply, ← seedOrArrival_probability o b z]
    exact measureReal_nonneg
  have hΦ₀ : 0 ≤ Φ := by
    change 0 ≤ conv (φ_ℓ ℓ) (f_b R o b) y
    rw [conv_tsum_at_source]
    exact tsum_nonneg fun z => mul_nonneg measureReal_nonneg (phi_nonneg ℓ _)
  exact hAvg.trans (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hK)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hΦ₀))

/-- Result 9 needs no external input: its statement already quantifies over the cube
two-point bound of result 8, which is the only thing the proof uses. -/
theorem exploration_proved : paperLemExploration := by
  intro d R mf c_cube hc cube
  obtain ⟨G, hG, hVisit⟩ := exploration_visit_bound mf
  obtain ⟨B, hB, hBin⟩ := exploration_bin_bound mf
  obtain ⟨F, hF, hFace⟩ := exploration_face_bound (by have := mf.dim_gt_six; omega) hc cube
  let C := G + B + F
  refine ⟨C, by positivity, fun armMax absorbCoeff cut D o b hb hMax => ?_⟩
  have hTop : (spreadPc d R : ℝ) + 2 * b < 1 := by linarith only [hMax, cut.b_max_bounds.2.2]
  have hSource (b : ℝ) (z : Site d) : 0 ≤ (rootMass o.val + a_b R o b) z := by
    rw [Pi.add_apply, ← seedOrArrival_probability o b z]
    exact measureReal_nonneg
  refine ⟨fun y => (hVisit D o y).trans ?_, fun y => (hBin D o b hb hTop y).trans ?_,
    fun ℓ hℓ hℓ' y => (hFace D o b hb ℓ hℓ hℓ' y).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hB, hF]) ?_
    rw [conv_tsum_at_source]
    exact tsum_nonneg fun z => mul_nonneg (hSource 0 z) (kernel_two_pos _).le
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp [C]; linarith only [hG, hF]) hb.le) ?_
    rw [conv_tsum_at_source]
    exact tsum_nonneg fun _ => mul_nonneg measureReal_nonneg (oneR_nonneg R _)
  · have hFC : F ≤ C := by dsimp [C]; linarith only [hG, hB]
    apply add_le_add (mul_le_mul_of_nonneg_right hFC _) (mul_le_mul_of_nonneg_right hFC _)
    · rw [conv_tsum_at_source]
      exact tsum_nonneg fun z => mul_nonneg (hSource b z) (K_nonneg ℓ _)
    · rw [conv_tsum_at_source]
      exact tsum_nonneg fun _ => mul_nonneg measureReal_nonneg (phi_nonneg ℓ _)

/-- Compatibility form: the two arguments are unused, kept so callers written against the
earlier signature still compile. -/
theorem exploration_of_inputs :
    paperLemPercolationInputs → paperLemLocal → paperLemExploration :=
  fun _ _ => exploration_proved

end MSF.Highdim

end
