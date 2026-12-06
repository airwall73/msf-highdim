import MSF.Highdim.Skeleton
import MSF.Highdim.ProofForestLower
import MSF.Highdim.ProofDyadicDensity
import MSF.Highdim.Vocabulary
/-! The upper bounds and infinitely many trees, Proposition 6 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory ProbabilityTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox)
open scoped BigOperators Classical ENNReal Topology

open private bondBetween forestAdj forestProb fullPrimNext fullPrimVisited infinitelyManyTrees
  invasionProb invasionSites unusedThreshold weakVisitProb winningHistory winningHistoryInfo
  from MSF.Highdim.StatementsA
open private ordinaryPrimNext ordinaryPrimSites measurable_weakPrimAt
  weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private fullPrimVisited_eq_ordinaryPrimSites from MSF.Highdim.Skeleton
open private eq_measure_on_labels labelInfo labelInfo_le measurable_affine_label
  measurable_countable_branch measurable_ordinaryPrimNext measurable_ordinaryPrimSites measurable_reachable
  measurableSet_labelInfo measurable_spreadWeight ordinaryEligible ordinaryPrimNext_congr
  ordinaryPrimNext_exists ordinaryPrimNext_minimizes ordinaryPrimSites_mono rad_le_of_adj
  rectangle_real spreadLaw_probability spreadPc_lt_one spreadWeight_eq_label
  from MSF.Highdim.ProofForestLower
open private conv_tsum_at_source mem_weakPrimVisited_iff from MSF.Highdim.ProofDyadicDensity
open private count_layer shellCount shellRadius shellRadius_pos from MSF.Highdim.Vocabulary

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure

local instance propUpperOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

variable {d R : ℕ}

/-- The forest meeting criterion on the lattices in lines 513–523.
Alexander, *Percolation and minimal spanning forests in infinite graphs* (1995),
Proposition 2.1 and Theorem 4.2(i),(iii). Lyons, Peres and Schramm,
*Minimal spanning forests* (2006), Propositions 3.3, 3.4 and 3.5(c). -/
structure ForestMeetingInput : Prop where
  connected_iff_meeting : ∀ d R : ℕ, 1 ≤ d → 1 ≤ R →
    ∀ᵐ ω ∂spreadLaw d R, ∀ o x : Site d,
      Relation.ReflTransGen (forestAdj ω) o x ↔
        (invasionSites ω o ∩ invasionSites ω x).Nonempty

private theorem kernel_nonneg (j : ℝ) (x : Site d) : 0 ≤ k j x :=
  Real.rpow_nonneg (by positivity) _

private theorem kernel_sub_comm (j : ℝ) (x y : Site d) : k j (x - y) = k j (y - x) := by
  simp only [k, WP2.ModelChecks.rad_eq_norm, norm_sub_rev x y]

private theorem mem_invasionSites_iff (ω : SpreadWgt d R) (o z : Site d) :
    z ∈ invasionSites ω o ↔ ∃ n, z ∈ ordinaryPrimSites ω {o} n := by
  simp only [invasionSites, Set.mem_ofPred_eq, fullPrimVisited_eq_ordinaryPrimSites]

/-! ### Step A, finite domains and the full lattice (lines 474–489) -/

private theorem ordinaryPrimSites_subset_box (ω : SpreadWgt d R) (o : Site d) (n : ℕ) :
    ordinaryPrimSites ω {o} n ⊆ finiteBox o (n * R) := by
  induction n with
  | zero => simp [ordinaryPrimSites, box, rad]
  | succ n ih =>
    have hold : ordinaryPrimSites ω {o} n ⊆ finiteBox o ((n + 1) * R) := by
      intro z hz
      exact (mem_finiteBox ..).mpr ((mem_finiteBox ..).mp (ih hz) |>.trans
        (Nat.mul_le_mul_right R (Nat.le_succ n)))
    rw [ordinaryPrimSites]
    cases he : ordinaryPrimNext ω (ordinaryPrimSites ω {o} n) with
    | none => exact hold
    | some e =>
      have hm := (ordinaryPrimNext_minimizes he).1
      refine Finset.insert_subset_iff.mpr ⟨?_, hold⟩
      rw [mem_finiteBox, WP2.ModelChecks.mem_box_iff, Nat.succ_mul, Nat.cast_add]
      have hn := (WP2.ModelChecks.mem_box_iff ..).mp ((mem_finiteBox ..).mp (ih hm.1))
      have hR : ‖e.2 - e.1‖ ≤ (R : ℝ) := by
        rw [norm_sub_rev, ← WP2.ModelChecks.rad_eq_norm]
        exact Nat.cast_le.mpr (rad_le_of_adj hm.2.2)
      rw [← sub_add_sub_cancel e.2 e.1 o]
      exact (norm_add_le _ _).trans (by linarith)

private theorem eligible_endpoints_in_box {ω : SpreadWgt d R} {o : Site d} {j n : ℕ}
    {e : Site d × Site d} (hj : j < n) (he : ordinaryEligible R (ordinaryPrimSites ω {o} j) e) :
    e.1 ∈ finiteBox o (n * R) ∧ e.2 ∈ finiteBox o (n * R) := by
  have hu : ‖e.1 - o‖ ≤ (j * R : ℕ) :=
    (WP2.ModelChecks.mem_box_iff ..).mp ((mem_finiteBox ..).mp (ordinaryPrimSites_subset_box ω o j he.1))
  have hv : ‖e.2 - e.1‖ ≤ (R : ℝ) := by
    rw [norm_sub_rev, ← WP2.ModelChecks.rad_eq_norm]
    exact Nat.cast_le.mpr (rad_le_of_adj he.2.2)
  have hn : (j * R : ℕ) + R ≤ n * R := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right R hj
  refine ⟨(mem_finiteBox ..).mpr ((WP2.ModelChecks.mem_box_iff ..).mpr
    (hu.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right R hj.le)))), ?_⟩
  rw [mem_finiteBox, WP2.ModelChecks.mem_box_iff, ← sub_add_sub_cancel e.2 e.1 o]
  exact (norm_add_le _ _).trans ((add_le_add hv hu).trans (by exact_mod_cast (add_comm R _ ▸ hn)))

private theorem ordinaryPrimSites_eq_weakPrimVisited {D : Finset (Site d)} {o : D}
    {ω : SpreadWgt d R} {labels : WeakExitWgt R D} {n : ℕ}
    (hInside : ∀ j < n, ordinaryPrimSites ω {o.val} j ⊆ D)
    (hLabels : ∀ j < n, ∀ e, ordinaryEligible R (ordinaryPrimSites ω {o.val} j) e →
      spreadWeight ω e.1 e.2 = spreadWeight (weakExitExtend labels) e.1 e.2) :
    ordinaryPrimSites ω {o.val} n = weakPrimVisited labels o n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hPrev := ih (fun j hj => hInside j (hj.trans (Nat.lt_succ_self n)))
      (fun j hj => hLabels j (hj.trans (Nat.lt_succ_self n)))
    have hNext : ordinaryPrimNext ω (ordinaryPrimSites ω {o.val} n) =
        weakPrimNext labels (ordinaryPrimSites ω {o.val} n) := by
      rw [ordinaryPrimNext_congr (hLabels n (Nat.lt_succ_self n))]
      simp only [ordinaryPrimNext, weakPrimNext, hInside n (Nat.lt_succ_self n), true_and]
    rw [ordinaryPrimSites, weakPrimVisited, ← hPrev, hNext]
    rfl

private def weakThreshold (D : Set (Site d)) (e : SpreadBond d R) : unitInterval :=
  if bondBetween e D Dᶜ then spreadPc d R else 0

private def resampleLabels (θ fresh : SpreadWgt d R) : SpreadWgt d R :=
  fun e => Icc.convexComb (θ e) 1 (fresh e)

private def weakLabels (D : Finset (Site d)) (fresh : SpreadWgt d R) : WeakExitWgt R D :=
  fun e => resampleLabels (weakThreshold (D : Set (Site d))) fresh e.val

private theorem measurable_weakLabels (D : Finset (Site d)) :
    Measurable (weakLabels (R := R) D) :=
  measurable_pi_iff.mpr fun e =>
    (Icc.continuous_convexComb _ _).measurable.comp (measurable_pi_apply e.val)

private theorem weakLabels_map (D : Finset (Site d)) :
    (spreadLaw d R).map (weakLabels (R := R) D) = weakExitLaw R D := by
  let μ : Measure unitInterval := volume
  let restrict (ω : SpreadWgt d R) (e : IncidentBond R D) := ω e.val
  let transform (e : IncidentBond R D) (u : unitInterval) :=
    Icc.convexComb (weakThreshold (D : Set (Site d)) e.val) 1 u
  have hRestrict : (spreadLaw d R).map restrict = Measure.infinitePi (fun _ => μ) :=
    Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
  have hTransform : Measurable (fun u : WeakExitWgt R D => fun e => transform e (u e)) :=
    measurable_pi_iff.mpr fun e =>
      (Icc.continuous_convexComb _ _).measurable.comp (measurable_pi_apply e)
  change (spreadLaw d R).map ((fun u e => transform e (u e)) ∘ restrict) = _
  rw [← Measure.map_map hTransform
      (measurable_pi_iff.mpr fun e => measurable_pi_apply e.val), hRestrict,
    Measure.infinitePi_map_pi _ (f := transform) (fun _ => (Icc.continuous_convexComb _ _).measurable)]
  unfold weakExitLaw
  congr 1
  funext e
  have hBoundary : bondBetween e.val (D : Set (Site d)) (D : Set (Site d))ᶜ ↔
      ∃ x ∈ e.val.val, x ∉ D := ⟨And.right, fun h => ⟨e.property, h⟩⟩
  by_cases h : ∃ x ∈ e.val.val, x ∉ D
  · simp [transform, weakThreshold, hBoundary, h, μ]
  · simp [transform, weakThreshold, hBoundary, h, Icc.convexComb_zero_one, μ, Measure.map_id']

private theorem weakLabels_weight {D : Finset (Site d)} (fresh : SpreadWgt d R)
    {u v : Site d} (hu : u ∈ D) (ha : spreadAdj R u v) :
    spreadWeight (weakExitExtend (weakLabels D fresh)) u v =
      spreadWeight (resampleLabels (weakThreshold (D : Set (Site d))) fresh) u v := by
  rw [spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
  unfold weakExitExtend
  rw [dite_eq_left ⟨u, Sym2.mem_mk_left _ _, hu⟩]
  rfl

private theorem weakThreshold_edge (D : Set (Site d)) {u v : Site d}
    (hu : u ∈ D) (ha : spreadAdj R u v) :
    weakThreshold D (⟨s(u, v), ha⟩ : SpreadBond d R) = if v ∈ D then 0 else spreadPc d R := by
  have hBoundary : bondBetween (⟨s(u, v), ha⟩ : SpreadBond d R) D Dᶜ ↔ v ∉ D := by
    constructor
    · rintro ⟨_, z, hz, hzd⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact (hzd hu).elim
      · exact hzd
    · intro hv
      exact ⟨⟨u, Sym2.mem_mk_left _ _, hu⟩, v, Sym2.mem_mk_right _ _, hv⟩
  by_cases hv : v ∈ D <;> simp [weakThreshold, hBoundary, hv]

private theorem measure_le_of_prefixes {A : ℕ → Set (SpreadWgt d R)}
    (hA : Monotone A) {c : ℝ} (h : ∀ n, (spreadLaw d R).real (A n) ≤ c) :
    (spreadLaw d R).real (⋃ n, A n) ≤ c := by
  have h0 := measureReal_nonneg.trans (h 0)
  rw [Measure.real, ← ENNReal.toReal_ofReal h0]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [hA.measure_iUnion]
  exact iSup_le fun n => by
    rw [← ofReal_measureReal (measure_ne_top (spreadLaw d R) (A n))]
    exact ENNReal.ofReal_le_ofReal (h n)

/-- The lattice occupation bound, by coupling each finite prefix to the invasion
stopped at the boundary of a large cube (lines 474–483). -/
theorem invasionUpper_of_point (point : paperPropPoint) (mf : MeanField d R) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Site d, invasionProb d R y ≤ C * k 4 y := by
  obtain ⟨C, hC, hPoint⟩ := point d R mf
  refine ⟨C, hC, fun y => ?_⟩
  have hEvent : {ω : SpreadWgt d R | y ∈ invasionSites ω 0} =
      ⋃ n, {ω | y ∈ ordinaryPrimSites ω {0} n} := by
    ext ω
    simp [mem_invasionSites_iff]
  rw [invasionProb, hEvent]
  refine measure_le_of_prefixes (A := fun n => {ω | y ∈ ordinaryPrimSites ω {0} n})
    (fun _ _ h ω hω => ordinaryPrimSites_mono ω {0} h hω) ?_
  intro n
  let D := finiteBox (0 : Site d) (n * R)
  let o : D := ⟨0, (mem_finiteBox ..).mpr (by simp [box, rad])⟩
  by_cases hy : y ∈ D
  · have hB : MeasurableSet {labels : WeakExitWgt R D | y ∈ D ∧ ∃ j, weakPrimAt labels o j = some y} := by
      exact (measurable_const.and (Measurable.exists fun j =>
        (measurable_weakPrimAt o j).eq_const (some y))).setOf
    have hSub : {ω | y ∈ ordinaryPrimSites ω {0} n} ⊆
        weakLabels (R := R) D ⁻¹' {labels | y ∈ D ∧ ∃ j, weakPrimAt labels o j = some y} := by
      intro ω hω
      have hAgree := ordinaryPrimSites_eq_weakPrimVisited (o := o) (ω := ω)
        (labels := weakLabels D ω) (n := n)
        (fun j hj z hz => (mem_finiteBox ..).mpr
          (((mem_finiteBox ..).mp (ordinaryPrimSites_subset_box ω 0 j hz)).trans
            (Nat.mul_le_mul_right R hj.le)))
        (fun j hj e he => by
          obtain ⟨hu, hv⟩ := eligible_endpoints_in_box hj he
          rw [weakLabels_weight ω hu he.2.2, spreadWeight_eq_label _ he.2.2,
            spreadWeight_eq_label _ he.2.2]
          have ht := weakThreshold_edge (D : Set (Site d)) (show e.1 ∈ (D : Set (Site d)) from hu) he.2.2
          rw [ite_eq_left (show e.2 ∈ (D : Set (Site d)) from hv)] at ht
          exact congrArg Subtype.val (show ω ⟨s(e.1, e.2), he.2.2⟩ =
            resampleLabels (weakThreshold (D : Set (Site d))) ω ⟨s(e.1, e.2), he.2.2⟩ by
              simp only [resampleLabels, ht, Icc.convexComb_zero_one]))
      have hMem : y ∈ weakPrimVisited (weakLabels D ω) o n := hAgree ▸ hω
      obtain ⟨j, _, hj⟩ := (mem_weakPrimVisited_iff ..).mp hMem
      exact ⟨hy, j, hj⟩
    refine (measureReal_mono hSub).trans ?_
    rw [← map_measureReal_apply (measurable_weakLabels D) hB, weakLabels_map]
    simpa only [weakVisitProb, o, sub_zero] using (hPoint D o).1 y hy
  · have hEmpty : {ω : SpreadWgt d R | y ∈ ordinaryPrimSites ω {0} n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun ω h => hy (ordinaryPrimSites_subset_box ω 0 n h)
    rw [hEmpty, measureReal_empty]
    exact mul_nonneg hC.le (kernel_nonneg _ _)

private def firstHitBy (ω : SpreadWgt d R) (o : Site d) (T : Set (Site d))
    (n : ℕ) (w : Site d) : Prop :=
  ∃ j ≤ n, w ∈ ordinaryPrimSites ω {o} j ∧
    ∀ i < j, ∀ z ∈ ordinaryPrimSites ω {o} i, z ∉ T

private def exteriorBox (R : ℕ) (o : Site d) (n : ℕ) (T : Set (Site d)) : Finset (Site d) :=
  (finiteBox o (n * R)).filter (fun y => y ∉ T)

private theorem mem_exteriorBox {o z : Site d} {T : Set (Site d)} {n : ℕ} :
    z ∈ exteriorBox R o n T ↔ z ∈ finiteBox o (n * R) ∧ z ∉ T := Finset.mem_filter

private theorem seed_mem_exteriorBox {o : Site d} {T : Set (Site d)} (ho : o ∉ T) (n : ℕ) :
    o ∈ exteriorBox R o n T :=
  Finset.mem_filter.mpr ⟨(mem_finiteBox ..).mpr (by simp [box, rad]), ho⟩

private theorem ordinaryPrimSites_subset_exteriorBox {ω : SpreadWgt d R} {o : Site d}
    {T : Set (Site d)} {i n : ℕ} (hin : i ≤ n)
    (hAvoid : ∀ z ∈ ordinaryPrimSites ω {o} i, z ∉ T) :
    ordinaryPrimSites ω {o} i ⊆ exteriorBox R o n T := by
  intro z hz
  exact Finset.mem_filter.mpr ⟨(mem_finiteBox ..).mpr
    (((mem_finiteBox ..).mp (ordinaryPrimSites_subset_box ω o i hz)).trans
      (Nat.mul_le_mul_right R hin)), hAvoid z hz⟩

private theorem firstHitBy_weak {ω : SpreadWgt d R} {o w : Site d} {T : Set (Site d)}
    {n : ℕ} (ho : o ∉ T) (labels : WeakExitWgt R (exteriorBox R o n T))
    (hLabels : ∀ u ∈ exteriorBox R o n T, ∀ v ∈ finiteBox o (n * R), spreadAdj R u v →
      spreadWeight ω u v = spreadWeight (weakExitExtend labels) u v)
    (hHit : firstHitBy ω o T n w) :
    ∃ j ≤ n, weakPrimAt labels ⟨o, seed_mem_exteriorBox ho n⟩ j = some w := by
  obtain ⟨j, hj, hw, hAvoid⟩ := hHit
  have hAgree := ordinaryPrimSites_eq_weakPrimVisited (n := j) (o := ⟨o, seed_mem_exteriorBox ho n⟩)
    (ω := ω) (labels := labels)
    (fun i hi => ordinaryPrimSites_subset_exteriorBox (hi.le.trans hj) (hAvoid i hi))
    (fun i hi e he => hLabels e.1
      (ordinaryPrimSites_subset_exteriorBox (hi.le.trans hj) (hAvoid i hi) he.1)
      e.2 (eligible_endpoints_in_box (hi.trans_le hj) he).2 he.2.2)
  obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ..).mp (hAgree ▸ hw)
  exact ⟨i, hi.trans hj, hAt⟩

private theorem measurableSet_weakVisit {D : Finset (Site d)} (o : D) (w : Site d) :
    MeasurableSet {labels : WeakExitWgt R D | ∃ j, weakPrimAt labels o j = some w} :=
  (Measurable.exists fun j => (measurable_weakPrimAt o j).eq_const (some w)).setOf

/-- The first-hit bound for a deterministic target, with boundary labels uniform
on (p_c, 1) (lines 483–489). The product is generated from fresh uniforms. -/
private theorem weakFirstHit_le {C : ℝ}
    (hExit : ∀ D : Finset (Site d), ∀ o : D, ∀ w ∉ D,
      (weakExitLaw R D).real {labels | ∃ j, weakPrimAt labels o j = some w} ≤ C * k 2 (w - o.val))
    {o w : Site d} {T : Set (Site d)} (ho : o ∉ T) (hw : w ∈ T) :
    (spreadLaw d R).real (⋃ n, {fresh |
      firstHitBy (resampleLabels (weakThreshold Tᶜ) fresh) o T n w}) ≤ C * k 2 (w - o) := by
  refine measure_le_of_prefixes (A := fun n => {fresh |
      firstHitBy (resampleLabels (weakThreshold Tᶜ) fresh) o T n w})
    (fun i j hij ω ⟨m, hm, h⟩ => ⟨m, hm.trans hij, h⟩) ?_
  intro n
  let D := exteriorBox R o n T
  let seed : D := ⟨o, seed_mem_exteriorBox ho n⟩
  have hwD : w ∉ D := fun h => (Finset.mem_filter.mp h).2 hw
  have hSub : {fresh : SpreadWgt d R |
      firstHitBy (resampleLabels (weakThreshold Tᶜ) fresh) o T n w} ⊆
        weakLabels (R := R) D ⁻¹' {labels | ∃ j, weakPrimAt labels seed j = some w} := by
    intro fresh hf
    have hLabels (u : Site d) (hu : u ∈ D) (v : Site d) (hv : v ∈ finiteBox o (n * R))
        (ha : spreadAdj R u v) :
        spreadWeight (resampleLabels (weakThreshold Tᶜ) fresh) u v =
          spreadWeight (weakExitExtend (weakLabels D fresh)) u v := by
      have huT : u ∈ Tᶜ := (Finset.mem_filter.mp hu).2
      have hvD : v ∈ (D : Set (Site d)) ↔ v ∈ Tᶜ :=
        ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hv, h⟩⟩
      rw [weakLabels_weight fresh hu ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
      exact congrArg Subtype.val (show resampleLabels (weakThreshold Tᶜ) fresh ⟨s(u, v), ha⟩ =
          resampleLabels (weakThreshold (D : Set (Site d))) fresh ⟨s(u, v), ha⟩ by
        rw [resampleLabels, resampleLabels, weakThreshold_edge _ huT ha,
          weakThreshold_edge _ (show u ∈ (D : Set (Site d)) from hu) ha]
        by_cases h : v ∈ Tᶜ
        · rw [ite_eq_left h, ite_eq_left (hvD.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun hv => h (hvD.mp hv))])
    obtain ⟨j, _, hj⟩ := firstHitBy_weak ho (weakLabels D fresh) hLabels hf
    exact ⟨j, hj⟩
  refine (measureReal_mono hSub).trans ?_
  rw [← map_measureReal_apply (measurable_weakLabels D) (measurableSet_weakVisit seed w), weakLabels_map]
  exact hExit D seed w hwD

private def hitsBy (o : Site d) (T : Set (Site d)) (n : ℕ) : Set (SpreadWgt d R) :=
  {ω | ∃ z ∈ ordinaryPrimSites ω {o} n, z ∈ T}

private theorem firstHitBy_exists {ω : SpreadWgt d R} {o : Site d} {T : Set (Site d)} {n : ℕ}
    (h : ω ∈ hitsBy o T n) : ∃ w ∈ T, firstHitBy ω o T n w := by
  have hExists : ∃ i, ω ∈ hitsBy o T i := ⟨n, h⟩
  obtain ⟨w, hw, hwT⟩ := Nat.find_spec hExists
  exact ⟨w, hwT, Nat.find hExists, Nat.find_min' hExists h, hw, fun i hi z hz hzT =>
    Nat.find_min hExists hi ⟨z, hz, hzT⟩⟩

private theorem measurableSet_invasionSites_mem (o w : Site d) :
    MeasurableSet {ω : SpreadWgt d R | w ∈ invasionSites ω o} := by
  simp only [mem_invasionSites_iff]
  exact (Measurable.exists fun n =>
    (measurable_of_countable (fun P : Finset (Site d) => w ∈ P)).comp
      (measurable_ordinaryPrimSites o n)).setOf

private theorem measurableSet_hitsBy (o : Site d) (T : Set (Site d)) (n : ℕ) :
    MeasurableSet (hitsBy (R := R) o T n) :=
  (measurable_of_countable (fun P : Finset (Site d) => ∃ z ∈ P, z ∈ T) |>.comp
    (measurable_ordinaryPrimSites o n)).setOf

/-! ### Step A, hitting the first invasion (lines 491–511) -/

private theorem invasionSites_mem_iff_history (ω : SpreadWgt d R) (w : Site d) :
    w ∈ invasionSites ω 0 ↔ w = 0 ∨ ∃ n, w = (winningHistory ω n).1.2 := by
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => exact Or.inl (Finset.mem_singleton.mp hn)
    | succ n ih =>
      rcases Finset.mem_insert.mp hn with h | h
      · exact Or.inr ⟨n, h⟩
      · exact ih h
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨0, Finset.mem_singleton_self _⟩
    · exact ⟨n + 1, Finset.mem_insert_self _ _⟩

private theorem measurableSet_history_mem (w : Site d) :
    MeasurableSet[winningHistoryInfo d R] {ω : SpreadWgt d R | w ∈ invasionSites ω 0} := by
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{r : ℕ → (Site d × Site d) × ℝ | w = 0 ∨ ∃ n, w = (r n).1.2}, ?_, ?_⟩
  · exact (measurable_const.or (Measurable.exists fun n =>
      ((measurable_pi_apply n).fst.snd).const_eq w)).setOf
  · exact Set.ext fun ω => (invasionSites_mem_iff_history ω w).symm

private theorem measurable_winningEdge (n : ℕ) :
    Measurable (fun ω : SpreadWgt d R => (winningHistory ω n).1) := by
  have hNext (ω : SpreadWgt d R) :
      fullPrimNext ω (fullPrimVisited ω 0 n) 0 =
        (ordinaryPrimNext ω (ordinaryPrimSites ω {0} n)).getD (0, 0) := by
    rw [fullPrimVisited_eq_ordinaryPrimSites]
    simp only [fullPrimNext, ordinaryPrimNext]
    split <;> rfl
  simp only [winningHistory, hNext]
  exact (measurable_of_countable (fun e : Option (Site d × Site d) => e.getD (0, 0))).comp
    (measurable_ordinaryPrimNext (measurable_ordinaryPrimSites 0 n))

private theorem measurable_winningValue (n : ℕ) :
    Measurable (fun ω : SpreadWgt d R => (winningHistory ω n).2) :=
  measurable_countable_branch (fun e => ((measurable_winningEdge n).eq_const e).setOf)
    (fun e => measurable_spreadWeight e.1 e.2)

private theorem winningHistoryInfo_le :
    winningHistoryInfo d R ≤ (inferInstance : MeasurableSpace (SpreadWgt d R)) :=
  (measurable_pi_iff.mpr (fun n =>
    (measurable_winningEdge n).prodMk (measurable_winningValue n))).comap_le

private theorem winningValue_mem (ω : SpreadWgt d R) (n : ℕ) :
    (winningHistory ω n).2 ∈ Icc (0 : ℝ) 1 := by
  dsimp [winningHistory, spreadWeight]
  split
  · exact Subtype.property (ω _)
  · simp

private theorem measurable_unusedThreshold (e : SpreadBond d R) :
    Measurable (fun ω => unusedThreshold ω e) := by
  let level (n : ℕ) (ω : SpreadWgt d R) : unitInterval :=
    let seen : Set (Site d) := ordinaryPrimSites ω {0} n
    if bondBetween e seen seenᶜ then ⟨(winningHistory ω n).2, winningValue_mem ω n⟩ else 0
  have hLevel (n : ℕ) : Measurable (level n) :=
    ((measurable_winningValue n).subtype_mk).ite
      (((measurable_of_countable (fun P : Finset (Site d) =>
        bondBetween e (P : Set (Site d)) (P : Set (Site d))ᶜ)).comp
            (measurable_ordinaryPrimSites 0 n)).setOf) measurable_const
  let values (i : Option ℕ) (ω : SpreadWgt d R) : unitInterval :=
    i.elim 0 (fun n => level n ω)
  have hValues (i : Option ℕ) : Measurable (values i) := by
    cases i with
    | none => exact measurable_const
    | some n => exact hLevel n
  have hEq (ω : SpreadWgt d R) : unusedThreshold ω e = ⨆ i, values i ω := by
    unfold unusedThreshold
    rw [iSup]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, fullPrimVisited_eq_ordinaryPrimSites, Set.mem_range]
    constructor
    · rintro (rfl | ⟨n, hn, ha⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some n, by simpa only [values, Option.elim, level, ite_eq_left hn] using
          (Subtype.ext ha).symm⟩
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact Or.inl rfl
      | some n =>
        dsimp only [values, Option.elim, level]
        split
        · exact Or.inr ⟨n, ‹_›, rfl⟩
        · exact Or.inl rfl
  simpa only [hEq] using Measurable.iSup hValues

private theorem unusedThreshold_eq_zero {ω : SpreadWgt d R} {e : SpreadBond d R}
    (he : ∀ v ∈ e.val, v ∉ invasionSites ω 0) : unusedThreshold ω e = 0 := by
  have h : {l : unitInterval | l = 0 ∨ ∃ n : ℕ,
      let seen : Set (Site d) := (fullPrimVisited ω 0 n : Set (Site d))
      bondBetween e seen seenᶜ ∧ (l : ℝ) = (winningHistory ω n).2} = {0} := by
    ext l
    refine ⟨?_, fun hl => Or.inl hl⟩
    rintro (rfl | ⟨n, ⟨⟨v, hv, hseen⟩, _⟩, _⟩)
    · exact Set.mem_singleton _
    · exact (he v hv ⟨n, hseen⟩).elim
  rw [unusedThreshold, h, sSup_singleton]

private theorem measurable_resampleLabels :
    Measurable (fun p : SpreadWgt d R × SpreadWgt d R =>
      resampleLabels (fun e => unusedThreshold p.1 e) p.2) :=
  measurable_pi_iff.mpr fun e => measurable_affine_label
    ((measurable_unusedThreshold e).comp measurable_fst)
    ((measurable_pi_apply e).comp measurable_snd)

private theorem unusedLabels_resample (unused : paperLemUnusedLabels)
    (hd : 1 ≤ d) (hR : 1 ≤ R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    {H A : Set (SpreadWgt d R)} (hH : MeasurableSet[winningHistoryInfo d R] H)
    {E : Set (SpreadBond d R)} (hA : MeasurableSet[labelInfo E] A)
    (hUnused : ∀ ω ∈ H, ∀ e ∈ E, ∃ z ∈ e.val, z ∉ invasionSites ω 0) :
    spreadLaw d R (H ∩ A) =
      ∫⁻ ω in H, spreadLaw d R ((resampleLabels (fun e => unusedThreshold ω e)) ⁻¹' A)
        ∂spreadLaw d R := by
  let μ := spreadLaw d R
  let f (p : SpreadWgt d R × SpreadWgt d R) :=
    resampleLabels (fun e => unusedThreshold p.1 e) p.2
  let ν := ((μ.restrict H).prod μ).map f
  have hf : Measurable f := measurable_resampleLabels
  have hApply {B : Set (SpreadWgt d R)} (hB : MeasurableSet B) :
      ν B = ∫⁻ ω in H, μ (Prod.mk ω ⁻¹' (f ⁻¹' B)) ∂μ := by
    rw [Measure.map_apply hf hB, Measure.prod_apply (hf hB)]
  have hRect (I : Finset (SpreadBond d R)) (hI : (I : Set (SpreadBond d R)) ⊆ E)
      (B : SpreadBond d R → Set unitInterval) (hB : ∀ e ∈ I, MeasurableSet (B e)) :
      (μ.restrict H) (Set.pi (↑I) B) = ν (Set.pi (↑I) B) := by
    have hPi : MeasurableSet (Set.pi (↑I) B) := .pi I.countable_toSet hB
    have hReal : (μ.restrict H).real (Set.pi (↑I) B) = ν.real (Set.pi (↑I) B) := by
      change ((μ.restrict H) (Set.pi (↑I) B)).toReal = (ν (Set.pi (↑I) B)).toReal
      rw [Measure.restrict_apply hPi, Set.inter_comm,
        hApply hPi, ← integral_toReal (measurable_measure_prodMk_left (ν := μ) (hf hPi)).aemeasurable
          (ae_of_all _ fun _ => measure_lt_top μ _)]
      have hReplay (ω : SpreadWgt d R) :
          (μ (Prod.mk ω ⁻¹' (f ⁻¹' Set.pi (↑I) B))).toReal =
          ∏ e ∈ I, ((volume : Measure unitInterval).map
              (Icc.convexComb (unusedThreshold ω e) 1)).real (B e) := by
        let B' (e : SpreadBond d R) := (Icc.convexComb (unusedThreshold ω e) 1) ⁻¹' B e
        have hPre : Prod.mk ω ⁻¹' (f ⁻¹' Set.pi (↑I) B) = Set.pi (↑I) B' := rfl
        change (spreadLaw d R (Prod.mk ω ⁻¹' (f ⁻¹' Set.pi (↑I) B))).toReal = _
        rw [hPre, ← Measure.real, spreadLaw, rectangle_real _ I B' (fun e he =>
          (Icc.continuous_convexComb _ _).measurable (hB e he))]
        exact Finset.prod_congr rfl fun e he =>
          (map_measureReal_apply (Icc.continuous_convexComb _ _).measurable (hB e he)).symm
      simp_rw [hReplay]
      exact (unused d R hd hR hFinite).2 I B hB H hH fun ω hω e he => hUnused ω hω e (hI he)
    rw [← ofReal_measureReal (measure_ne_top (μ.restrict H) _),
      ← ofReal_measureReal (measure_ne_top ν _), hReal]
  have hm := labelInfo_le E A hA
  rw [Set.inter_comm, ← Measure.restrict_apply hm, eq_measure_on_labels hRect hA, hApply hm]
  rfl

private theorem resampleLabels_ae_injective (θ : SpreadWgt d R)
    (hθ : ∀ e, (θ e : ℝ) < 1) :
    ∀ᵐ ω ∂spreadLaw d R, Function.Injective (resampleLabels θ ω) := by
  change ∀ᵐ ω ∂spreadLaw d R, ∀ ⦃e f : SpreadBond d R⦄,
    resampleLabels θ ω e = resampleLabels θ ω f → e = f
  refine ae_all_iff.mpr fun e => ae_all_iff.mpr fun f => ?_
  by_cases hef : e = f
  · exact ae_of_all _ fun _ _ => hef
  let B : Set (unitInterval × unitInterval) :=
    {p | Icc.convexComb (θ e) 1 p.1 = Icc.convexComb (θ f) 1 p.2}
  have hB : MeasurableSet B := measurableSet_eq_fun
    ((Icc.continuous_convexComb _ _).measurable.comp measurable_fst)
    ((Icc.continuous_convexComb _ _).measurable.comp measurable_snd)
  have hEval : Measurable (fun ω : SpreadWgt d R => (ω e, ω f)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hBad : {ω : SpreadWgt d R | ¬ (resampleLabels θ ω e = resampleLabels θ ω f → e = f)} =
      (fun ω => (ω e, ω f)) ⁻¹' B := by
    ext ω
    simp [hef, B, resampleLabels]
  have hSection (u : unitInterval) : (Prod.mk u ⁻¹' B).Subsingleton := by
    intro a ha b hb
    have hEq : Icc.convexComb (θ f) 1 a = Icc.convexComb (θ f) 1 b := ha.symm.trans hb
    have hr := congrArg (Subtype.val : unitInterval → ℝ) hEq
    rw [Icc.coe_convexComb, Icc.coe_convexComb, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      mul_one, mul_one] at hr
    apply Subtype.ext
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hθ f)))
    linear_combination hr
  rw [ae_iff, hBad, ← Measure.map_apply hEval hB, spreadLaw,
    Measure.infinitePi_map_eval_prod hef, Measure.prod_apply hB]
  simp only [(hSection _).measure_zero (volume : Measure unitInterval), lintegral_zero]

private theorem eligible_eq_of_weight_eq {ω : SpreadWgt d R} (hω : Function.Injective ω)
    {P : Finset (Site d)} {e f : Site d × Site d} (he : ordinaryEligible R P e)
    (hf : ordinaryEligible R P f) (h : spreadWeight ω e.1 e.2 = spreadWeight ω f.1 f.2) :
    e = f := by
  rw [spreadWeight_eq_label _ he.2.2, spreadWeight_eq_label _ hf.2.2] at h
  rcases Sym2.eq_iff.mp (congrArg Subtype.val (hω (Subtype.ext h))) with heq | hswap
  · exact Prod.ext heq.1 heq.2
  · exact (hf.2.1 (hswap.1 ▸ he.1)).elim

/-- If the lower-label process avoids the target, every winner up to the
specified time is an unchanged exterior edge and still wins at the higher labels. -/
private theorem hitsBy_mono_boundary {low high : SpreadWgt d R} {o : Site d}
    {T : Set (Site d)} {n : ℕ} (hInj : Function.Injective low)
    (hCompare : ∀ u ∈ finiteBox o (n * R), u ∉ T → ∀ v ∈ finiteBox o (n * R),
      spreadAdj R u v → spreadWeight low u v ≤ spreadWeight high u v ∧
        (v ∉ T → spreadWeight low u v = spreadWeight high u v)) :
    high ∈ hitsBy o T n → low ∈ hitsBy o T n := by
  contrapose!
  intro hAvoid
  have hOut (j : ℕ) (hj : j ≤ n) (z : Site d) (hz : z ∈ ordinaryPrimSites low {o} j) :
      z ∉ T := fun hzT => hAvoid ⟨z, ordinaryPrimSites_mono low {o} hj hz, hzT⟩
  have hSame (j : ℕ) (hj : j ≤ n) :
      ordinaryPrimSites low {o} j = ordinaryPrimSites high {o} j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hPrev := ih ((Nat.le_succ j).trans hj)
      rw [ordinaryPrimSites, ordinaryPrimSites, ← hPrev]
      let P := ordinaryPrimSites low {o} j
      change (match ordinaryPrimNext low P with | some e => insert e.2 P | none => P) =
        (match ordinaryPrimNext high P with | some e => insert e.2 P | none => P)
      have hCompare' (e : Site d × Site d) (he : ordinaryEligible R P e) :=
        let hBox := eligible_endpoints_in_box (Nat.lt_of_succ_le hj) he
        hCompare _ hBox.1 (hOut j ((Nat.le_succ j).trans hj) _ he.1) _ hBox.2 he.2.2
      cases he : ordinaryPrimNext low P with
      | none =>
        cases hf : ordinaryPrimNext high P with
        | none => rfl
        | some f =>
          obtain ⟨e, he'⟩ := ordinaryPrimNext_exists (ω := low)
            ⟨f, (ordinaryPrimNext_minimizes hf).1⟩
          simp [he] at he'
      | some e =>
        have hMin := ordinaryPrimNext_minimizes he
        obtain ⟨f, hf⟩ := ordinaryPrimNext_exists (ω := high) ⟨e, hMin.1⟩
        have hMin' := ordinaryPrimNext_minimizes hf
        have hv : e.2 ∈ ordinaryPrimSites low {o} (j + 1) := by
          rw [ordinaryPrimSites, show ordinaryPrimNext low (ordinaryPrimSites low {o} j) =
            some e from he]
          exact Finset.mem_insert_self _ _
        have heq : spreadWeight low e.1 e.2 = spreadWeight low f.1 f.2 := by
          refine le_antisymm (hMin.2 f hMin'.1) ?_
          calc
            _ ≤ spreadWeight high f.1 f.2 := (hCompare' f hMin'.1).1
            _ ≤ spreadWeight high e.1 e.2 := hMin'.2 e hMin.1
            _ = _ := ((hCompare' e hMin.1).2 (hOut _ hj _ hv)).symm
        rw [hf, eligible_eq_of_weight_eq hInj hMin.1 hMin'.1 heq]
  rintro ⟨z, hz, hzT⟩
  exact hAvoid ⟨z, hSame n le_rfl ▸ hz, hzT⟩

private theorem hitsBy_uses_exterior {o : Site d} {T : Set (Site d)} {n : ℕ} (ho : o ∉ T) :
    MeasurableSet[labelInfo {e : SpreadBond d R | ∃ u ∈ e.val, u ∈ exteriorBox R o n T}]
      (hitsBy o T n) := by
  let D := exteriorBox R o n T
  let seed : D := ⟨o, seed_mem_exteriorBox ho n⟩
  refine measurableSet_labelInfo (measurableSet_hitsBy o T n) fun ω ω' hEq hω => ?_
  let labels : WeakExitWgt R D := fun e => ω e.val
  have hExtend (u : Site d) (hu : u ∈ D) (v : Site d) (ha : spreadAdj R u v) :
      spreadWeight ω u v = spreadWeight (weakExitExtend labels) u v := by
    rw [spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha, weakExitExtend,
      dite_eq_left ⟨u, Sym2.mem_mk_left _ _, hu⟩]
  obtain ⟨w, hw, hFirst⟩ := firstHitBy_exists hω
  obtain ⟨i, hi, hAt⟩ := firstHitBy_weak ho labels
    (fun u hu v _ ha => hExtend u hu v ha) hFirst
  by_contra hAvoid
  have hAgree := ordinaryPrimSites_eq_weakPrimVisited (o := seed) (ω := ω') (labels := labels) (n := n)
    (fun j hj => ordinaryPrimSites_subset_exteriorBox hj.le (fun z hz hzT =>
      hAvoid ⟨z, ordinaryPrimSites_mono ω' {o} hj.le hz, hzT⟩))
    (fun j hj e he => by
      have hu : e.1 ∈ D := ordinaryPrimSites_subset_exteriorBox hj.le (fun z hz hzT =>
        hAvoid ⟨z, ordinaryPrimSites_mono ω' {o} hj.le hz, hzT⟩) he.1
      rw [← hExtend _ hu _ he.2.2, spreadWeight_eq_label _ he.2.2,
        spreadWeight_eq_label _ he.2.2,
        hEq (show (⟨s(e.1, e.2), he.2.2⟩ : SpreadBond d R) ∈
          {e | ∃ u ∈ e.val, u ∈ D} from ⟨e.1, Sym2.mem_mk_left _ _, hu⟩)])
  have hMem := (mem_weakPrimVisited_iff labels seed w n).mpr ⟨i, hi, hAt⟩
  exact hAvoid ⟨w, hAgree ▸ hMem, hw⟩

private def invasionInBox (R : ℕ) (o : Site d) (n : ℕ) (ω : SpreadWgt d R) : Finset (Site d) :=
  (finiteBox o (n * R)).filter (fun z => z ∈ invasionSites ω 0)

private theorem measurable_invasionInBox (o : Site d) (n : ℕ) :
    @Measurable _ _ (winningHistoryInfo d R) _ (invasionInBox R o n) := by
  let _ : MeasurableSpace (SpreadWgt d R) := winningHistoryInfo d R
  refine measurable_finset_iff.mpr fun w => ?_
  apply measurableSet_setOfPred.mp
  unfold invasionInBox
  by_cases h : w ∈ finiteBox o (n * R)
  · simpa only [Finset.mem_filter, h, true_and] using measurableSet_history_mem (d := d) (R := R) w
  · simp only [Finset.mem_filter, h, false_and, Set.ofPred_false]
    exact MeasurableSet.empty

private theorem resample_hitsBy_subset {ω fresh : SpreadWgt d R}
    {o : Site d} {n : ℕ} {S : Finset (Site d)} (hS : invasionInBox R o n ω = S)
    (hThreshold : ∀ e : SpreadBond d R,
      bondBetween e (invasionSites ω 0) (invasionSites ω 0)ᶜ → spreadPc d R ≤ unusedThreshold ω e)
    (hInj : Function.Injective (resampleLabels (weakThreshold (S : Set (Site d))ᶜ) fresh)) :
    resampleLabels (fun e => unusedThreshold ω e) fresh ∈ hitsBy o (↑S) n →
      resampleLabels (weakThreshold (S : Set (Site d))ᶜ) fresh ∈ hitsBy o (↑S) n := by
  apply hitsBy_mono_boundary hInj
  intro u hu huS v hv ha
  have hMem (z : Site d) (hz : z ∈ finiteBox o (n * R)) : z ∈ S ↔ z ∈ invasionSites ω 0 := by
    rw [← hS, invasionInBox, Finset.mem_filter, and_iff_right hz]
  let e : SpreadBond d R := ⟨s(u, v), ha⟩
  have ht := weakThreshold_edge (S : Set (Site d))ᶜ
    (show u ∈ (S : Set (Site d))ᶜ from huS) ha
  rw [spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
  change (resampleLabels (weakThreshold (S : Set (Site d))ᶜ) fresh e : ℝ) ≤
    (resampleLabels (fun e => unusedThreshold ω e) fresh e : ℝ) ∧
      (v ∉ (S : Set (Site d)) → (resampleLabels (weakThreshold (S : Set (Site d))ᶜ) fresh e : ℝ) =
        (resampleLabels (fun e => unusedThreshold ω e) fresh e : ℝ))
  by_cases hvS : v ∈ S
  · have hle := hThreshold e
      ⟨⟨v, Sym2.mem_mk_right _ _, (hMem v hv).mp hvS⟩,
        u, Sym2.mem_mk_left _ _, fun h => huS ((hMem u hu).mpr h)⟩
    have htv : weakThreshold (S : Set (Site d))ᶜ e = spreadPc d R :=
      ht.trans (ite_eq_right (show v ∉ (S : Set (Site d))ᶜ from fun h => h hvS))
    refine ⟨?_, fun hv' => (hv' hvS).elim⟩
    simp only [resampleLabels, htv, Icc.coe_convexComb]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (show (spreadPc d R : ℝ) ≤ (unusedThreshold ω e : ℝ) from hle)
        (sub_nonneg.mpr (fresh e).property.2)) le_rfl
  · have hzero := unusedThreshold_eq_zero (e := e) (fun z hz hzT => by
      rcases Sym2.mem_iff.mp hz with hzu | hzv
      · exact huS ((hMem u hu).mpr (hzu ▸ hzT))
      · exact hvS ((hMem v hv).mpr (hzv ▸ hzT)))
    have htv : weakThreshold (S : Set (Site d))ᶜ e = 0 :=
      ht.trans (ite_eq_left (show v ∈ (S : Set (Site d))ᶜ from hvS))
    simp only [resampleLabels, htv, hzero, le_rfl, implies_true, and_self]

private theorem weak_hitsBy_le {C : ℝ}
    (hExit : ∀ D : Finset (Site d), ∀ o : D, ∀ w ∉ D,
      (weakExitLaw R D).real {labels | ∃ j, weakPrimAt labels o j = some w} ≤ C * k 2 (w - o.val))
    {o : Site d} {S : Finset (Site d)} (ho : o ∉ S) (n : ℕ) :
    spreadLaw d R (resampleLabels (weakThreshold (S : Set (Site d))ᶜ) ⁻¹' hitsBy o (↑S) n) ≤
      ∑' w : Site d, if w ∈ S then ENNReal.ofReal (C * k 2 (w - o)) else 0 := by
  let A (w : Site d) : Set (SpreadWgt d R) := if w ∈ S then
    ⋃ m, {fresh | firstHitBy (resampleLabels (weakThreshold (S : Set (Site d))ᶜ) fresh) o (↑S) m w}
    else ∅
  have hSub : resampleLabels (weakThreshold (S : Set (Site d))ᶜ) ⁻¹' hitsBy o (↑S) n ⊆ ⋃ w, A w := by
    intro ω hω
    obtain ⟨w, hw, hFirst⟩ := firstHitBy_exists hω
    apply Set.mem_iUnion.mpr ⟨w, ?_⟩
    simp only [A, ite_eq_left (show w ∈ S from hw)]
    exact Set.mem_iUnion.mpr ⟨n, hFirst⟩
  refine ((measure_mono hSub).trans (measure_iUnion_le A)).trans (ENNReal.tsum_le_tsum fun w => ?_)
  by_cases hw : w ∈ S
  · simp only [A, ite_eq_left hw]
    rw [← ofReal_measureReal (measure_ne_top (spreadLaw d R) _)]
    exact ENNReal.ofReal_le_ofReal (weakFirstHit_le hExit ho hw)
  · simp [A, hw]

private theorem hit_on_history_fiber_le (unused : paperLemUnusedLabels) (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    {C : ℝ}
    (hExit : ∀ D : Finset (Site d), ∀ o : D, ∀ w ∉ D,
      (weakExitLaw R D).real {labels | ∃ j, weakPrimAt labels o j = some w} ≤ C * k 2 (w - o.val))
    {H : Set (SpreadWgt d R)} (hH : MeasurableSet[winningHistoryInfo d R] H)
    {o : Site d} {n : ℕ} {S : Finset (Site d)} (ho : o ∉ S)
    (hS : ∀ ω ∈ H, invasionInBox R o n ω = S) :
    spreadLaw d R (H ∩ hitsBy o (↑S) n) ≤
      ∑' w : Site d, ENNReal.ofReal (C * k 2 (w - o)) *
        spreadLaw d R (H ∩ {ω | w ∈ invasionSites ω 0}) := by
  let μ := spreadLaw d R
  let A := hitsBy (R := R) o (S : Set (Site d)) n
  have hd : 1 ≤ d := by have := mf.dim_gt_six; omega
  have hThreshold := (unused d R hd mf.range_pos hFinite).1
  have hInj := resampleLabels_ae_injective (weakThreshold (S : Set (Site d))ᶜ) (fun e => by
    unfold weakThreshold
    split
    · exact spreadPc_lt_one mf hFinite
    · norm_num)
  have hLaw := unusedLabels_resample unused hd mf.range_pos hFinite hH
    (hitsBy_uses_exterior (n := n) ho) (fun ω hω e ⟨u, hu, huD⟩ => by
      have h := mem_exteriorBox.mp huD
      refine ⟨u, hu, fun huT => h.2 ?_⟩
      rw [← hS ω hω]
      exact Finset.mem_filter.mpr ⟨h.1, huT⟩)
  change μ (H ∩ A) = _ at hLaw
  rw [hLaw]
  calc
    _ ≤ ∫⁻ _ in H, (∑' w : Site d, if w ∈ S then ENNReal.ofReal (C * k 2 (w - o)) else 0) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (winningHistoryInfo_le H hH), ae_restrict_of_ae hThreshold]
        with ω hω hGood
      refine (measure_mono_ae (s := resampleLabels (fun e => unusedThreshold ω e) ⁻¹' A)
        (t := resampleLabels (weakThreshold (S : Set (Site d))ᶜ) ⁻¹' A) ?_).trans
          (weak_hitsBy_le hExit ho n)
      filter_upwards [hInj] with fresh hfresh
      exact resample_hitsBy_subset (hS ω hω) hGood hfresh
    _ = ∑' w : Site d, (if w ∈ S then ENNReal.ofReal (C * k 2 (w - o)) else 0) * μ H := by
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.tsum_mul_right]
    _ ≤ _ := ENNReal.tsum_le_tsum fun w => by
      by_cases hw : w ∈ S
      · have hSub : H ⊆ H ∩ {ω | w ∈ invasionSites ω 0} := fun ω hω =>
          ⟨hω, (Finset.mem_filter.mp (show w ∈ invasionInBox R o n ω from (hS ω hω).symm ▸ hw)).2⟩
        rw [ite_eq_left hw]
        exact mul_le_mul_of_nonneg_left (measure_mono hSub) zero_le
      · simp [hw]

private def meetingBy (o : Site d) (n : ℕ) : Set (SpreadWgt d R) :=
  {ω | ∃ z ∈ ordinaryPrimSites ω {o} n, z ∈ invasionSites ω 0}

private theorem measurableSet_meetingBy (o : Site d) (n : ℕ) :
    MeasurableSet (meetingBy (R := R) o n) :=
  (Measurable.exists fun z => (measurable_of_countable (fun P : Finset (Site d) => z ∈ P) |>.comp
    (measurable_ordinaryPrimSites o n)).and (measurableSet_invasionSites_mem 0 z).mem).setOf

private theorem meetingBy_le (unused : paperLemUnusedLabels) (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    {C : ℝ}
    (hExit : ∀ D : Finset (Site d), ∀ o : D, ∀ w ∉ D,
      (weakExitLaw R D).real {labels | ∃ j, weakPrimAt labels o j = some w} ≤ C * k 2 (w - o.val))
    {H : Set (SpreadWgt d R)} (hH : MeasurableSet[winningHistoryInfo d R] H)
    {o : Site d} (ho : ∀ ω ∈ H, o ∉ invasionSites ω 0) (n : ℕ) :
    spreadLaw d R (H ∩ meetingBy o n) ≤
      ∑' w : Site d, ENNReal.ofReal (C * k 2 (w - o)) *
        spreadLaw d R (H ∩ {ω | w ∈ invasionSites ω 0}) := by
  let μ := spreadLaw d R
  let part (S : Finset (Site d)) := H ∩ {ω | invasionInBox R o n ω = S}
  have hPart (S : Finset (Site d)) : MeasurableSet[winningHistoryInfo d R] (part S) := by
    let _ : MeasurableSpace (SpreadWgt d R) := winningHistoryInfo d R
    exact hH.inter (measurableSet_eq_fun (measurable_invasionInBox o n) measurable_const)
  have hPartition (B : Set (SpreadWgt d R)) (hB : MeasurableSet B) :
      μ (H ∩ B) = ∑' S, μ (part S ∩ B) := by
    rw [show H ∩ B = ⋃ S, part S ∩ B by ext ω; simp [part, and_assoc, and_left_comm]]
    exact measure_iUnion (fun S T hST => Set.disjoint_left.mpr fun ω hω hω' =>
      hST (hω.1.2.symm.trans hω'.1.2)) (fun S => (winningHistoryInfo_le _ (hPart S)).inter hB)
  rw [hPartition _ (measurableSet_meetingBy o n)]
  calc
    _ ≤ ∑' S, ∑' w : Site d, ENNReal.ofReal (C * k 2 (w - o)) *
        μ (part S ∩ {ω | w ∈ invasionSites ω 0}) := by
      refine ENNReal.tsum_le_tsum fun S => ?_
      by_cases h : (part S).Nonempty
      · obtain ⟨ω, hω, hS⟩ := h
        have hoS : o ∉ S := fun h => ho ω hω (Finset.mem_filter.mp (hS.symm ▸ h)).2
        have hEq : part S ∩ meetingBy o n = part S ∩ hitsBy o (↑S) n := by
          ext η
          refine and_congr_right fun hη => ?_
          apply exists_congr
          intro z
          refine and_congr_right fun hz => ?_
          rw [← hη.2, invasionInBox, Finset.mem_coe, Finset.mem_filter, and_iff_right
            (ordinaryPrimSites_subset_box η o n hz)]
        rw [hEq]
        exact hit_on_history_fiber_le unused mf hFinite hExit (hPart S) hoS fun _ hω' => hω'.2
      · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.empty_inter, measure_empty]
        exact zero_le
    _ = _ := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun w => ?_
      rw [ENNReal.tsum_mul_left, hPartition _ (measurableSet_invasionSites_mem 0 w)]

private def invasionMeeting (o : Site d) : Set (SpreadWgt d R) :=
  {ω | (invasionSites ω 0 ∩ invasionSites ω o).Nonempty}

/-- The conditional bound of lines 508–510, integrated over any event in the
first invasion's winning history. The ENNReal series permits an arbitrary
history event before the convolution summability estimate is applied. -/
private theorem invasionMeeting_le (point : paperPropPoint) (unused : paperLemUnusedLabels)
    (percolation : paperLemPercolationInputs) (mf : MeanField d R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (o : Site d) (H : Set (SpreadWgt d R)),
      MeasurableSet[winningHistoryInfo d R] H →
        spreadLaw d R (H ∩ invasionMeeting o) ≤
          spreadLaw d R (H ∩ {ω | o ∈ invasionSites ω 0}) +
          ∑' w : Site d, ENNReal.ofReal (C * k 2 (w - o)) *
            spreadLaw d R (H ∩ {ω | w ∈ invasionSites ω 0}) := by
  obtain ⟨C, hC, hPoint⟩ := point d R mf
  refine ⟨C, hC, fun o H hH => ?_⟩
  let μ := spreadLaw d R
  let seed := {ω : SpreadWgt d R | o ∈ invasionSites ω 0}
  let H₀ := H ∩ seedᶜ
  have hH₀ : MeasurableSet[winningHistoryInfo d R] H₀ :=
    hH.inter (measurableSet_history_mem o).compl
  have hUnion : H₀ ∩ invasionMeeting o = ⋃ n, H₀ ∩ meetingBy o n := by
    ext ω
    simp only [invasionMeeting, meetingBy, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.Nonempty, mem_invasionSites_iff ω o]
    aesop
  have hMonotone : Monotone (fun n => H₀ ∩ meetingBy o n) := by
    rintro m n h ω ⟨hω, z, hz, hzT⟩
    exact ⟨hω, z, ordinaryPrimSites_mono ω {o} h hz, hzT⟩
  have hOutside : μ (H₀ ∩ invasionMeeting o) ≤
      ∑' w : Site d, ENNReal.ofReal (C * k 2 (w - o)) * μ (H ∩ {ω | w ∈ invasionSites ω 0}) := by
    rw [hUnion, hMonotone.measure_iUnion]
    refine iSup_le fun n => (meetingBy_le unused mf
      (criticalFiniteness_of_percolationInputs percolation d R mf)
      (fun D s => (hPoint D s).2) hH₀ (fun _ hω => hω.2) n).trans
        (ENNReal.tsum_le_tsum fun w =>
          mul_le_mul_of_nonneg_left (measure_mono fun _ hω => ⟨hω.1.1, hω.2⟩) zero_le)
  have hSub : H ∩ invasionMeeting o ⊆ (H ∩ seed) ∪ (H₀ ∩ invasionMeeting o) := by
    rintro ω ⟨hω, hHit⟩
    by_cases h : ω ∈ seed
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr ⟨⟨hω, h⟩, hHit⟩
  exact ((measure_mono hSub).trans (measure_union_le _ _)).trans (add_le_add le_rfl hOutside)

/-! ### Step B, the forest two-point function (lines 513–526) -/

/-- Sum the radial majorant on finite sets. The inner layers are bounded by
the outermost inner layer, and the outer layers by an inverse-square tail. -/
private theorem radial_convolution_sum (hd : 6 < d) {i j : ℝ}
    (hi : 1 ≤ i) (hij : i + j = 6) {r : ℕ} (hr : 0 < r) (S : Finset (Site d)) :
    (∑ w ∈ S, (shellRadius w : ℝ) ^ (i - d) *
        (max (r : ℝ) (shellRadius w : ℝ)) ^ (j - d)) ≤
      2 * shellCount d * (r : ℝ) ^ (6 - (d : ℝ)) := by
  let N := max r (S.sup shellRadius)
  let profile (t : ℕ) : ℝ := (t : ℝ) ^ (i - 1) * (max (r : ℝ) (t : ℝ)) ^ (j - d)
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hRN : r ≤ N := le_max_left _ _
  have hCount : 0 ≤ shellCount d := by unfold shellCount; positivity
  have hSmall : ∑ t ∈ Finset.Ioc 0 r, profile t ≤ (r : ℝ) ^ (6 - (d : ℝ)) := calc
    _ ≤ ∑ _ ∈ Finset.Ioc 0 r, (r : ℝ) ^ (5 - (d : ℝ)) := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht' : (t : ℝ) ≤ r := Nat.cast_le.mpr (Finset.mem_Ioc.mp ht).2
      dsimp only [profile]
      rw [max_eq_left ht', ← show i - 1 + (j - d) = 5 - d by linarith,
        Real.rpow_add hr']
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (Nat.cast_nonneg t) ht' (sub_nonneg.mpr hi)) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      nth_rw 1 [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hr']
      congr 1
      ring
  have hLarge : ∑ t ∈ Finset.Ioc r N, profile t ≤ (r : ℝ) ^ (6 - (d : ℝ)) := calc
    _ ≤ ∑ t ∈ Finset.Ioc r N, (r : ℝ) ^ (7 - (d : ℝ)) * ((t : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum fun t ht => ?_
      have hrt : (r : ℝ) ≤ t := Nat.cast_le.mpr (Finset.mem_Ioc.mp ht).1.le
      have ht' := hr'.trans_le hrt
      have hPower : (t : ℝ) ^ (i - 1) * (t : ℝ) ^ (j - d) =
          (t : ℝ) ^ (7 - (d : ℝ)) * ((t : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_neg ht'.le, ← Real.rpow_add ht', ← Real.rpow_add ht']
        congr 1
        linarith
      dsimp only [profile]
      rw [max_eq_right hrt, hPower]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr' hrt (sub_nonpos.mpr hd')) (by positivity)
    _ = (r : ℝ) ^ (7 - (d : ℝ)) * ∑ t ∈ Finset.Ioc r N, ((t : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ (r : ℝ) ^ (7 - (d : ℝ)) * (r : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left
        ((sum_Ioc_inv_sq_le_sub (α := ℝ) hr.ne' hRN).trans (sub_le_self _ (by positivity)))
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr']
      congr 1
      ring
  have hSum : ∑ t ∈ Finset.Ioc 0 N, profile t ≤ 2 * (r : ℝ) ^ (6 - (d : ℝ)) := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le r) hRN,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl r))]
    linarith
  have hLayers (t : ℕ) (ht : 0 < t) :
      (∑ w ∈ S with shellRadius w = t, (shellRadius w : ℝ) ^ (i - d) *
        (max (r : ℝ) (shellRadius w : ℝ)) ^ (j - d)) ≤ shellCount d * profile t := by
    let a := (t : ℝ) ^ (i - d) * (max (r : ℝ) (t : ℝ)) ^ (j - d)
    have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    calc
      _ = ∑ w ∈ S with shellRadius w = t, a := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [(Finset.mem_filter.mp hw).2]
      _ = ((S.filter fun w => shellRadius w = t).card : ℝ) * a := by simp [nsmul_eq_mul]
      _ ≤ (shellCount d * (t : ℝ) ^ (d - 1)) * a :=
        mul_le_mul_of_nonneg_right (count_layer (by omega) S t ht) (by dsimp [a]; positivity)
      _ = _ := by
        dsimp only [a, profile]
        rw [mul_assoc (shellCount d), ← mul_assoc ((t : ℝ) ^ (d - 1)),
          ← Real.rpow_natCast (t : ℝ), ← Real.rpow_add ht', Nat.cast_sub (show 1 ≤ d by omega)]
        simp only [Nat.cast_one]
        rw [show (d : ℝ) - 1 + (i - d) = i - 1 by ring]
  have hMaps (w : Site d) (hw : w ∈ S) : shellRadius w ∈ Finset.Ioc 0 N :=
    Finset.mem_Ioc.mpr ⟨shellRadius_pos w, (Finset.le_sup hw).trans (le_max_right ..)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  calc
    _ ≤ ∑ t ∈ Finset.Ioc 0 N, shellCount d * profile t :=
      Finset.sum_le_sum fun t ht => hLayers t (Finset.mem_Ioc.mp ht).1
    _ = shellCount d * ∑ t ∈ Finset.Ioc 0 N, profile t := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum hCount).trans_eq (by ring)

private theorem kernel_conv_finite (hd : 6 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Site d) (S : Finset (Site d)),
      ∑ w ∈ S, k 4 w * k 2 (x - w) ≤ K * k 6 x := by
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  let a : ℝ := 2 ^ ((d : ℝ) - 2)
  let b : ℝ := 2 ^ ((d : ℝ) - 4)
  refine ⟨(a + b) * (2 * shellCount d), by dsimp [a, b, shellCount]; positivity, fun x S => ?_⟩
  let r := shellRadius x
  let f (i j : ℝ) (w : Site d) :=
    (shellRadius w : ℝ) ^ (i - d) * (max (r : ℝ) (shellRadius w : ℝ)) ^ (j - d)
  have hPos (i j : ℝ) (w : Site d) : 0 ≤ f i j w := by dsimp [f]; positivity
  have hrw (w : Site d) : (r : ℝ) ≤ (shellRadius w : ℝ) + (shellRadius (x - w) : ℝ) := by
    have h := norm_add_le (x - w) w
    rw [sub_add_cancel] at h
    simp only [r, shellRadius, Nat.cast_add, Nat.cast_one, WP2.ModelChecks.rad_eq_norm]
    linarith
  have hSide {i j : ℝ} (hj : j ≤ d) (w : Site d) (hw : shellRadius w ≤ shellRadius (x - w)) :
      k i w * k j (x - w) ≤ (2 : ℝ) ^ ((d : ℝ) - j) * f i j w := by
    let u : ℝ := max (r : ℝ) (shellRadius w : ℝ)
    have hu : 0 < u := (Nat.cast_pos.mpr (shellRadius_pos x)).trans_le (le_max_left ..)
    have hw' : (shellRadius w : ℝ) ≤ shellRadius (x - w) := Nat.cast_le.mpr hw
    have hScale : u / 2 ≤ (shellRadius (x - w) : ℝ) :=
      (div_le_iff₀ (by norm_num)).mpr (max_le (by linarith [hrw w]) (by linarith))
    have hPower := Real.rpow_le_rpow_of_nonpos (show 0 < u / 2 by positivity) hScale (sub_nonpos.mpr hj)
    rw [Real.div_rpow hu.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), neg_sub] at hPower
    have hMain := mul_le_mul_of_nonneg_left hPower
      (show 0 ≤ (shellRadius w : ℝ) ^ (i - (d : ℝ)) by positivity)
    calc
      _ = (shellRadius w : ℝ) ^ (i - d) * (shellRadius (x - w) : ℝ) ^ (j - d) := by
        simp only [k, shellRadius, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
      _ ≤ _ := hMain
      _ = _ := by dsimp only [f, u]; ring
  have hPoint (w : Site d) : k 4 w * k 2 (x - w) ≤ a * f 4 2 w + b * f 2 4 (x - w) := by
    rcases le_total (shellRadius w) (shellRadius (x - w)) with h | h
    · exact (hSide (show (2 : ℝ) ≤ d by linarith) w h).trans
        (le_add_of_nonneg_right (mul_nonneg (by dsimp [b]; positivity) (hPos 2 4 _)))
    · have h' : shellRadius (x - w) ≤ shellRadius (x - (x - w)) := by simpa only [sub_sub_cancel] using h
      have hb := hSide (i := 2) (show (4 : ℝ) ≤ d by linarith) (x - w) h'
      rw [sub_sub_cancel, mul_comm (k 2 (x - w))] at hb
      exact hb.trans (le_add_of_nonneg_left (mul_nonneg (by dsimp [a]; positivity) (hPos 4 2 _)))
  have hFirst := radial_convolution_sum hd (i := 4) (j := 2) (by norm_num) (by norm_num)
    (shellRadius_pos x) S
  have hSecond := radial_convolution_sum hd (i := 2) (j := 4) (by norm_num) (by norm_num)
    (shellRadius_pos x) (S.image (fun w => x - w))
  rw [Finset.sum_image (fun _ _ _ _ h => sub_right_injective h)] at hSecond
  calc
    _ ≤ ∑ w ∈ S, (a * f 4 2 w + b * f 2 4 (x - w)) := Finset.sum_le_sum fun w _ => hPoint w
    _ = a * (∑ w ∈ S, f 4 2 w) + b * (∑ w ∈ S, f 2 4 (x - w)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * (2 * shellCount d * (r : ℝ) ^ (6 - (d : ℝ))) +
        b * (2 * shellCount d * (r : ℝ) ^ (6 - (d : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hFirst (by dsimp [a]; positivity))
        (mul_le_mul_of_nonneg_left hSecond (by dsimp [b]; positivity))
    _ = _ := by simp only [r, shellRadius, Nat.cast_add, Nat.cast_one, k, add_comm (1 : ℝ)]; ring

/-- Averaging the hitting estimate over the first invasion gives the first
inequality in line 526. Summability lets us take real-valued probabilities. -/
private theorem forestProb_le_convolution (meeting : ForestMeetingInput) (mf : MeanField d R)
    {C : ℝ} (hC : 0 ≤ C)
    (hHit : ∀ (o : Site d) (H : Set (SpreadWgt d R)), MeasurableSet[winningHistoryInfo d R] H →
      spreadLaw d R (H ∩ invasionMeeting o) ≤
        spreadLaw d R (H ∩ {ω | o ∈ invasionSites ω 0}) +
        ∑' w : Site d, ENNReal.ofReal (C * k 2 (w - o)) *
          spreadLaw d R (H ∩ {ω | w ∈ invasionSites ω 0}))
    (x : Site d) (hSum : Summable (fun w => invasionProb d R w * k 2 (x - w))) :
    forestProb d R x ≤ invasionProb d R x + C * conv (k 2) (invasionProb d R) x := by
  let μ := spreadLaw d R
  have hd : 1 ≤ d := by have := mf.dim_gt_six; omega
  have hEq : μ {ω | Relation.ReflTransGen (forestAdj ω) 0 x} = μ (invasionMeeting x) := by
    apply measure_congr
    filter_upwards [meeting.connected_iff_meeting d R hd mf.range_pos] with ω hω
    exact propext (hω 0 x)
  have hAvg := hHit x Set.univ MeasurableSet.univ
  simp only [Set.univ_inter] at hAvg
  have hTerm (w : Site d) : ENNReal.ofReal (C * k 2 (w - x)) * μ {ω | w ∈ invasionSites ω 0} =
      ENNReal.ofReal (C * (invasionProb d R w * k 2 (x - w))) := by
    rw [← ofReal_measureReal (measure_ne_top μ _), ← ENNReal.ofReal_mul (mul_nonneg hC (kernel_nonneg _ _))]
    change ENNReal.ofReal (C * k 2 (w - x) * invasionProb d R w) = _
    rw [kernel_sub_comm 2 w x]
    congr 1
    ring
  let term (w : Site d) := C * (invasionProb d R w * k 2 (x - w))
  have hn (w : Site d) : 0 ≤ term w :=
    mul_nonneg hC (mul_nonneg measureReal_nonneg (kernel_nonneg 2 (x - w)))
  have hg : ENNReal.ofReal (invasionProb d R x) = μ {ω | x ∈ invasionSites ω 0} :=
    ofReal_measureReal (measure_ne_top μ _)
  have hgNonneg : 0 ≤ invasionProb d R x := measureReal_nonneg
  have hSeries : (∑' w, ENNReal.ofReal (term w)) =
      ∑' w, ENNReal.ofReal (C * k 2 (w - x)) * μ {ω | w ∈ invasionSites ω 0} :=
    tsum_congr fun w => (hTerm w).symm
  have hAvg' : μ (invasionMeeting x) ≤ ENNReal.ofReal (invasionProb d R x + ∑' w, term w) := by
    rw [ENNReal.ofReal_add hgNonneg (tsum_nonneg hn), hg,
      ENNReal.ofReal_tsum_of_nonneg hn (hSum.mul_left C), hSeries]
    exact hAvg
  rw [forestProb, Measure.real, hEq, conv_tsum_at_source, ← hSum.tsum_mul_left C]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hAvg').trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hgNonneg (tsum_nonneg hn)))

/-- The two-point bounds of Proposition 6 (lines 478 and 526). -/
theorem propUpper_twoPoint_of_inputs (point : paperPropPoint) (unused : paperLemUnusedLabels)
    (percolation : paperLemPercolationInputs) (meeting : ForestMeetingInput) (mf : MeanField d R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Site d,
      invasionProb d R x ≤ C * k 4 x ∧ forestProb d R x ≤ C * k 6 x := by
  obtain ⟨Cg, hg, hInv⟩ := invasionUpper_of_point point mf
  obtain ⟨Ch, hh, hHit⟩ := invasionMeeting_le point unused percolation mf
  obtain ⟨K, hK, hFinite⟩ := kernel_conv_finite mf.dim_gt_six
  let C := Cg + Ch * (Cg * K)
  have hCg : Cg ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hg.trans_le hCg, fun x => ⟨(hInv x).trans
    (mul_le_mul_of_nonneg_right hCg (kernel_nonneg 4 x)), ?_⟩⟩
  have hNonneg (w : Site d) : 0 ≤ invasionProb d R w * k 2 (x - w) :=
    mul_nonneg measureReal_nonneg (kernel_nonneg _ _)
  have hSum S : ∑ w ∈ S, invasionProb d R w * k 2 (x - w) ≤ Cg * K * k 6 x := calc
    _ ≤ ∑ w ∈ S, Cg * (k 4 w * k 2 (x - w)) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hInv w) (kernel_nonneg _ _)
    _ = Cg * ∑ w ∈ S, k 4 w * k 2 (x - w) := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hFinite x S) hg.le).trans_eq (by ring)
  have hSummable := summable_of_sum_le hNonneg hSum
  have hConv : conv (k 2) (invasionProb d R) x ≤ Cg * K * k 6 x := by
    rw [conv_tsum_at_source]
    exact hSummable.tsum_le_of_sum_le hSum
  have hKernel : k 4 x ≤ k 6 x :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by linarith)
  calc
    _ ≤ _ := forestProb_le_convolution meeting mf hh.le hHit x hSummable
    _ ≤ Cg * k 6 x + Ch * (Cg * K * k 6 x) :=
      add_le_add ((hInv x).trans (mul_le_mul_of_nonneg_left hKernel hg.le))
        (mul_le_mul_of_nonneg_left hConv hh.le)
    _ = C * k 6 x := by dsimp [C]; ring

/-! ### Step C, infinitely many trees (lines 528–533) -/

private theorem spreadAdj_translate (a u v : Site d) :
    spreadAdj R (a + u) (a + v) ↔ spreadAdj R u v := by
  simp only [spreadAdj, Pi.add_apply, add_sub_add_left_eq_sub]

private def translateBond (a : Site d) (e : SpreadBond d R) : SpreadBond d R :=
  ⟨Sym2.map (a + ·) e.val, by
    refine Sym2.inductionOn e.val (fun u v h => ?_) e.property
    exact (spreadAdj_translate a u v).mpr h⟩

private theorem translateBond_injective (a : Site d) :
    Function.Injective (translateBond (R := R) a) := fun _ _ h =>
  Subtype.ext (Sym2.map.injective (fun _ _ h => add_left_cancel h) (congrArg Subtype.val h))

private def translateLabels (a : Site d) (ω : SpreadWgt d R) : SpreadWgt d R :=
  fun e => ω (translateBond a e)

private theorem spreadWeight_translate (a : Site d) (ω : SpreadWgt d R) (u v : Site d) :
    spreadWeight (translateLabels a ω) u v = spreadWeight ω (a + u) (a + v) := by
  by_cases h : spreadAdj R u v
  · have h' := (spreadAdj_translate a u v).mpr h
    rw [spreadWeight_eq_label _ h, spreadWeight_eq_label _ h']
    rfl
  · have h' := fun h' => h ((spreadAdj_translate a u v).mp h')
    simp only [spreadWeight, dite_eq_right h, dite_eq_right h']

private theorem reachable_translate {r₁ r₂ : Site d → Site d → Prop} (a : Site d)
    (edges : ∀ u v, r₁ u v ↔ r₂ (a + u) (a + v)) (u v : Site d) :
    Relation.ReflTransGen r₁ u v ↔ Relation.ReflTransGen r₂ (a + u) (a + v) := by
  refine ⟨Relation.ReflTransGen.lift (a + ·) (fun s t h => (edges s t).mp h) u v, ?_⟩
  intro h
  have back (s t : Site d) (hst : r₂ s t) : r₁ (-a + s) (-a + t) :=
    (edges _ _).mpr (by simpa only [← add_assoc, add_neg_cancel, zero_add] using hst)
  simpa only [Function.onFun, ← add_assoc, neg_add_cancel, zero_add] using
    (Relation.ReflTransGen.lift (-a + ·) back _ _ h)

private theorem forestAdj_translate (a : Site d) (ω : SpreadWgt d R) (u v : Site d) :
    forestAdj (translateLabels a ω) u v ↔ forestAdj ω (a + u) (a + v) := by
  have hPath := reachable_translate a (u := u) (v := v) (r₁ := fun s t =>
    spreadOpened (translateLabels a ω) (spreadWeight (translateLabels a ω) u v) s t ∧
      ¬ WP2.sameBond u v s t)
    (r₂ := fun s t => spreadOpened ω (spreadWeight ω (a + u) (a + v)) s t ∧
      ¬ WP2.sameBond (a + u) (a + v) s t) (fun s t => by
        simp only [spreadOpened, spreadWeight_translate, spreadAdj_translate, WP2.sameBond, add_right_inj])
  exact and_congr (spreadAdj_translate a u v).symm (not_congr hPath)

private theorem measurable_forestAdj (u v : Site d) :
    Measurable (fun ω : SpreadWgt d R => forestAdj ω u v) :=
  measurable_const.and (measurable_reachable (fun s t =>
    (measurable_const.and ((measurable_spreadWeight s t).le' (measurable_spreadWeight u v))).and
      measurable_const) u v).not

private theorem forest_stationary (o x : Site d) :
    (spreadLaw d R).real {ω | Relation.ReflTransGen (forestAdj ω) o x} = forestProb d R (x - o) := by
  let A : Set (SpreadWgt d R) := {ω | Relation.ReflTransGen (forestAdj ω) 0 (x - o)}
  have hA : MeasurableSet A := (measurable_reachable measurable_forestAdj 0 (x - o)).setOf
  have hMap : (spreadLaw d R).map (translateLabels o) = spreadLaw d R :=
    Measure.map_infinitePi_infinitePi_of_inj (translateBond_injective o)
  have hPre : translateLabels o ⁻¹' A = {ω | Relation.ReflTransGen (forestAdj ω) o x} := by
    ext ω
    have h := reachable_translate o (forestAdj_translate o ω) 0 (x - o)
    simpa [A, add_comm o] using h
  have hm : Measurable (translateLabels (R := R) o) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (translateBond o e)
  rw [← hPre, ← map_measureReal_apply hm hA, hMap]
  rfl

/-- The finite-seed argument in lines 528–533. For each tuple size, the pair
probabilities vanish as the spacing tends to infinity. -/
private theorem infinitelyManyTrees_of_decay (hd : 6 < d) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x : Site d, forestProb d R x ≤ C * k 6 x) :
    infinitelyManyTrees d R := by
  let μ := spreadLaw d R
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  refine ae_all_iff.mpr fun m => ?_
  let seeds (K : ℕ) (i : Fin m) : Site d := fun _ => (K : ℤ) * (i.val : ℤ)
  let P := {p : Fin m × Fin m // p.1 ≠ p.2}
  let A (K : ℕ) (p : P) : Set (SpreadWgt d R) :=
    {ω | Relation.ReflTransGen (forestAdj ω) (seeds K p.val.1) (seeds K p.val.2)}
  have hDist (K : ℕ) (p : P) : K ≤ rad (seeds K p.val.2 - seeds K p.val.1) := by
    let c : Fin d := ⟨0, by omega⟩
    have h := (WP2.ModelChecks.rad_le_iff _ _).mp
      (le_refl (rad (seeds K p.val.2 - seeds K p.val.1))) c
    change ((K : ℤ) * (p.val.2.val : ℤ) - (K : ℤ) * (p.val.1.val : ℤ)).natAbs ≤ _ at h
    rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast] at h
    have hne : (p.val.2.val : ℤ) ≠ (p.val.1.val : ℤ) := fun h =>
      p.property (Fin.ext (by exact_mod_cast h.symm))
    exact (Nat.le_mul_of_pos_right K (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))).trans h
  have hPair (K : ℕ) (p : P) : μ.real (A K p) ≤ C * (1 + (K : ℝ)) ^ (6 - (d : ℝ)) := by
    change (spreadLaw d R).real {ω | Relation.ReflTransGen (forestAdj ω)
      (seeds K p.val.1) (seeds K p.val.2)} ≤ _
    rw [forest_stationary]
    exact (hBound _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (add_le_add le_rfl (Nat.cast_le.mpr (hDist K p))) (sub_nonpos.mpr hd'.le)) hC)
  have hGrow : Tendsto (fun K : ℕ => 1 + (K : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) tendsto_natCast_atTop_atTop
  have hDecay : Tendsto (fun K : ℕ => C * (1 + (K : ℝ)) ^ (6 - (d : ℝ))) atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    simpa only [neg_sub, Function.comp_def, mul_zero] using
      hConst.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hd')).comp hGrow)
  have hLim : Tendsto (fun K => ∑ p : P, μ.real (A K p)) atTop (𝓝 0) := by
    have hp (p : P) : Tendsto (fun K => μ.real (A K p)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDecay
        (fun _ => measureReal_nonneg) (fun K => hPair K p)
    simpa using tendsto_finsetSum Finset.univ (fun p _ => hp p)
  let bad : Set (SpreadWgt d R) := {ω | ¬ ∃ s : Fin m → Site d,
    ∀ i j, i ≠ j → ¬ Relation.ReflTransGen (forestAdj ω) (s i) (s j)}
  have hCover (K : ℕ) : bad ⊆ ⋃ p : P, A K p := by
    intro ω hω
    by_contra h
    exact hω ⟨seeds K, fun i j hij hConn => h (Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, hConn⟩)⟩
  apply ae_iff.mpr
  change μ bad = 0
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hLim (fun K =>
    (measureReal_mono (hCover K)).trans (measureReal_iUnion_fintype_le _))) measureReal_nonneg

/-- Proposition 6 (lines 465–534), with the cited forest meeting criterion. -/
theorem propUpper_of_inputs :
    paperPropPoint → paperLemUnusedLabels → paperLemPercolationInputs →
      ForestMeetingInput → paperPropUpper := by
  intro point unused percolation meeting d R mf
  obtain ⟨C, hC, bounds⟩ := propUpper_twoPoint_of_inputs point unused percolation meeting mf
  exact ⟨⟨C, hC, bounds⟩, infinitelyManyTrees_of_decay mf.dim_gt_six hC.le fun x => (bounds x).2⟩

end MSF.Highdim

end
