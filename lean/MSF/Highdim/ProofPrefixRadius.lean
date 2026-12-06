import MSF.Highdim.ProofClusterTests
import MSF.Highdim.ProofCapacityVolume
import Mathlib.MeasureTheory.Function.L2Space

/-! Radius and mass before contact, Proposition 25 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site rad)
open scoped BigOperators Classical

open private interiorWinningEdges isVolumeExponent measurable_weakPrimAt measurable_X_b
  preContactMoment preContactRadius testedClusterDiameter V_b_subset_domain
  weakExitLaw_isProbabilityMeasure from MSF.Highdim.StatementsB
open private mem_weakPrimVisited_iff prefix_off_domain rad_le_of_spreadAdj rad_triangle
  weakPrimEdge_minimizes from MSF.Highdim.ProofDyadicDensity
open private path_crosses from MSF.Highdim.ProofForestLower
open private at_not_mem_priorSites at_succ_iff contact_of_open_step measurable_contact
  mem_prefix_iff priorSites prior_subset_visited rad_sub_rev visited_eq_insert_prior
  from MSF.Highdim.ProofExploration
open private eventCount integrable_filter_card integral_filter_card testedStep
  from MSF.Highdim.ProofClusterTests
open private stretchedExp_le_rpow from MSF.Highdim.ProofCapacityVolume

attribute [local instance] weakExitLaw_isProbabilityMeasure

local instance prefixRadiusOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

variable {d R : ℕ} {D : Finset (Site d)}

private theorem radius_le_of_mem_prefix {ω : WeakExitWgt R D} {o : D} {b : ℝ}
    {z : Site d} (hz : z ∈ V_b ω o b) :
    (rad (z - o.val) : ℝ) ≤ (preContactRadius ω o b : ℝ) := by
  exact_mod_cast (Finset.le_sup (f := fun x => rad (x - o.val))
    (Finset.mem_filter.mpr ⟨V_b_subset_domain ω o b hz, hz⟩))

private theorem exists_far_prefix {ω : WeakExitWgt R D} {o : D} {b r : ℝ}
    (hr : 0 < r) (h : r ≤ (preContactRadius ω o b : ℝ)) :
    ∃ z ∈ V_b ω o b, r ≤ (rad (z - o.val) : ℝ) := by
  let P := D.filter fun z => z ∈ V_b ω o b
  have hP : P.Nonempty := by
    by_contra hEmpty
    change r ≤ ((P.sup (fun z => rad (z - o.val)) : ℕ) : ℝ) at h
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty] at h
    exact hr.not_ge (by simpa using h)
  obtain ⟨z, hz, hSup⟩ := P.exists_mem_eq_sup hP (fun z => rad (z - o.val))
  exact ⟨z, (Finset.mem_filter.mp hz).2, hSup ▸ h⟩

private theorem visited_card_of_visit {ω : WeakExitWgt R D} {o : D} {n : ℕ}
    {z : Site d} (hAt : weakPrimAt ω o n = some z) :
    (weakPrimVisited ω o n).card = n + 1 := by
  induction n generalizing z with
  | zero => simp [weakPrimVisited]
  | succ n ih =>
    obtain ⟨u, hEdge⟩ := at_succ_iff.mp hAt
    have hPrev : ∃ x, weakPrimAt ω o n = some x := by
      cases n with
      | zero => exact ⟨o.val, rfl⟩
      | succ j =>
        cases hOld : weakPrimEdge ω o j with
        | some e => exact ⟨e.2, by simp [weakPrimAt, hOld]⟩
        | none =>
          have hSame : weakPrimVisited ω o (j + 1) = weakPrimVisited ω o j := by
            change (match weakPrimEdge ω o j with
              | some e => insert e.2 (weakPrimVisited ω o j)
              | none => weakPrimVisited ω o j) = _
            rw [hOld]
          have hStopped : weakPrimEdge ω o (j + 1) = none := by
            unfold weakPrimEdge at hOld ⊢
            rwa [hSame]
          rw [hStopped] at hEdge
          contradiction
    obtain ⟨x, hx⟩ := hPrev
    rw [visited_eq_insert_prior hAt, Finset.card_insert_of_notMem (at_not_mem_priorSites hAt)]
    exact congrArg (· + 1) (ih hx)

private theorem visit_index_lt_mass {ω : WeakExitWgt R D} {o : D} {b : ℝ}
    {n : ℕ} {z : Site d} (hAt : weakPrimAt ω o n = some z)
    (hBefore : ∀ x ∈ weakPrimVisited ω o n, x ∉ S_b ω b) :
    n < X_b ω o b := by
  have hSubset : (weakPrimVisited ω o n : Set (Site d)) ⊆ V_b ω o b := by
    intro x hx
    obtain ⟨i, hi, hAtX⟩ := (mem_weakPrimVisited_iff ω o x n).mp hx
    exact ⟨i, hAtX, fun j hj y hAtY => hBefore y
      ((mem_weakPrimVisited_iff ω o y n).mpr ⟨j, hj.trans hi, hAtY⟩)⟩
  have hCard := ncard_le_ncard hSubset (D.finite_toSet.subset (V_b_subset_domain ω o b))
  rwa [Set.ncard_coe_finset, visited_card_of_visit hAt] at hCard

private theorem visited_radius_le (ω : WeakExitWgt R D) (o : D) (n : ℕ)
    {z : Site d} (hz : z ∈ weakPrimVisited ω o n) :
    rad (z - o.val) ≤ R * n := by
  induction n generalizing z with
  | zero =>
    have : z = o.val := Finset.mem_singleton.mp hz
    simp [this, WP2.rad]
  | succ n ih =>
    change z ∈ (match weakPrimEdge ω o n with
      | some e => insert e.2 (weakPrimVisited ω o n)
      | none => weakPrimVisited ω o n) at hz
    rw [Nat.mul_succ]
    cases he : weakPrimEdge ω o n with
    | none => exact (ih (by simpa only [he] using hz)).trans (Nat.le_add_right _ _)
    | some e =>
      rw [he, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · have h := (weakPrimEdge_minimizes he).1
        have hDist : rad (e.2 - o.val) ≤ rad (e.2 - e.1) + rad (e.1 - o.val) := by
          exact_mod_cast rad_triangle e.2 e.1 o.val
        rw [rad_sub_rev e.2 e.1] at hDist
        exact hDist.trans (by have := rad_le_of_spreadAdj h.2.2.2; have := ih h.2.1; omega)
      · exact (ih hz).trans (Nat.le_add_right _ _)

/-- The terminal-scale deterministic estimate at line 1768. -/
private theorem radius_le_mul_mass (ω : WeakExitWgt R D) (o : D) (b : ℝ) :
    preContactRadius ω o b ≤ R * X_b ω o b := by
  apply Finset.sup_le
  intro z hz
  obtain ⟨n, hAt, hBefore⟩ := mem_prefix_iff.mp (Finset.mem_filter.mp hz).2
  exact (visited_radius_le ω o n ((mem_weakPrimVisited_iff ω o z n).mpr ⟨n, le_rfl, hAt⟩)).trans
    (Nat.mul_le_mul_left _ (visit_index_lt_mass hAt hBefore).le)

private theorem winner_open_of_contact {ω : WeakExitWgt R D} {o : D} {h : ℝ}
    {n : ℕ} {e : Site d × Site d} (he : weakPrimEdge ω o n = some e)
    {z : Site d} (hz : z ∈ weakPrimVisited ω o n) (hContact : z ∈ S_b ω h) :
    spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + h) e.1 e.2 := by
  have hMin := weakPrimEdge_minimizes he
  rcases hContact with hOut | ⟨_, y, hy, hPath⟩
  · exact (hOut (hMin.1.1 hz)).elim
  obtain ⟨u, hu, v, hv, hOpen, _⟩ := path_crosses
    (A := (weakPrimVisited ω o n : Set (Site d))) hPath hz (fun h => hy (hMin.1.1 h))
  exact ⟨hMin.1.2.2.2, (hMin.2 u v hu hv hOpen.2.1).trans hOpen.2.2⟩

/-- At first contact, the entering edge bounds the distance from the earlier
prefix, and its weight excludes every open edge from that prefix to a new site. -/
private theorem first_contact_boundary {ω : WeakExitWgt R D} {o : D} {h : ℝ}
    {k : ℕ} {z : Site d} (hz : weakPrimAt ω o k = some z) (hContact : z ∈ S_b ω h)
    (hAvoid : ∀ i < k, ∀ x, weakPrimAt ω o i = some x → x ∉ S_b ω h) :
    (rad (z - o.val) : ℝ) ≤ (preContactRadius ω o h : ℝ) + R ∧
      ∀ u ∈ priorSites ω o k, ∀ v ∉ priorSites ω o k,
        ¬ spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + h) u v := by
  cases k with
  | zero =>
    have hzRoot : o.val = z := Option.some.inj hz
    refine ⟨?_, by simp [priorSites]⟩
    rw [← hzRoot, sub_self, WP2.ModelChecks.rad_eq_norm, norm_zero]
    positivity
  | succ j =>
    obtain ⟨x, hx⟩ := at_succ_iff.mp hz
    have hMin := weakPrimEdge_minimizes hx
    obtain ⟨i, hi, hAt⟩ := (mem_weakPrimVisited_iff ω o x j).mp hMin.1.2.1
    have hHeavy : (spreadPc d R : ℝ) + h < spreadWeight (weakExitExtend ω) x z :=
      lt_of_not_ge fun hOpen => hAvoid i (Nat.lt_succ_of_le hi) x hAt
        (contact_of_open_step (hMin.1.1 hMin.1.2.1) ⟨hMin.1.2.2.2, hOpen⟩ hContact)
    have hxPrefix : x ∈ V_b ω o h :=
      ⟨i, hAt, fun l hl y hAtY => hAvoid l (Nat.lt_succ_of_le (hl.trans hi)) y hAtY⟩
    have hDist : (rad (z - x) : ℝ) ≤ R := by
      rw [rad_sub_rev]
      exact_mod_cast rad_le_of_spreadAdj hMin.1.2.2.2
    exact ⟨by linarith only [rad_triangle z x o.val, hDist, radius_le_of_mem_prefix hxPrefix],
      fun u hu v hv hOpen => hHeavy.not_ge ((hMin.2 u v hu hv hOpen.1).trans hOpen.2)⟩

/-- The geometric inclusion behind the radius split, lines 1729–1746. -/
private theorem diameter_of_radius_gap {ω : WeakExitWgt R D} {o : D} {b h r : ℝ} {m : ℕ}
    (hr : 0 < r) (hrR : 4 * (R : ℝ) ≤ r) (hFar : r ≤ (preContactRadius ω o b : ℝ))
    (hNear : (preContactRadius ω o h : ℝ) < r / 4) (hMass : X_b ω o b ≤ m) :
    testedClusterDiameter ω o m ((spreadPc d R : ℝ) + h) (r / 2) := by
  obtain ⟨y, hy, hyFar⟩ := exists_far_prefix hr hFar
  obtain ⟨n, hAtY, hBefore⟩ := mem_prefix_iff.mp hy
  have hn : n < m := (visit_index_lt_mass hAtY hBefore).trans_le hMass
  have hContact : ∃ i ≤ n, ∃ z, weakPrimAt ω o i = some z ∧ z ∈ S_b ω h := by
    by_contra! hNone
    have hyPrefix : y ∈ V_b ω o h := ⟨n, hAtY, hNone⟩
    linarith only [hyFar, radius_le_of_mem_prefix hyPrefix, hNear, hr]
  let k := Nat.find hContact
  obtain ⟨hk, z, hz, hzContact⟩ : k ≤ n ∧ ∃ z, weakPrimAt ω o k = some z ∧ z ∈ S_b ω h :=
    Nat.find_spec hContact
  have hAvoid i (hi : i < k) x (hx : weakPrimAt ω o i = some x) : x ∉ S_b ω h :=
    fun hc => Nat.find_min hContact hi ⟨hi.le.trans hk, x, hx, hc⟩
  obtain ⟨hzNear, hBoundary⟩ := first_contact_boundary hz hzContact hAvoid
  let q := (spreadPc d R : ℝ) + h
  have hPath (i : ℕ) (hi : i ≤ n) (hki : k ≤ i) (x : Site d)
      (hx : weakPrimAt ω o i = some x) :
      Relation.ReflTransGen (testedStep ω o m q) z x := by
    induction i using Nat.strong_induction_on generalizing x with
    | h i ih =>
      by_cases hEq : k = i
      · have hzx : z = x := Option.some.inj ((hEq ▸ hz).symm.trans hx)
        exact hzx ▸ .refl
      cases i with
      | zero => omega
      | succ j =>
        have hkj : k ≤ j := by omega
        obtain ⟨u, hu⟩ := at_succ_iff.mp hx
        have hWin := (weakPrimEdge_minimizes hu).1
        have hzSeen := (mem_weakPrimVisited_iff ω o z j).mpr ⟨k, hkj, hz⟩
        have hLight := winner_open_of_contact hu hzSeen hzContact
        obtain ⟨l, hl, hAtU⟩ := (mem_weakPrimVisited_iff ω o u j).mp hWin.2.1
        have hkl : k ≤ l := by
          by_contra! hlt
          obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt))
          have huOld : u ∈ priorSites ω o k := by
            rw [hk']
            exact (mem_weakPrimVisited_iff ω o u k').mpr ⟨l, by omega, hAtU⟩
          exact hBoundary u huOld x (fun hOld =>
            hWin.2.2.1 (prior_subset_visited ω o hkj hOld)) hLight
        have hxD : x ∈ D := V_b_subset_domain ω o b
          ⟨j + 1, hx, fun a ha v hv => hBefore v
            ((mem_weakPrimVisited_iff ω o v n).mpr ⟨a, ha.trans hi, hv⟩)⟩
        exact (ih l (by omega) (by omega) hkl u hAtU).tail
          ⟨Or.inl ⟨hWin.1 hWin.2.1, hxD, j, hi.trans_lt hn, hu⟩, hLight⟩
  refine ⟨z, y, ?_, hPath n le_rfl hk y hAtY⟩
  rw [rad_sub_rev]
  linarith only [hyFar, hNear, hzNear, hrR, rad_triangle y z o.val]

private theorem radius_split (o : D) {b h r : ℝ} (m : ℕ) (hr : 0 < r)
    (hrR : 4 * (R : ℝ) ≤ r) :
    (weakExitLaw R D).real {ω | r ≤ (preContactRadius ω o b : ℝ)} ≤
      (weakExitLaw R D).real {ω | r / 4 ≤ (preContactRadius ω o h : ℝ)} +
      ((weakExitLaw R D).real {ω | m < X_b ω o b} +
        (weakExitLaw R D).real {ω | testedClusterDiameter ω o m ((spreadPc d R : ℝ) + h) (r / 2)}) := by
  let μ := weakExitLaw R D
  let A := {ω : WeakExitWgt R D | r / 4 ≤ (preContactRadius ω o h : ℝ)}
  let B := {ω : WeakExitWgt R D | m < X_b ω o b}
  let C := {ω : WeakExitWgt R D | testedClusterDiameter ω o m ((spreadPc d R : ℝ) + h) (r / 2)}
  have hCover : {ω | r ≤ (preContactRadius ω o b : ℝ)} ⊆ A ∪ (B ∪ C) := by
    intro ω hω
    by_cases hA : ω ∈ A
    · exact Or.inl hA
    by_cases hB : ω ∈ B
    · exact Or.inr (Or.inl hB)
    exact Or.inr (Or.inr (diameter_of_radius_gap hr hrR hω (lt_of_not_ge hA) (le_of_not_gt hB)))
  calc
    _ ≤ μ.real (A ∪ (B ∪ C)) := measureReal_mono hCover
    _ ≤ μ.real A + μ.real (B ∪ C) := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl (measureReal_union_le _ _)

private theorem measurable_prefix_mem (o : D) (b : ℝ) (z : Site d) :
    Measurable (fun ω : WeakExitWgt R D => z ∈ V_b ω o b) :=
  .exists fun n => ((measurable_weakPrimAt o n).eq_const (some z)).and
    (.forall fun i => measurable_const.imp (.forall fun x =>
      ((measurable_weakPrimAt o i).eq_const (some x)).imp (measurable_contact b x).not))

private theorem measurableSet_radius (o : D) (b r : ℝ) :
    MeasurableSet {ω : WeakExitWgt R D | r ≤ (preContactRadius ω o b : ℝ)} := by
  have hFinset : Measurable (fun ω : WeakExitWgt R D => D.filter fun z => z ∈ V_b ω o b) :=
    measurable_finset_iff.mpr fun z => by
      simp only [Finset.mem_filter]
      exact measurable_const.and (measurable_prefix_mem o b z)
  exact measurableSet_le measurable_const
    ((measurable_of_countable (fun P : Finset (Site d) =>
      ((P.sup fun z => rad (z - o.val) : ℕ) : ℝ))).comp hFinset)

private theorem measurable_mass (o : D) (b : ℝ) :
    Measurable (fun ω : WeakExitWgt R D => (X_b ω o b : ℝ)) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_X_b o b)

private theorem integrable_mass_pow (o : D) (b : ℝ) (j : ℕ) :
    Integrable (fun ω => (X_b ω o b : ℝ) ^ j) (weakExitLaw R D) := by
  refine (integrable_const ((D.card : ℝ) ^ j)).mono_nonneg
    ((measurable_mass o b).pow_const j).aestronglyMeasurable
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun ω => ?_)
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) _
  simpa only [X_b, Set.ncard_coe_finset] using
    Set.ncard_le_ncard (V_b_subset_domain ω o b) D.finite_toSet

/-- Markov's inequality on the volume rescaled by `b²`, at lines 1758–1759 and 1768–1769. -/
private theorem scaled_mass_tail (o : D) {b a M : ℝ} (hb : 0 < b) (ha : 0 < a)
    (j : ℕ) (hMoment : preContactMoment R o b j ≤ M * b ^ (-(j : ℝ) * 2)) :
    (weakExitLaw R D).real {ω | a ≤ b ^ (2 : ℕ) * (X_b ω o b : ℝ)} ≤ M / a ^ j := by
  let μ := weakExitLaw R D
  let Y (ω : WeakExitWgt R D) := (b ^ (2 : ℕ) * (X_b ω o b : ℝ)) ^ j
  have hY : Integrable Y μ := by
    simpa only [Y, mul_pow] using (integrable_mass_pow o b j).const_mul ((b ^ (2 : ℕ)) ^ j)
  have hScale : b ^ (-(j : ℝ) * 2) = ((b ^ (2 : ℕ)) ^ j)⁻¹ := by
    rw [show -(j : ℝ) * 2 = -((2 * j : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hb.le, Real.rpow_natCast, pow_mul]
  have hBound : (∫ ω, Y ω ∂μ) ≤ M := by
    simp only [Y, mul_pow, integral_const_mul]
    calc
      _ ≤ (b ^ (2 : ℕ)) ^ j * (M * b ^ (-(j : ℝ) * 2)) :=
        mul_le_mul_of_nonneg_left hMoment (by positivity)
      _ = M := by rw [hScale]; field_simp
  calc
    _ ≤ μ.real {ω | a ^ j ≤ Y ω} := measureReal_mono (fun _ h =>
      pow_le_pow_left₀ ha.le h j)
    _ ≤ M / a ^ j := (le_div_iff₀ (pow_pos ha _)).mpr (by
      rw [mul_comm]
      exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by dsimp [Y]; positivity)
        hY (a ^ j)).trans hBound)

/-- Restrict the distant-site sum to the finite domain before integrating its count.
The indicator is one everywhere at `r = 0`, so this also bounds the total mass. -/
private theorem distant_mass_cauchy_schwarz (o : D) (b r : ℝ) :
    (∑' z : {z : Site d // r ≤ (rad (z - o.val) : ℝ)}, f_b R o b z.val) ≤
      Real.sqrt (preContactMoment R o b 2) *
        Real.sqrt ((weakExitLaw R D).real {ω | r ≤ (preContactRadius ω o b : ℝ)}) := by
  let μ := weakExitLaw R D
  let A : Set (Site d) := {z | r ≤ (rad (z - o.val) : ℝ)}
  let F := D.filter fun z => z ∈ A
  let E : Set (WeakExitWgt R D) := {ω | r ≤ (preContactRadius ω o b : ℝ)}
  let V (z : Site d) : Set (WeakExitWgt R D) := {ω | z ∈ V_b ω o b}
  let X (ω : WeakExitWgt R D) : ℝ := X_b ω o b
  let J := E.indicator (fun _ => (1 : ℝ))
  have hE : MeasurableSet E := measurableSet_radius o b r
  have hV (z : Site d) : MeasurableSet (V z) := (measurable_prefix_mem o b z).setOf
  have hCount (ω : WeakExitWgt R D) : (eventCount F V ω : ℝ) ≤ E.indicator X ω := by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact Nat.cast_le.mpr (by
        rw [eventCount, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun z hz => (Finset.mem_filter.mp hz).2)
          (D.finite_toSet.subset (V_b_subset_domain ω o b)))
    · have hEmpty : F.filter (fun z => ω ∈ V z) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzF, hzV⟩ := Finset.mem_filter.mp hz
        exact hω (((Finset.mem_filter.mp hzF).2 : z ∈ A).trans (radius_le_of_mem_prefix hzV))
      simp [eventCount, hEmpty, Set.indicator_of_notMem hω]
  have hX : Integrable X μ := by simpa only [X, pow_one] using integrable_mass_pow o b 1
  have hJ : Integrable J μ := (integrable_const _).indicator hE
  have hProd : (fun ω => X ω * J ω) = E.indicator X := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [J, hω]
  have hJSq : (fun ω => J ω ^ (2 : ℕ)) = J := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [J, hω]
  have hX₂ : MemLp X (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).2 (integrable_mass_pow o b 2)
  have hJ₂ : MemLp J (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    apply (memLp_two_iff_integrable_sq hJ.aestronglyMeasurable).2
    rwa [hJSq]
  have hConj : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (f := X) (g := J) hConj
    (ae_of_all μ fun ω => Nat.cast_nonneg (X_b ω o b))
    (ae_of_all μ fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hX₂ hJ₂
  change (∑' z : A, f_b R o b z.val) ≤ _
  calc
    _ = ∑ z ∈ F, A.indicator (f_b R o b) z := by
      rw [tsum_subtype A]
      refine tsum_eq_sum fun z hz => ?_
      by_cases hzA : z ∈ A
      · exact (Set.indicator_of_mem hzA _).trans
          (prefix_off_domain o b (fun hzD => hz (Finset.mem_filter.mpr ⟨hzD, hzA⟩)))
      · exact Set.indicator_of_notMem hzA _
    _ = ∫ ω, (eventCount F V ω : ℝ) ∂μ := by
      rw [integral_filter_card F V (fun z _ => hV z)]
      exact Finset.sum_congr rfl fun z hz => Set.indicator_of_mem (Finset.mem_filter.mp hz).2 _
    _ ≤ ∫ ω, E.indicator X ω ∂μ :=
      integral_mono (integrable_filter_card F V (fun z _ => hV z)) (hX.indicator hE) hCount
    _ ≤ _ := by
      have hJIntegral : (∫ ω, J ω ∂μ) = μ.real E := integral_indicator_one hE
      change (∫ ω, E.indicator X ω ∂μ) ≤ Real.sqrt (∫ ω, X ω ^ (2 : ℕ) ∂μ) * Real.sqrt (μ.real E)
      simpa only [hProd, ← Real.sqrt_eq_rpow, Real.rpow_two, hJSq, hJIntegral] using hCS

private theorem prefix_length_bounds {b u : ℝ} (hb : 0 < b) (hbOne : b ≤ 1) (hu : 1 ≤ u) :
    let m := ⌈Real.sqrt u / b ^ (2 : ℕ)⌉₊
    1 ≤ m ∧ Real.sqrt u ≤ b ^ (2 : ℕ) * (m : ℝ) ∧
      b ^ (2 : ℕ) * (m : ℝ) ≤ 2 * Real.sqrt u := by
  let m := ⌈Real.sqrt u / b ^ (2 : ℕ)⌉₊
  have ht : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu
  have hbSq := pow_pos hb 2
  have hLower : Real.sqrt u ≤ b ^ (2 : ℕ) * (m : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hbSq).mp (Nat.le_ceil _)
  have hUpper : b ^ (2 : ℕ) * (m : ℝ) ≤ Real.sqrt u + b ^ (2 : ℕ) := by
    have hCeil := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt u / b ^ (2 : ℕ))
    calc
      _ ≤ b ^ (2 : ℕ) * (Real.sqrt u / b ^ (2 : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left hCeil.le hbSq.le
      _ = _ := by field_simp
  refine ⟨?_, hLower, hUpper.trans ?_⟩
  · by_contra! hm
    have hZero : m = 0 := by omega
    rw [hZero, Nat.cast_zero, mul_zero] at hLower
    linarith only [hLower, ht]
  · linarith only [ht, pow_le_one₀ (n := 2) hb.le hbOne]

private theorem diameter_prefactor_le {b r u : ℝ} {m : ℕ} (hb : 0 < b) (hr : 0 < r)
    (huDef : u = r * Real.sqrt b) (hu : 1 ≤ u) (hm : b ^ (2 : ℕ) * (m : ℝ) ≤ 2 * Real.sqrt u) :
    (Real.sqrt m + b * (m : ℝ)) * (r / 2) ^ (-2 : ℤ) ≤ 20 := by
  have hSqrt : b * Real.sqrt m = Real.sqrt (b ^ (2 : ℕ) * (m : ℝ)) := by
    rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq_eq_abs, abs_of_pos hb]
  have hSqrtBound : b * Real.sqrt m ≤ 1 + b ^ (2 : ℕ) * (m : ℝ) := by
    rw [hSqrt]
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [sq_nonneg (b ^ (2 : ℕ) * (m : ℝ)),
      show 0 ≤ b ^ (2 : ℕ) * (m : ℝ) by positivity]
  have ht : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu
  have htU := Real.sqrt_le_self_iff.mpr (Or.inr hu)
  have hUU : u ≤ u ^ (2 : ℕ) := by nlinarith only [sq_nonneg (u - 1), hu]
  have hSq : (r / 2) ^ (2 : ℕ) * b = u ^ (2 : ℕ) / 4 := by
    rw [huDef, mul_pow, Real.sq_sqrt hb.le]
    ring
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (r / 2) ^ (2 : ℕ))).mpr
  apply (mul_le_mul_iff_right₀ hb).mp
  calc
    _ = b * Real.sqrt m + b ^ (2 : ℕ) * (m : ℝ) := by ring
    _ ≤ 5 * Real.sqrt u := by linarith only [hSqrtBound, hm, ht]
    _ ≤ 5 * u ^ (2 : ℕ) := mul_le_mul_of_nonneg_left (htU.trans hUU) (by norm_num)
    _ = 20 * ((r / 2) ^ (2 : ℕ) * b) := by rw [hSq]; ring
    _ = _ := by ring

private theorem cutoff_level_le_one {armMax c_cube absorbCoeff : ℝ}
    (cut : Cutoffs d R armMax c_cube absorbCoeff) {b : ℝ} (hb : b ≤ cut.b_star) : b ≤ 1 := by
  have hbMax := hb.trans (cut.ordered.2.1.trans cut.ordered.2.2)
  have hPc : 0 ≤ (spreadPc d R : ℝ) := (spreadPc d R).property.1
  linarith only [hbMax, hPc, cut.b_max_bounds.2.2]

/-- The subcritical diameter bound and tilt at `p_c + 64b`, lines 1749–1756. -/
private theorem tested_diameter_tail (tests : paperLemClusterTests) (mf : MeanField d R)
    {armMax c_cube absorbCoeff : ℝ} (cut : Cutoffs d R armMax c_cube absorbCoeff) (k : ℕ) :
    ∃ U : ℝ, 1 ≤ U ∧ 4 * (R : ℝ) ≤ U ∧ 4 ≤ U ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (D : Finset (Site d)) (o : D) (b r : ℝ),
        0 < b → 64 * b ≤ cut.b_star → 0 ≤ r → U ≤ r * Real.sqrt b →
        let u := r * Real.sqrt b
        let m := ⌈Real.sqrt u / b ^ (2 : ℕ)⌉₊
        (weakExitLaw R D).real {ω | testedClusterDiameter ω o m
          ((spreadPc d R : ℝ) + 64 * b) (r / 2)} ≤ K / u ^ k := by
  let pc : ℝ := spreadPc d R
  have hBMax := cut.b_max_bounds.1
  have hPc : 0 < pc := lt_trans (by positivity) cut.b_max_bounds.2.1
  obtain ⟨⟨c, hc, C, hC, hSub⟩, hTilt⟩ := tests d R mf
  obtain ⟨T, hT, hTiltBound⟩ := hTilt (pc / 2) (pc + cut.b_max) (by positivity)
    (by linarith only [hPc, hBMax]) (by linarith only [cut.b_max_bounds.2.2, hBMax])
  let A := 2 * T * (65 : ℝ) ^ (2 : ℕ)
  let U := 1 + 4 * (R : ℝ) + 4 + (8 * A / c) ^ (2 : ℕ)
  have hU₁ : 1 ≤ U := by dsimp [U]; linarith only [Nat.cast_nonneg (α := ℝ) R, sq_nonneg (8 * A / c)]
  have hUR : 4 * (R : ℝ) ≤ U := by dsimp [U]; linarith only [sq_nonneg (8 * A / c)]
  have hU₄ : 4 ≤ U := by dsimp [U]; linarith only [Nat.cast_nonneg (α := ℝ) R, sq_nonneg (8 * A / c)]
  obtain ⟨K, hK, hExp⟩ := stretchedExp_le_rpow (c := c / 8) (a := 1) (p := (k : ℝ))
    (by positivity) zero_lt_one
  refine ⟨U, hU₁, hUR, hU₄, Real.sqrt (20 * C) * K, by positivity, ?_⟩
  intro D o b r hb hbStar hr hu
  let u := r * Real.sqrt b
  let m := ⌈Real.sqrt u / b ^ (2 : ℕ)⌉₊
  have hStarMax := cut.ordered.2.1.trans cut.ordered.2.2
  have hbMax := hbStar.trans hStarMax
  have hbPc : b ≤ pc / 2 := by linarith only [hb, hbMax, cut.b_max_bounds.2.1]
  have hbOne := cutoff_level_le_one cut (by linarith only [hb, hbStar] : b ≤ cut.b_star)
  have hSqrtb : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt hbOne
  have huR : u ≤ r := mul_le_of_le_one_right hr hSqrtb
  have hu₁ : 1 ≤ u := hU₁.trans hu
  have hrPos : 0 < r := zero_lt_one.trans_le (hu₁.trans huR)
  have hs : 2 ≤ r / 2 := by linarith only [hU₄.trans (hu.trans huR)]
  obtain ⟨hm, _, hmUpper⟩ := prefix_length_bounds hb hbOne hu₁
  have hPref := diameter_prefactor_le hb hrPos (rfl : u = r * Real.sqrt b) hu₁ hmUpper
  let μ := weakExitLaw R D
  let E (q : ℝ) := {ω : WeakExitWgt R D | testedClusterDiameter ω o m q (r / 2)}
  have hSubBound : μ.real (E (pc - b)) ≤ (20 * C) * Real.exp (-(c / 2 * u)) := by
    calc
      _ ≤ C * (Real.sqrt m + b * (m : ℝ)) * (r / 2) ^ (-2 : ℤ) *
          Real.exp (-c * (r / 2) * Real.sqrt b) :=
        (hSub D o m hm b hb.le hbPc).2 (r / 2) hs
      _ = C * ((Real.sqrt m + b * (m : ℝ)) * (r / 2) ^ (-2 : ℤ)) *
          Real.exp (-(c / 2 * u)) := by
        rw [show -c * (r / 2) * Real.sqrt b = -(c / 2 * u) by dsimp [u]; ring]
        rw [mul_assoc C]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hPref hC.le).trans_eq (mul_comm C 20)) (Real.exp_pos _).le
  have hTiltExp : T * (m : ℝ) * (pc + 64 * b - (pc - b)) ^ (2 : ℕ) ≤ A * Real.sqrt u := by
    calc
      _ = (T * (65 : ℝ) ^ (2 : ℕ)) * (b ^ (2 : ℕ) * (m : ℝ)) := by ring
      _ ≤ (T * (65 : ℝ) ^ (2 : ℕ)) * (2 * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left hmUpper (by positivity)
      _ = _ := by dsimp [A]; ring
  have hTiltProb := hTiltBound D o m hm (pc - b) (pc + 64 * b) (r / 2)
    (by linarith only [hbPc]) (by linarith only [hb]) (add_le_add le_rfl hbMax) hs
  have hSqrtLarge : 8 * A / c ≤ Real.sqrt u := Real.le_sqrt_of_sq_le (by
    dsimp only [U] at hu
    linarith only [hu, Nat.cast_nonneg (α := ℝ) R])
  have hLinear : A * Real.sqrt u - c / 4 * u ≤ -(c / 8 * u) := by
    have hMul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hSqrtLarge) (Real.sqrt_nonneg u)
    have hSq := congrArg (fun x : ℝ => x * c) (Real.sq_sqrt (zero_le_one.trans hu₁))
    nlinarith only [hMul, hSq]
  have hSqrtExp : Real.sqrt (Real.exp (-(c / 2 * u))) = Real.exp (-(c / 4 * u)) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hDecay : Real.exp (-(c / 8 * u)) ≤ K / u ^ k := by
    simpa only [Real.rpow_one, Real.rpow_neg (zero_le_one.trans hu₁), Real.rpow_natCast,
      div_eq_mul_inv] using hExp u hu₁
  change μ.real (E (pc + 64 * b)) ≤ _
  calc
    _ ≤ _ := hTiltProb
    _ ≤ Real.exp (A * Real.sqrt u) * Real.sqrt (20 * C * Real.exp (-(c / 2 * u))) :=
      mul_le_mul (Real.exp_le_exp.mpr hTiltExp) (Real.sqrt_le_sqrt hSubBound)
        (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.sqrt (20 * C) * Real.exp (A * Real.sqrt u - c / 4 * u) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 20 * C), hSqrtExp, mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.sqrt (20 * C) * Real.exp (-(c / 8 * u)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hLinear) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (20 * C) * (K / u ^ k) :=
      mul_le_mul_of_nonneg_left hDecay (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_div_assoc]

/-- Iterate `(b,r) ↦ (64b,r/4)` until the terminal scale, as in lines 1760–1770. -/
private theorem radius_tail (tests : paperLemClusterTests) (mf : MeanField d R)
    {armMax c_cube absorbCoeff : ℝ} (cut : Cutoffs d R armMax c_cube absorbCoeff)
    (moments : isVolumeExponent d R cut.b_star 2) {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Finset (Site d)) (o : D) (b r : ℝ),
      0 < b → b ≤ cut.b_star → 0 ≤ r →
      (weakExitLaw R D).real {ω | r ≤ (preContactRadius ω o b : ℝ)} ≤
        C * (1 + r * Real.sqrt b) ^ (-H) := by
  let k := ⌈H⌉₊
  have hk : 1 ≤ k := Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr hH)
  obtain ⟨M, hM, hMoment⟩ := moments k hk
  obtain ⟨N, hN, hMoment₂⟩ := moments (2 * k) (by omega)
  obtain ⟨U, hU, hUR, _, T, hT, hTest⟩ := tested_diameter_tail tests mf cut k
  let s := cut.b_star / 64
  have hs : 0 < s := div_pos cut.ordered.1 (by norm_num)
  let scale := (1 + (R : ℝ)) / s ^ (2 : ℕ)
  have hScale : 0 < scale := by dsimp [scale]; positivity
  let base := M * scale ^ k
  let step := N + T
  let K := base + 2 * step
  let C := K * (2 : ℝ) ^ k + (1 + U) ^ k
  have hBase : 0 < base := by dsimp [base]; positivity
  have hStep : 0 < step := add_pos hN hT
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by
    have := zero_lt_one.trans_le hU
    dsimp [C]
    positivity
  have hSqrtb {b : ℝ} (hbStar : b ≤ cut.b_star) : Real.sqrt b ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (cutoff_level_le_one cut hbStar)
  refine ⟨C, hC, fun D o b r hb hbStar hr => ?_⟩
  let μ := weakExitLaw R D
  let P (b r : ℝ) := μ.real {ω | r ≤ (preContactRadius ω o b : ℝ)}
  have hTerminal (b r : ℝ) (hb : 0 < b) (hbStar : b ≤ cut.b_star) (hbs : s ≤ b)
      (hr : 0 ≤ r) (hu : U ≤ r * Real.sqrt b) : P b r ≤ K / (r * Real.sqrt b) ^ k := by
    let u := r * Real.sqrt b
    have huPos : 0 < u := zero_lt_one.trans_le (hU.trans hu)
    have hBound : (R : ℝ) ≤ scale * b ^ (2 : ℕ) := by
      calc
        _ ≤ 1 + (R : ℝ) := by linarith
        _ = scale * s ^ (2 : ℕ) := by dsimp [scale]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hbs _) hScale.le
    have hCover : {ω : WeakExitWgt R D | r ≤ (preContactRadius ω o b : ℝ)} ⊆
        {ω | u / scale ≤ b ^ (2 : ℕ) * (X_b ω o b : ℝ)} := by
      intro ω hω
      have hRadius : (preContactRadius ω o b : ℝ) ≤ (R : ℝ) * (X_b ω o b : ℝ) := by
        exact_mod_cast radius_le_mul_mass ω o b
      change u / scale ≤ b ^ (2 : ℕ) * (X_b ω o b : ℝ)
      apply (div_le_iff₀ hScale).mpr
      calc
        u ≤ r := mul_le_of_le_one_right hr (hSqrtb hbStar)
        _ ≤ (R : ℝ) * (X_b ω o b : ℝ) := hω.trans hRadius
        _ ≤ (scale * b ^ (2 : ℕ)) * (X_b ω o b : ℝ) :=
          mul_le_mul_of_nonneg_right hBound (Nat.cast_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ μ.real {ω | u / scale ≤ b ^ (2 : ℕ) * (X_b ω o b : ℝ)} := measureReal_mono hCover
      _ ≤ M / (u / scale) ^ k :=
        scaled_mass_tail o hb (div_pos huPos hScale) k (hMoment D o b hb hbStar)
      _ = base / u ^ k := by rw [div_pow]; dsimp only [base]; field_simp
      _ ≤ K / u ^ k := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hAdvance (b r : ℝ) (hb : 0 < b) (hbStar : b ≤ cut.b_star) (hbNext : 64 * b ≤ cut.b_star)
      (hr : 0 ≤ r) (hu : U ≤ r * Real.sqrt b) :
      P b r ≤ P (64 * b) (r / 4) + step / (r * Real.sqrt b) ^ k := by
    let u := r * Real.sqrt b
    let m := ⌈Real.sqrt u / b ^ (2 : ℕ)⌉₊
    have hu₁ : 1 ≤ u := hU.trans hu
    have hrBound : u ≤ r := mul_le_of_le_one_right hr (hSqrtb hbStar)
    obtain ⟨_, hmLower, _⟩ := prefix_length_bounds hb (cutoff_level_le_one cut hbStar) hu₁
    have hMass : μ.real {ω | m < X_b ω o b} ≤ N / u ^ k := by
      calc
        _ ≤ μ.real {ω | Real.sqrt u ≤ b ^ (2 : ℕ) * (X_b ω o b : ℝ)} :=
          measureReal_mono fun ω hω => hmLower.trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (show m ≤ X_b ω o b from hω.le)) (by positivity))
        _ ≤ N / (Real.sqrt u) ^ (2 * k) := scaled_mass_tail o hb (by positivity) _
          (hMoment₂ D o b hb hbStar)
        _ = _ := by rw [pow_mul, Real.sq_sqrt (zero_le_one.trans hu₁)]
    exact (radius_split o (b := b) (h := 64 * b) m (zero_lt_one.trans_le (hu₁.trans hrBound))
      (hUR.trans (hu.trans hrBound))).trans
      (add_le_add le_rfl ((add_le_add hMass (hTest D o b r hb hbNext hr hu)).trans_eq
        (by dsimp only [step]; rw [add_div])))
  have hDouble (b r : ℝ) : (r / 4) * Real.sqrt (64 * b) = 2 * (r * Real.sqrt b) := by
    have hSqrt64 : Real.sqrt 64 = 8 := by
      rw [show (64 : ℝ) = 8 ^ (2 : ℕ) by norm_num, Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
    rw [Real.sqrt_mul (by norm_num) b, hSqrt64]
    ring
  have hTwo : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk
  have hIterate (n : ℕ) (b r : ℝ) (hb : 0 < b) (hbStar : b ≤ cut.b_star) (hr : 0 ≤ r)
      (hu : U ≤ r * Real.sqrt b) (hn : cut.b_star ≤ (64 : ℝ) ^ n * b) :
      P b r ≤ K / (r * Real.sqrt b) ^ k := by
    induction n generalizing b r with
    | zero =>
      have hbs : s ≤ b := (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
        (by simp only [pow_zero, one_mul] at hn; linarith only [hn, hb])
      exact hTerminal b r hb hbStar hbs hr hu
    | succ n ih =>
      by_cases hbNext : 64 * b ≤ cut.b_star
      · let u := r * Real.sqrt b
        have huPos : 0 < u := zero_lt_one.trans_le (hU.trans hu)
        have hNextU : U ≤ (r / 4) * Real.sqrt (64 * b) := by
          rw [hDouble]
          linarith only [hu, huPos]
        have hNext := ih (64 * b) (r / 4) (by positivity) hbNext (by positivity) hNextU
          (by simpa only [pow_succ, mul_assoc] using hn)
        rw [hDouble] at hNext
        have hHalf : K / (2 * u) ^ k ≤ (K / 2) / u ^ k := by
          rw [mul_pow, ← div_div]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hK.le (by norm_num) hTwo)
            (by positivity)
        calc
          _ ≤ P (64 * b) (r / 4) + step / u ^ k := hAdvance b r hb hbStar hbNext hr hu
          _ ≤ (K / 2) / u ^ k + step / u ^ k := add_le_add (hNext.trans hHalf) le_rfl
          _ = (K / 2 + step) / u ^ k := (add_div _ _ _).symm
          _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [K]; linarith only [hBase]) (by positivity)
      · have hbs : s ≤ b := (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr (by
          rw [mul_comm]
          exact le_of_not_ge hbNext)
        exact hTerminal b r hb hbStar hbs hr hu
  let u := r * Real.sqrt b
  have huZero : 0 ≤ u := mul_nonneg hr (Real.sqrt_nonneg _)
  have hTail : P b r ≤ C / (1 + u) ^ k := by
    apply (le_div_iff₀ (by positivity : 0 < (1 + u) ^ k)).mpr
    by_cases hu : U ≤ u
    · have hu₁ : 1 ≤ u := hU.trans hu
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (cut.b_star / b) (show (1 : ℝ) < 64 by norm_num)
      have hIter := hIterate n b r hb hbStar hr hu ((div_le_iff₀ hb).mp hn.le)
      have hScalePow : (1 + u) ^ k ≤ (2 * u) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hu₁]) _
      calc
        _ ≤ (K / u ^ k) * (1 + u) ^ k := mul_le_mul_of_nonneg_right hIter (by positivity)
        _ ≤ (K / u ^ k) * (2 * u) ^ k := mul_le_mul_of_nonneg_left hScalePow (by positivity)
        _ = K * (2 : ℝ) ^ k := by
          have huPow := pow_ne_zero k (ne_of_gt (zero_lt_one.trans_le hu₁))
          rw [mul_pow (2 : ℝ) u k, mul_left_comm (K / u ^ k), div_mul_cancel₀ _ huPow, mul_comm]
        _ ≤ C := by
          have := zero_lt_one.trans_le hU
          exact le_add_of_nonneg_right (by positivity)
    · calc
        _ ≤ 1 * (1 + u) ^ k := mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
        _ ≤ (1 + U) ^ k := by
          rw [one_mul]
          exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_of_not_ge hu)) _
        _ ≤ C := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ C / (1 + u) ^ k := hTail
    _ = C * (1 + u) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [huZero]) (neg_le_neg (Nat.le_ceil H))) hC.le

/-- Proposition 25. Lemma 24 already packages the percolation estimates used here. -/
theorem prefixRadius_of_inputs :
    paperLemPercolationInputs → paperLemClusterTests → paperPropPrefixRadius := by
  intro _ tests exactMoment d R mf armMax c_cube absorbCoeff cut H hH
  obtain ⟨h₀, hh₀, _, c_arm, _, _, _, hMoment₀⟩ := exactMoment d R mf cut.b_max cut.b_max_bounds
  have moments : isVolumeExponent d R cut.b_star 2 := isVolumeExponent_two_extend_cutoff hh₀ hMoment₀
  obtain ⟨C₁, hC₁, hRadius⟩ := radius_tail tests mf cut moments hH
  obtain ⟨C₂, hC₂, hRadius₂⟩ := radius_tail tests mf cut moments (H := 2 * H) (by positivity)
  obtain ⟨M, hM, hMoment⟩ := moments 2 (by norm_num)
  let C_H := C₁ + Real.sqrt M * Real.sqrt C₂
  refine ⟨C_H, by dsimp [C_H]; positivity, fun D o b r hb hbStar hr => ?_⟩
  let t := 1 + r * Real.sqrt b
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨(hRadius D o b r hb hbStar hr).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg ht.le _)), ?_⟩
  have hbPow : Real.sqrt (b ^ (-(2 : ℝ) * 2)) = b ^ (-2 : ℤ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le,
      show -(2 : ℝ) * 2 * (1 / 2) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have htPow : Real.sqrt (t ^ (-(2 * H))) = t ^ (-H) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  calc
    _ ≤ Real.sqrt (preContactMoment R o b 2) *
        Real.sqrt ((weakExitLaw R D).real {ω | r ≤ (preContactRadius ω o b : ℝ)}) :=
      distant_mass_cauchy_schwarz o b r
    _ ≤ Real.sqrt (M * b ^ (-(2 : ℝ) * 2)) * Real.sqrt (C₂ * t ^ (-(2 * H))) :=
      mul_le_mul (Real.sqrt_le_sqrt (by simpa only [Nat.cast_ofNat] using hMoment D o b hb hbStar))
        (Real.sqrt_le_sqrt (hRadius₂ D o b r hb hbStar hr)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = b ^ (-2 : ℤ) * ((Real.sqrt M * Real.sqrt C₂) * t ^ (-H)) := by
      rw [Real.sqrt_mul hM.le, Real.sqrt_mul hC₂.le, hbPow, htPow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) (Real.rpow_nonneg ht.le _))
      (zpow_nonneg hb.le _)

end MSF.Highdim

end
