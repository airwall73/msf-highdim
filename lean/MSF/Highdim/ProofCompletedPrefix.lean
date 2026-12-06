import MSF.Highdim.ProofCompletedLaw
import MSF.Highdim.ProofCompletedLocation
import MSF.Highdim.ProofCorPrefixEnergy
import MSF.Highdim.ProofFlaggedCubes
import MSF.Highdim.ProofPrefixEnergy

/-! Energy and frontier thresholds at completion, Lemma 29 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox)
open scoped BigOperators Classical Topology

open private bondAcross completedInHalfCube completionLocationBounds completionSize
  completionThreshold firstOrdinarySites measurable_weakPrimAt measurable_X_b
  ordinaryPrimSites ordinaryWinner postContactSites preContactMoment prefixFrontier
  weakExitLaw_isProbabilityMeasure weakPrefixRetained weakPrefixSites from MSF.Highdim.StatementsB
open private completionStep_eq_some_iff goodCompletion ordinaryEligible ordinaryPrimNext_exists
  ordinaryPrimNext_minimizes ordinaryPrimSites_mono spreadLaw_probability
  from MSF.Highdim.ProofForestLower
open private eligible_endpoints_in_box measurable_weakLabels weakLabels weakLabels_map
  from MSF.Highdim.ProofPropUpper
open private coupled_prefix interior_weight from MSF.Highdim.ProofCompletedLocation
open private kernel_two_pos mem_weakPrimVisited_iff weakPrimEdge_minimizes
  from MSF.Highdim.ProofDyadicDensity
open private at_succ_iff at_time_unique measurable_contact measurable_visited mem_prefix_iff
  from MSF.Highdim.ProofExploration
open private before_contact_of_not_target from MSF.Highdim.ProofPrefixEnergy
open private scaled_mass_tail visit_index_lt_mass winner_open_of_contact
  from MSF.Highdim.ProofPrefixRadius
open private exists_point_cutoffs from MSF.Highdim.ProofPropPoint

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure

local instance completedPrefixOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

variable {d R : ℕ} {D : Finset (Site d)}

private def energyFailure (o : D) (N : ℕ) (h C : ℝ) : Set (WeakExitWgt R D) :=
  {ω | weakPrefixRetained ω o N ∧ C * (N : ℝ) < energy 2 (postContactSites ω o N h)}

private theorem measurableSet_energyFailure (o : D) (N : ℕ) (h C : ℝ) :
    MeasurableSet (energyFailure (R := R) o N h C) := by
  have hRetained : Measurable (fun ω : WeakExitWgt R D => weakPrefixRetained ω o N) :=
    .forall fun j => measurable_const.imp (.exists fun z : Site d =>
      measurable_const.and ((measurable_weakPrimAt o j).eq_const (some z)))
  have hSites : Measurable (fun ω : WeakExitWgt R D => postContactSites ω o N h) := by
    refine measurable_finset_iff.mpr fun z => ?_
    simp only [postContactSites, weakPrefixSites, Finset.mem_filter, C_b, mem_inter_iff]
    exact (measurable_finset_iff.mp (measurable_visited o (N - 1)) z).and
      ((measurable_contact h z).and measurable_const)
  exact (hRetained.and ((measurable_of_countable (fun S : Finset (Site d) =>
    C * (N : ℝ) < energy 2 S)).comp hSites)).setOf

private def preContactFailure (o : D) (t : ℕ) (b : ℝ) : Set (WeakExitWgt R D) :=
  {ω | t ≤ X_b ω o b}

private theorem measurableSet_preContactFailure (o : D) (t : ℕ) (b : ℝ) :
    MeasurableSet (preContactFailure (R := R) o t b) :=
  ((measurable_of_countable (fun k : ℕ => t ≤ k)).comp (measurable_X_b o b)).setOf

private theorem preContactFailure_le (o : D) {t : ℕ} {b M : ℝ}
    (hb : 0 < b) (hM : 0 < M) (hScale : 16 * M ≤ b ^ (2 : ℕ) * (t : ℝ))
    (hMoment : preContactMoment R o b 1 ≤ M * b ^ (-(1 : ℝ) * 2)) :
    (weakExitLaw R D).real (preContactFailure o t b) ≤ 1 / 16 := by
  calc
    _ ≤ (weakExitLaw R D).real {ω | 16 * M ≤ b ^ (2 : ℕ) * (X_b ω o b : ℝ)} :=
      measureReal_mono fun _ hω => hScale.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hω) (sq_nonneg b))
    _ ≤ M / (16 * M) ^ (1 : ℕ) := scaled_mass_tail o hb (by positivity) 1 (by simpa using hMoment)
    _ = 1 / 16 := by rw [pow_one]; field_simp

private theorem visit_mem_target_of_mass_le {ω : WeakExitWgt R D} {o : D} {b : ℝ}
    {j : ℕ} {z : Site d} (hAt : weakPrimAt ω o j = some z) (hMass : X_b ω o b ≤ j) :
    z ∈ S_b ω b := by
  by_contra hNot
  obtain ⟨i, hi, hAvoid⟩ := mem_prefix_iff.mp (before_contact_of_not_target hAt hNot)
  have hij := at_time_unique hi hAt
  subst i
  exact (visit_index_lt_mass hAt hAvoid).not_ge hMass

private theorem lateSites_subset_postContact {ω : SpreadWgt d R} {o : D} {t n N : ℕ} {h : ℝ}
    (ht : 0 < t) (hn : n < N)
    (hSites : ∀ j ≤ N, ordinaryPrimSites ω {o.val} j = weakPrimVisited (weakLabels D ω) o j)
    (hVisits : ∀ j ≤ N, ∃ z ∈ D, weakPrimAt (weakLabels D ω) o j = some z)
    (hMass : X_b (weakLabels D ω) o h < t) :
    ordinaryPrimSites ω {o.val} n \ firstOrdinarySites ω o.val t ⊆
      postContactSites (weakLabels D ω) o N h := by
  intro z hz
  obtain ⟨hzP, hzEarly⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨j, hj, hAt⟩ := (mem_weakPrimVisited_iff ..).mp (hSites n hn.le ▸ hzP)
  have htj : t ≤ j := by
    by_contra! hjt
    apply hzEarly
    rw [firstOrdinarySites, ite_eq_right ht.ne']
    apply ordinaryPrimSites_mono ω {o.val} (show j ≤ t - 1 by omega)
    rw [hSites j (hj.trans hn.le)]
    exact (mem_weakPrimVisited_iff ..).mpr ⟨j, le_rfl, hAt⟩
  obtain ⟨w, hwD, hw⟩ := hVisits j (hj.trans hn.le)
  refine Finset.mem_filter.mpr ⟨?_, visit_mem_target_of_mass_le hAt (hMass.le.trans htj), ?_⟩
  · rw [weakPrefixSites, ← hSites (N - 1) (Nat.sub_le ..)]
    exact ordinaryPrimSites_mono ω {o.val} (by omega) hzP
  · exact Option.some.inj (hw.symm.trans hAt) ▸ hwD

private theorem energy_two_mono {U V : Finset (Site d)} (hUV : U ⊆ V) :
    energy 2 U ≤ energy 2 V := by
  unfold energy
  calc
    _ ≤ ∑ x ∈ U, ∑ y ∈ V, k 2 (x - y) := Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hUV fun _ _ _ => (kernel_two_pos _).le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUV fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => (kernel_two_pos _).le

private theorem ordinaryWinner_le_of_preContactMass_lt {ω : SpreadWgt d R} {o : D} {j N r t : ℕ}
    {b : ℝ} (hD : D = finiteBox o.val r) (hNR : N * R ≤ r) (hj : j < N) (htj : t ≤ j + 1)
    (hSites : ordinaryPrimSites ω {o.val} j = weakPrimVisited (weakLabels D ω) o j)
    (hVisits : ∀ i ≤ N, ∃ z ∈ D, weakPrimAt (weakLabels D ω) o i = some z)
    (hMass : X_b (weakLabels D ω) o b < t) :
    (ordinaryWinner ω o.val j).2 ≤ (spreadPc d R : ℝ) + b := by
  obtain ⟨z, _, hz⟩ := hVisits (t - 1) (by omega)
  have hzSeen := (mem_weakPrimVisited_iff (weakLabels D ω) o z j).mpr ⟨t - 1, by omega, hz⟩
  have hTarget := visit_mem_target_of_mass_le (b := b) hz (by omega)
  obtain ⟨v, _, hv⟩ := hVisits (j + 1) hj
  obtain ⟨u, hEdge⟩ := at_succ_iff.mp hv
  have hWin := (weakPrimEdge_minimizes hEdge).1
  have hEligible : ordinaryEligible R (ordinaryPrimSites ω {o.val} j) (u, v) :=
    ⟨hSites.symm ▸ hWin.2.1, fun hv => hWin.2.2.1 (hSites ▸ hv), hWin.2.2.2⟩
  obtain ⟨e, he⟩ := ordinaryPrimNext_exists (ω := ω) ⟨(u, v), hEligible⟩
  obtain ⟨hu, hv⟩ := eligible_endpoints_in_box hj hEligible
  have hInside : finiteBox o.val (N * R) ⊆ D := by
    intro x hx
    rw [hD]
    exact (mem_finiteBox ..).mpr ((mem_finiteBox ..).mp hx |>.trans hNR)
  have hOpen := (winner_open_of_contact hEdge hzSeen hTarget).2
  rw [interior_weight (hInside hu) (hInside hv) hEligible.2.2] at hOpen
  simpa only [ordinaryWinner, he, Option.getD_some] using
    ((ordinaryPrimNext_minimizes he).2 (u, v) hEligible).trans hOpen

/-- A final frontier bond at a late vertex could only have been compared once that
vertex had been visited (lines 2591–2593). -/
private theorem lateFrontier_threshold_le {ω : SpreadWgt d R} {o : Site d} {t n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (hLabel : ∀ j < n, t ≤ j + 1 →
      (ordinaryWinner ω o j).2 ≤ (spreadPc d R : ℝ) + b)
    (e : SpreadBond d R)
    (he : bondAcross e (↑(ordinaryPrimSites ω {o} n \ firstOrdinarySites ω o t))
      (↑(ordinaryPrimSites ω {o} n))ᶜ) :
    (completionThreshold ω o n e : ℝ) ≤ (spreadPc d R : ℝ) + b := by
  obtain ⟨⟨x, hxe, hx⟩, y, hye, hy⟩ := he
  obtain ⟨hxP, hxEarly⟩ := Finset.mem_sdiff.mp hx
  have hFront : prefixFrontier e (ordinaryPrimSites ω {o} n) := ⟨⟨x, hxe, hxP⟩, y, hye, hy⟩
  have hPair := (Sym2.mem_and_mem_iff (show x ≠ y from fun h => hy (h ▸ hxP))).mp ⟨hxe, hye⟩
  have hThreshold := (completionThreshold_le_pc_add_iff (β := b) (b := 1) hFront
    (by simpa only [mul_one] using hb)).2
  simp only [mul_one] at hThreshold
  apply hThreshold
  rintro j hj ⟨⟨z, hze, hz⟩, _⟩
  rw [hPair, Sym2.mem_iff] at hze
  have hxj : x ∈ ordinaryPrimSites ω {o} j := by
    rcases hze with rfl | rfl
    · exact hz
    · exact (hy (ordinaryPrimSites_mono ω {o} hj.le hz)).elim
  apply hLabel j hj
  by_contra! hEarly
  apply hxEarly
  rw [firstOrdinarySites, ite_eq_right (by omega : t ≠ 0)]
  exact ordinaryPrimSites_mono ω {o} (by omega) hxj

/-- Choose the levels so that the three failure bounds are each at most `1/16`. -/
private theorem completedPrefix_scales {h₀ a η M C₁ : ℝ} (hh₀ : 0 < h₀) (ha : 0 < a)
    (haHalf : a < 1 / 2) (hη : 0 < η) (hM : 0 < M) (lambdaP : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      let N := (lambdaP + 1) * m
      let t := ⌊η * (m : ℝ)⌋₊
      let h := h₀ * (N : ℝ) ^ (-a)
      let b := β / Real.sqrt m
      0 < t ∧ 0 < h ∧ h ≤ h₀ ∧ 0 < b ∧ b ≤ h₀ ∧
        16 * M ≤ h ^ (2 : ℕ) * (t : ℝ) ∧ 16 * M ≤ b ^ (2 : ℕ) * (t : ℝ) ∧
        C₁ * (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 16 := by
  -- The factor of two accounts for flooring ηm before applying Markov's inequality.
  let β := Real.sqrt (32 * M / η)
  have hArg : 0 < 32 * M / η := by positivity
  have hβ : 0 < β := Real.sqrt_pos.2 hArg
  let K := h₀ ^ (2 : ℕ) * (η / (2 * ((lambdaP + 1 : ℕ) : ℝ)))
  have hK : 0 < K := by dsimp [K]; positivity
  have hGrow : Tendsto (fun n : ℕ => K * (n : ℝ) ^ (1 - 2 * a)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hK).2
      ((tendsto_rpow_atTop (by linarith only [haHalf] : 0 < 1 - 2 * a)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop (16 * M))
  obtain ⟨L, hL⟩ := exists_nat_ge (max 1 (max (2 / η) (max ((β / h₀) ^ (2 : ℕ)) (16 * C₁))))
  have hLone : 1 ≤ L := Nat.one_le_cast.mp ((le_max_left _ _).trans hL)
  refine ⟨β, hβ, max L N₀, hLone.trans (le_max_left ..), ?_⟩
  intro m hm N t h b
  have hLm := (le_max_left L N₀).trans hm
  have hmReal : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (hLone.trans hLm)
  have hmPos := zero_lt_one.trans_le hmReal
  have hmN : m ≤ N := by
    change m ≤ (lambdaP + 1) * m
    rw [Nat.add_mul, one_mul]
    exact Nat.le_add_left ..
  have hmNReal : (m : ℝ) ≤ N := Nat.cast_le.mpr hmN
  have hNReal : (1 : ℝ) ≤ N := hmReal.trans hmNReal
  have hNPos := zero_lt_one.trans_le hNReal
  obtain ⟨_, hmη, hmβ, hmC⟩ : (1 : ℝ) ≤ m ∧ 2 / η ≤ m ∧
      (β / h₀) ^ (2 : ℕ) ≤ m ∧ 16 * C₁ ≤ m := by
    simpa only [max_le_iff] using hL.trans (Nat.cast_le.mpr hLm : (L : ℝ) ≤ m)
  have hTwo : 2 ≤ η * (m : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hmη
  have hFloor : η / 2 * (m : ℝ) ≤ (t : ℝ) := by
    change _ ≤ (⌊η * (m : ℝ)⌋₊ : ℝ)
    linarith only [hTwo, Nat.sub_one_lt_floor (η * (m : ℝ))]
  have ht : 0 < t := Nat.cast_pos.mp ((by positivity : 0 < η / 2 * (m : ℝ)).trans_le hFloor)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨ht, hh, ?_, hb, ?_, ?_, ?_, ?_⟩
  · exact mul_le_of_le_one_right hh₀.le (Real.rpow_le_one_of_one_le_of_nonpos hNReal (by linarith))
  · exact (div_le_iff₀ (Real.sqrt_pos.2 hmPos)).2
      (by simpa only [mul_comm] using (div_le_iff₀ hh₀).1 (Real.le_sqrt_of_sq_le hmβ))
  · have hFactor : η / (2 * ((lambdaP + 1 : ℕ) : ℝ)) * (N : ℝ) = η / 2 * (m : ℝ) := by
      rw [show (N : ℝ) = ((lambdaP + 1 : ℕ) : ℝ) * (m : ℝ) from Nat.cast_mul ..]
      field_simp
    calc
      16 * M ≤ K * (N : ℝ) ^ (1 - 2 * a) := hN₀ N ((le_max_right L N₀).trans (hm.trans hmN))
      _ = h ^ (2 : ℕ) * (η / (2 * ((lambdaP + 1 : ℕ) : ℝ)) * (N : ℝ)) := by
        dsimp only [K, h]
        rw [sub_eq_add_neg, Real.rpow_add hNPos, Real.rpow_one, mul_pow,
          ← Real.rpow_natCast ((N : ℝ) ^ (-a)) 2, ← Real.rpow_mul hNPos.le]
        norm_num
        ring_nf
      _ ≤ h ^ (2 : ℕ) * (t : ℝ) := mul_le_mul_of_nonneg_left (hFactor.trans_le hFloor) (sq_nonneg h)
  · calc
      16 * M = b ^ (2 : ℕ) * (η / 2 * (m : ℝ)) := by
        dsimp only [b, β]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hArg.le]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hFloor (sq_nonneg b)
  · rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_iff₀ hNPos).2 (by linarith only [hmC, hmNReal])

private theorem completion_probability_of_prefix_tails (mf : MeanField d R) (o : Site d)
    {ℓ η β h C : ℝ} {m lambdaP : ℕ} (ht : 0 < ⌊η * (m : ℝ)⌋₊) (hβ : 0 < β)
    (hLocation : (3 / 4 : ℝ) ≤ (spreadLaw d R).real {ω | ∃ n,
      completedInHalfCube ω o ℓ m lambdaP n})
    (hTails : ∀ (D : Finset (Site d)) (oD : D),
      (weakExitLaw R D).real (energyFailure oD ((lambdaP + 1) * m) h C) ≤ 1 / 16 ∧
      (weakExitLaw R D).real (preContactFailure oD ⌊η * (m : ℝ)⌋₊ h) ≤ 1 / 16 ∧
      (weakExitLaw R D).real (preContactFailure oD ⌊η * (m : ℝ)⌋₊ (β / Real.sqrt m)) ≤ 1 / 16) :
    (1 / 2 : ℝ) ≤ (spreadLaw d R).real (goodCompletion o ℓ m lambdaP η (C * ((lambdaP : ℝ) + 1)) β) := by
  let N := (lambdaP + 1) * m
  let t := ⌊η * (m : ℝ)⌋₊
  let b := β / Real.sqrt m
  -- The auxiliary cube contains every bond compared through the first N visits.
  let r := 4 * R * (N + 1)
  let D := finiteBox o r
  let oD : D := ⟨o, (mem_finiteBox ..).mpr (by simp [box, rad])⟩
  let f := weakLabels (R := R) D
  let μ := spreadLaw d R
  let badEnergy := f ⁻¹' energyFailure oD N h C
  let badContactH := f ⁻¹' preContactFailure oD t h
  let badContactB := f ⁻¹' preContactFailure oD t b
  let location : Set (SpreadWgt d R) := {ω | ∃ n, completedInHalfCube ω o ℓ m lambdaP n}
  let good := goodCompletion (R := R) o ℓ m lambdaP η (C * ((lambdaP : ℝ) + 1)) β
  have hNR : N * R ≤ r := by
    calc
      N * R ≤ (N + 1) * R := Nat.mul_le_mul_right R (Nat.le_succ N)
      _ ≤ 4 * ((N + 1) * R) := by omega
      _ = r := by dsimp only [r]; ring
  have hPull (S : Set (WeakExitWgt R D)) (hS : MeasurableSet S) :
      μ.real (f ⁻¹' S) = (weakExitLaw R D).real S := by
    rw [← map_measureReal_apply (measurable_weakLabels D) hS, weakLabels_map]
  obtain ⟨hEnergy, hContactH, hContactB⟩ := hTails D oD
  have hEnergy' : μ.real badEnergy ≤ 1 / 16 := (hPull _ (measurableSet_energyFailure ..)).trans_le hEnergy
  have hContactH' : μ.real badContactH ≤ 1 / 16 :=
    (hPull _ (measurableSet_preContactFailure ..)).trans_le hContactH
  have hContactB' : μ.real badContactB ≤ 1 / 16 :=
    (hPull _ (measurableSet_preContactFailure ..)).trans_le hContactB
  have hCover : location ⊆ good ∪ (badEnergy ∪ (badContactH ∪ badContactB)) := by
    intro ω hω
    by_cases hωEnergy : ω ∈ badEnergy
    · exact Or.inr (Or.inl hωEnergy)
    by_cases hωContactH : ω ∈ badContactH
    · exact Or.inr (Or.inr (Or.inl hωContactH))
    by_cases hωContactB : ω ∈ badContactB
    · exact Or.inr (Or.inr (Or.inr hωContactB))
    obtain ⟨n, hn⟩ := hω
    have hnN : n < N := by
      have hBound := ((completionStep_eq_some_iff ..).mp hn.1).1.2.1
      exact (Nat.lt_of_succ_le hBound).trans_le (by simp [N, Nat.add_mul])
    obtain ⟨hSites, hVisits⟩ := coupled_prefix mf ω oD rfl hNR
    have hRetained : weakPrefixRetained (f ω) oD N := fun j hj => hVisits j hj.le
    have hEnergyLe : energy 2 (postContactSites (f ω) oD N h) ≤ C * (N : ℝ) :=
      le_of_not_gt fun hGt => hωEnergy ⟨hRetained, hGt⟩
    have hMassH : X_b (f ω) oD h < t := lt_of_not_ge hωContactH
    have hMassB : X_b (f ω) oD b < t := lt_of_not_ge hωContactB
    have hLate := lateSites_subset_postContact ht hnN hSites hVisits hMassH
    refine Or.inl ⟨n, hn, ?_, ?_⟩
    · calc
        _ ≤ energy 2 (postContactSites (f ω) oD N h) := energy_two_mono hLate
        _ ≤ C * (N : ℝ) := hEnergyLe
        _ = _ := by simp only [N, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
    · apply lateFrontier_threshold_le (b := b) (div_nonneg hβ.le (Real.sqrt_nonneg _))
      intro j hj htj
      have hjN := hj.trans hnN
      exact ordinaryWinner_le_of_preContactMass_lt (o := oD) (ω := ω) (b := b)
        rfl hNR hjN htj (hSites j hjN.le) hVisits hMassB
  have hProbability := (measureReal_mono (μ := μ) hCover).trans (measureReal_union_le _ _)
  have hBad := (measureReal_union_le (μ := μ) badEnergy _).trans
    (add_le_add hEnergy' ((measureReal_union_le badContactH badContactB).trans (add_le_add hContactH' hContactB')))
  change (1 / 2 : ℝ) ≤ μ.real good
  linarith only [hLocation, hProbability, hBad]

/-- Lemma 29. Lemma 7 and Proposition 22 give the moment and energy inputs,
and the location bound supplies the completed prefixes. -/
theorem completedPrefix_proved (inputs : paperLemPercolationInputs)
    (moments : paperPropExactMoment) : paperLemCompletedPrefix := by
  intro d R mf lambdaP ε _ hε hLocation
  obtain ⟨locRadius, hLocRadius, hLocation⟩ := hLocation
  have hd : (6 : ℝ) < d := by exact_mod_cast mf.dim_gt_six
  have hd₂ : 0 < (d : ℝ) - 2 := by linarith only [hd]
  obtain ⟨a, ha, haHalf⟩ := exists_between
    ((div_lt_iff₀ hd₂).2 (by linarith only [hd] : (2 : ℝ) < 1 / 2 * ((d : ℝ) - 2)))
  have haPos := (div_pos zero_lt_two hd₂).trans ha
  obtain ⟨armMax, ⟨cut⟩⟩ := exists_point_cutoffs (c_cube := 1) (A := 1)
    mf moments zero_lt_one zero_lt_one
  have hh₀ := cut.ordered.1.trans_le cut.ordered.2.1
  obtain ⟨C, hC, hEnergy⟩ := corPrefixEnergyAtCutoffs_of_inputs moments
    (prefixEnergy_of_inputs inputs flaggedCubes_proved) d R mf armMax 1 1 cut a ha haHalf
  obtain ⟨C₁, _, hEnergy⟩ := hEnergy 1 zero_lt_one
  obtain ⟨hBar, hhBar, _, _, _, _, _, hVolume⟩ := moments d R mf cut.b_max cut.b_max_bounds
  obtain ⟨M, hM, hMoment⟩ := (isVolumeExponent_two_extend_cutoff (h₀ := cut.h_0) hhBar hVolume) 1 le_rfl
  refine ⟨C * ((lambdaP : ℝ) + 1), by positivity, 1 / 2, by norm_num, ?_⟩
  intro η hη _
  obtain ⟨β, hβ, m₀, hm₀, hScales⟩ := completedPrefix_scales (C₁ := C₁) hh₀ haPos haHalf hη hM lambdaP
  let ℓ₀ := max locRadius (max 1 ((m₀ : ℝ) / ε))
  refine ⟨β, hβ, ℓ₀, hLocRadius.trans (le_max_left ..), ?_⟩
  intro ℓ hℓ o m
  obtain ⟨hLoc, hℓOne, hℓSize⟩ : locRadius ≤ ℓ ∧ 1 ≤ ℓ ∧ (m₀ : ℝ) / ε ≤ ℓ := by
    simpa only [ℓ₀, max_le_iff] using hℓ
  have hm : m₀ ≤ m := Nat.le_floor (calc
    (m₀ : ℝ) ≤ ε * ℓ := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hℓSize
    _ ≤ ε * ℓ ^ (4 : ℕ) := mul_le_mul_of_nonneg_left (le_self_pow₀ hℓOne (by decide)) hε.le)
  let N := (lambdaP + 1) * m
  let h := cut.h_0 * (N : ℝ) ^ (-a)
  have hN : 1 ≤ N := (hm₀.trans hm).trans (by simp [N, Nat.add_mul])
  obtain ⟨ht, hh, hhLe, hb, hbLe, hScaleH, hScaleB, hSmall⟩ := hScales m hm
  apply completion_probability_of_prefix_tails mf o (h := h) ht hβ (hLocation ℓ hLoc o)
  intro D oD
  refine ⟨?_, preContactFailure_le oD hh hM hScaleH (by simpa using hMoment D oD h hh hhLe),
    preContactFailure_le oD hb hM hScaleB (by simpa using hMoment D oD _ hb hbLe)⟩
  refine le_trans ?_ ((hEnergy D oD N hN).trans hSmall)
  exact measureReal_mono fun _ hω => ⟨hω.1, Or.inr hω.2⟩

/-- Use Lemma 28 to choose the location parameters for Lemma 29. -/
theorem completedPrefix_with_location (inputs : paperLemPercolationInputs)
    (moments : paperPropExactMoment) {d R : ℕ} (mf : MeanField d R) :
    ∃ (lambdaP : ℕ) (ε : ℝ), 1 ≤ lambdaP ∧ 0 < ε ∧ completionLocationBounds d R lambdaP ε ∧
      ∃ C_E : ℝ, 0 < C_E ∧ ∃ c_hist : ℝ, 0 < c_hist ∧
        ∀ η : ℝ, 0 < η → η < 1 / 4 → ∃ β : ℝ, 0 < β ∧ ∃ ℓ₀ : ℝ, 0 ≤ ℓ₀ ∧
          ∀ ℓ : ℝ, ℓ₀ ≤ ℓ → ∀ o : Site d,
            c_hist ≤ (spreadLaw d R).real (goodCompletion o ℓ (completionSize ε ℓ) lambdaP η C_E β) := by
  obtain ⟨lambdaP, hLambda, ε, hε, hLocation⟩ := completedLocation_proved inputs moments d R mf
  exact ⟨lambdaP, ε, hLambda, hε, hLocation,
    completedPrefix_proved inputs moments d R mf lambdaP ε hLambda hε hLocation⟩

end MSF.Highdim

end
