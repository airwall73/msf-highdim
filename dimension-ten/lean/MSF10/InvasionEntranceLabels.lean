import MSF10.InvasionEntrance

/-! Conditional probabilities for the label of a selected entrance bond. -/

noncomputable section

namespace MSF10

open Filter Function MeasureTheory Set OneSided
open WP2 (Site)
open MSF.Highdim (SpreadBond SpreadWgt spreadAdj spreadCluster spreadLaw spreadOpened spreadWeight)
open scoped Classical ENNReal

open private invasion_cluster_reachable invasion_prefix_minimizer from MSF10.Invasion
open private nearestLabels nearestWeight_eq nearestCluster_eq nearestProb_eq ordinarySites_nearest
  prefix_eq_visited wp2_adj_iff from MSF10.FiniteSource
open private measurable_infiniteClusterSites from MSF10.InvasionDensity
open private mem_visited_iff from MSF10.InvasionEntrance
open private ordinaryPrimNext ordinaryPrimSites from MSF.Highdim.StatementsB
open private labelInfo measurableSet_labelInfo measurable_ordinaryPrimSites ordinaryPrimNext_congr ordinaryPrimSites_mono
  path_crosses spreadLaw_ae_injective spreadLaw_probability spreadLaw_real_inter spreadWeight_eq_label
  from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability
local instance : IsProbabilityMeasure (WP2.law dd) := by unfold WP2.law; infer_instance

/-- The site is visited while the entire invaded prefix still misses every infinite
cluster at level p. -/
def preContactVisit (p : ℝ) (u : Site dd) : Set (WP2.Wgt dd) :=
  {ω | ∃ n : ℕ, u ∈ WP2.visited ω univ 0 n ∧
    ∀ x ∈ WP2.visited ω univ 0 n, x ∉ infiniteClusterSites ω p}

private theorem preContactVisit_subset (p : ℝ) (u : Site dd) :
    preContactVisit p u ⊆ {ω | u ∈ WP2.invasion ω 0} := by
  rintro ω ⟨n, hu, _⟩
  obtain ⟨j, _, hj⟩ := mem_visited_iff.mp hu
  exact ⟨j, hj⟩

private theorem selected_above_before_contact {ω : WP2.Wgt dd} {n : ℕ} {p : ℝ}
    (hWeight : p < WP2.weight ω (WP2.primEdge ω univ 0 n).1 (WP2.primEdge ω univ 0 n).2) :
    ∀ x ∈ WP2.visited ω univ 0 n, x ∉ infiniteClusterSites ω p := by
  intro x hx hInf
  have hFin : (WP2.visited ω univ 0 n).Finite := by
    rw [← prefix_eq_visited]
    exact Finset.finite_toSet _
  obtain ⟨y, hy, hyOut⟩ := Set.not_subset.mp (fun h => hInf (hFin.subset h))
  obtain ⟨u, hu, v, hv, hOpen, _⟩ := path_crosses ((invasion_cluster_reachable ω p x y).mp hy) hx hyOut
  exact hWeight.not_ge (((invasion_prefix_minimizer ω n).2.2.2 u hu v hv hOpen.1).trans hOpen.2)

private def firstEndpointBefore (p : ℝ) (u z : Site dd) : Set (SpreadWgt dd 1) :=
  {ω | ∃ n : ℕ, u ∈ ordinaryPrimSites ω {0} n ∧ z ∉ ordinaryPrimSites ω {0} n ∧
    ∀ x ∈ ordinaryPrimSites ω {0} n, x ∉ infiniteClusterSites (nearestLabels ω) p}

private theorem firstEndpointBefore_measurable (p : ℝ) (u z : Site dd) :
    MeasurableSet (firstEndpointBefore p u z) := by
  unfold firstEndpointBefore
  have h (n : ℕ) (x : Site dd) : Measurable (fun ω : SpreadWgt dd 1 => x ∈ ordinaryPrimSites ω {0} n) :=
    measurable_finset_iff.mp (measurable_ordinaryPrimSites 0 n) x
  exact (Measurable.exists fun n => (h n u).and ((h n z).not.and
    (.forall fun x => (h n x).imp ((measurable_infiniteClusterSites p x).compl.mem.comp
      nearestLabels.measurable)))).setOf

private theorem firstEndpointBefore_stable {p : ℝ} {u z : Site dd} (ha : spreadAdj 1 u z)
    {ω η : SpreadWgt dd 1} (hEq : EqOn ω η ({⟨s(u, z), ha⟩}ᶜ : Set (SpreadBond dd 1)))
    (hClusters : infiniteClusterSites (nearestLabels ω) p = infiniteClusterSites (nearestLabels η) p)
    (h : ω ∈ firstEndpointBefore p u z) : η ∈ firstEndpointBefore p u z := by
  obtain ⟨n, hu, hz, hContact⟩ := h
  let t := Nat.find (show ∃ k, u ∈ ordinaryPrimSites ω {0} k from ⟨n, hu⟩)
  let W := (show ∃ k, u ∈ ordinaryPrimSites ω {0} k from ⟨n, hu⟩)
  have ht : t ≤ n := Nat.find_min' W hu
  have hSame (j : ℕ) (hj : j ≤ t) : ordinaryPrimSites ω {0} j = ordinaryPrimSites η {0} j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hPast := ih (Nat.le_of_succ_le hj)
      have hNoU : u ∉ ordinaryPrimSites ω {0} j := Nat.find_min W (Nat.lt_of_succ_le hj)
      have hNoZ : z ∉ ordinaryPrimSites ω {0} j := fun h =>
        hz (ordinaryPrimSites_mono ω {0} ((Nat.le_of_succ_le hj).trans ht) h)
      have hNext : ordinaryPrimNext ω (ordinaryPrimSites ω {0} j) =
          ordinaryPrimNext η (ordinaryPrimSites ω {0} j) := by
        refine ordinaryPrimNext_congr fun e he => ?_
        rw [spreadWeight_eq_label _ he.2.2, spreadWeight_eq_label _ he.2.2]
        refine congrArg Subtype.val (hEq fun hBond => ?_)
        have heq : s(e.1, e.2) = s(u, z) := congrArg Subtype.val (mem_singleton_iff.mp hBond)
        rcases Sym2.eq_iff.mp heq with ⟨hU, _⟩ | ⟨hZ, _⟩
        · exact hNoU (hU ▸ he.1)
        · exact hNoZ (hZ ▸ he.1)
      simp only [ordinaryPrimSites, ← hPast, hNext]
  refine ⟨t, hSame t le_rfl ▸ Nat.find_spec W, ?_, ?_⟩
  · rw [← hSame t le_rfl]
    exact fun hz' => hz (ordinaryPrimSites_mono ω {0} ht hz')
  · intro x hx
    rw [← hClusters]
    exact hContact x (ordinaryPrimSites_mono ω {0} ht ((hSame t le_rfl).symm ▸ hx))

private theorem infiniteClusterSites_stable_closed {p : ℝ} {e : SpreadBond dd 1}
    {ω η : SpreadWgt dd 1} (hEq : EqOn ω η ({e}ᶜ : Set (SpreadBond dd 1)))
    (hω : p < (ω e : ℝ)) (hη : p < (η e : ℝ)) :
    infiniteClusterSites (nearestLabels ω) p = infiniteClusterSites (nearestLabels η) p := by
  have hOpen (a b : Site dd) : spreadOpened ω p a b ↔ spreadOpened η p a b := by
    unfold spreadOpened
    refine and_congr_right (fun ha => ?_)
    rw [spreadWeight_eq_label _ ha, spreadWeight_eq_label _ ha]
    by_cases h : (⟨s(a, b), ha⟩ : SpreadBond dd 1) = e
    · rw [h]
      exact iff_of_false hω.not_ge hη.not_ge
    · rw [hEq (by simpa)]
  have hCluster (u : Site dd) : spreadCluster ω p u = spreadCluster η p u := by
    ext z
    exact ⟨fun h => h.mono (fun a b => (hOpen a b).mp) _ _,
      fun h => h.mono (fun a b => (hOpen a b).mpr) _ _⟩
  ext x
  simp only [infiniteClusterSites, mem_ofPred_eq, nearestCluster_eq, hCluster]

private theorem prob_label_interval (e : SpreadBond dd 1) (U : Set unitInterval)
    (hU : MeasurableSet U) :
    (spreadLaw dd 1).real ((fun ω => ω e) ⁻¹' U) = (volume : Measure unitInterval).real U := by
  rw [← map_measureReal_apply (measurable_pi_apply e) hU]
  unfold spreadLaw
  rw [Measure.infinitePi_map_eval]

/-- [PROVED] A selected oriented bond with label in (p, r] contributes at most
the relative interval length (r - p)/(1 - p) times the probability of visiting
its tail before contact with an infinite p-open cluster. -/
theorem invasion_selected_label_interval {p r : ℝ} (hp : 0 ≤ p) (hpr : p < r) (hr : r ≤ 1)
    {u z : Site dd} (hadj : WP2.adj u z) :
    WP2.prob {ω | (∃ n, WP2.primEdge ω univ 0 n = (u, z)) ∧
        p < WP2.weight ω u z ∧ WP2.weight ω u z ≤ r} ≤
      ((r - p) / (1 - p)) * WP2.prob (preContactVisit p u) := by
  let law := spreadLaw dd 1
  let a : unitInterval := ⟨p, hp, hpr.le.trans hr⟩
  let b : unitInterval := ⟨r, hp.trans hpr.le, hr⟩
  let ha := (wp2_adj_iff u z).mp hadj
  let e : SpreadBond dd 1 := ⟨s(u, z), ha⟩
  let reset (ω : SpreadWgt dd 1) := Function.update ω e 1
  let F := reset ⁻¹' firstEndpointBefore p u z
  have hReset (ω : SpreadWgt dd 1) (hω : p < (ω e : ℝ)) :
      ω ∈ F ↔ ω ∈ firstEndpointBefore p u z := by
    have hEq : EqOn ω (reset ω) ({e}ᶜ : Set (SpreadBond dd 1)) := by
      intro f hf
      exact (Function.update_of_ne (by simpa using hf) _ _).symm
    have hOne : p < (reset ω e : ℝ) := by
      change p < (Function.update ω e (1 : unitInterval) e : ℝ)
      rw [Function.update_self]
      change p < (1 : ℝ)
      exact hpr.trans_le hr
    have hSame := infiniteClusterSites_stable_closed hEq hω hOne
    exact ⟨firstEndpointBefore_stable ha hEq.symm hSame.symm, firstEndpointBefore_stable ha hEq hSame⟩
  have hInfo : MeasurableSet[labelInfo ({e}ᶜ : Set (SpreadBond dd 1))] F := by
    refine measurableSet_labelInfo ((measurable_update_left.comp measurable_id)
      (firstEndpointBefore_measurable p u z)) fun ω η hEq hω => ?_
    have hSame : reset ω = reset η := by
      funext f
      by_cases h : f = e
      · subst f
        simp only [reset, Function.update_self]
      · simpa only [reset, Function.update_of_ne h] using hEq (by simpa using h)
    change reset η ∈ firstEndpointBefore p u z
    rw [← hSame]
    exact hω
  have hProduct (U : Set unitInterval) (hU : MeasurableSet U) :
      law.real (F ∩ (fun ω => ω e) ⁻¹' U) = law.real F * (volume : Measure unitInterval).real U := by
    rw [← prob_label_interval e U hU]
    exact spreadLaw_real_inter disjoint_compl_left hInfo
      (measurableSet_labelInfo (measurable_pi_apply e hU) fun ω η he hω => by
        change η e ∈ U
        rw [← he (mem_singleton e)]
        exact hω)
  have hWidth : (volume : Measure unitInterval).real (Ioc a b) = r - p := by
    rw [Measure.real, unitInterval.volume_Ioc]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hpr.le)
  have hTail : (volume : Measure unitInterval).real (Ioi a) = 1 - p := by
    rw [Measure.real, unitInterval.volume_Ioi]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr a.property.2)
  have hCover : F ∩ (fun ω => ω e) ⁻¹' Ioi a ≤ᵐ[law] nearestLabels ⁻¹' preContactVisit p u := by
    filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hω h
    obtain ⟨n, hu, _, hT⟩ := (hReset ω h.2).mp h.1
    have hSites : (ordinaryPrimSites ω {0} n : Set (Site dd)) =
        WP2.visited (nearestLabels ω) univ 0 n := by
      rw [ordinarySites_nearest ω hω n, prefix_eq_visited]
    have hMem (x : Site dd) : x ∈ ordinaryPrimSites ω {0} n ↔
        x ∈ WP2.visited (nearestLabels ω) univ 0 n := Set.ext_iff.mp hSites x
    exact ⟨n, (hMem u).mp hu, fun x hx => hT x ((hMem x).mpr hx)⟩
  let A : Set (WP2.Wgt dd) := {ω | (∃ n, WP2.primEdge ω univ 0 n = (u, z)) ∧
    p < WP2.weight ω u z ∧ WP2.weight ω u z ≤ r}
  have hSubset : nearestLabels ⁻¹' A ≤ᵐ[law] F ∩ (fun ω => ω e) ⁻¹' Ioc a b := by
    filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hω h
    obtain ⟨⟨n, hn⟩, hLow, hHigh⟩ := h
    obtain ⟨hu, hz, _, _⟩ := invasion_prefix_minimizer (nearestLabels ω) n
    change (WP2.primEdge (nearestLabels ω) univ 0 n).1 ∈ WP2.visited (nearestLabels ω) univ 0 n at hu
    change (WP2.primEdge (nearestLabels ω) univ 0 n).2 ∉ WP2.visited (nearestLabels ω) univ 0 n at hz
    rw [hn] at hu hz
    have hSites : (ordinaryPrimSites ω {0} n : Set (Site dd)) =
        WP2.visited (nearestLabels ω) univ 0 n := by
      rw [ordinarySites_nearest ω hω n, prefix_eq_visited]
    have hMem (x : Site dd) : x ∈ ordinaryPrimSites ω {0} n ↔
        x ∈ WP2.visited (nearestLabels ω) univ 0 n := Set.ext_iff.mp hSites x
    have hBefore : ∀ x ∈ WP2.visited (nearestLabels ω) univ 0 n,
        x ∉ infiniteClusterSites (nearestLabels ω) p :=
      selected_above_before_contact (by rw [hn]; exact hLow)
    rw [nearestWeight_eq ω hadj, spreadWeight_eq_label ω ha] at hLow hHigh
    refine ⟨(hReset ω hLow).mpr ⟨n, (hMem u).mpr hu, fun h => hz ((hMem z).mp h),
      fun x hx => hBefore x ((hMem x).mp hx)⟩, hLow, hHigh⟩
  change WP2.prob A ≤ _
  have hBound : law.real F * (1 - p) ≤ WP2.prob (preContactVisit p u) := by
    rw [← hTail, ← hProduct _ measurableSet_Ioi, nearestProb_eq]
    exact ENNReal.toReal_mono (measure_ne_top law _) (measure_mono_ae hCover)
  have hDen : 0 < 1 - p := sub_pos.mpr (hpr.trans_le hr)
  calc
    _ = law.real (nearestLabels ⁻¹' A) := nearestProb_eq _
    _ ≤ law.real (F ∩ (fun ω => ω e) ⁻¹' Ioc a b) :=
      ENNReal.toReal_mono (measure_ne_top law _) (measure_mono_ae hSubset)
    _ = law.real F * (r - p) := by rw [hProduct _ measurableSet_Ioc, hWidth]
    _ = ((r - p) / (1 - p)) * (law.real F * (1 - p)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (div_nonneg (sub_nonneg.mpr hpr.le) hDen.le)

/-- [PROVED] The probability of a selected label in (pc, pc + h] has a linear
bound in h times the invasion probability at its tail. -/
theorem invasion_light_label {h : ℝ} (hh : 0 < h) (hTop : pc + h ≤ 1)
    {u z : Site dd} (hadj : WP2.adj u z) :
    WP2.prob {ω | (∃ n, WP2.primEdge ω univ 0 n = (u, z)) ∧
        pc < WP2.weight ω u z ∧ WP2.weight ω u z ≤ pc + h} ≤
      (h / (1 - pc)) * WP2.g dd u := by
  have hpc : 0 ≤ pc := (MSF.Highdim.spreadPc dd 1).property.1
  have hPr := invasion_selected_label_interval hpc (by linarith : pc < pc + h) hTop hadj
  rw [add_sub_cancel_left] at hPr
  exact hPr.trans (mul_le_mul_of_nonneg_left (measureReal_mono (preContactVisit_subset pc u))
    (div_nonneg hh.le (by linarith)))

end MSF10
