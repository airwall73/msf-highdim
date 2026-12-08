import MSF10.InvasionDensity

/-! Conditional critical-cluster estimates at the first invaded site. -/

noncomputable section

namespace MSF10

open Function MeasureTheory Set OneSided
open WP2 (Site)
open MSF.Highdim (SpreadBond SpreadWgt spreadAdj spreadCluster spreadLaw spreadOpened spreadWeight)
open scoped Classical ENNReal

open private invasion_cluster_reachable invasion_prefix_minimizer invasion_open_symm incidentBonds prefixSlice
  prefixSlice_info from MSF10.Invasion
open private nearestLabels nearestWeight_eq nearestCluster_eq nearestProb_eq ordinaryNext_nearest
  ordinarySites_nearest prefix_eq_visited regionCluster measurable_regionCluster from MSF10.FiniteSource
open private connection_eq_tau from MSF10.OdeBlock
open private ordinaryPrimNext ordinaryPrimSites from MSF.Highdim.StatementsB
open private connectedIn from MSF.Highdim.StatementsA
open private cubeBonds labelInfo labelInfo_le measurableSet_labelInfo measurable_ordinaryPrimNext
  measurable_spreadWeight ordinaryEligible ordinaryPrimNext_congr ordinaryPrimNext_minimizes ordinaryPrimSites_mono
  path_crosses spreadLaw_ae_injective spreadLaw_probability spreadLaw_real_inter spreadOpened_symm
  spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private opened_agree from MSF10.InvasionRepresentatives
open private nearestOpened_iff from MSF10.FiniteSource

attribute [local instance] spreadLaw_probability
local instance : IsProbabilityMeasure (WP2.law dd) := by unfold WP2.law; infer_instance
local instance {α : Type*} : MeasurableSpace (Option α) := ⊤

private def criticalEntrance (z : Site dd) : Set (WP2.Wgt dd) :=
  {ω | ∃ n : ℕ, WP2.primAt ω univ 0 n = z ∧
    ∀ j < n, WP2.primAt ω univ 0 j ∉ WP2.cluster ω pc univ z}

private theorem mem_visited_iff {ω : WP2.Wgt dd} {n : ℕ} {u : Site dd} :
    u ∈ WP2.visited ω univ 0 n ↔ ∃ j ≤ n, WP2.primAt ω univ 0 j = u := by
  rw [← prefix_eq_visited]
  simp only [prefixSites, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

private theorem entrance_succ_iff (ω : WP2.Wgt dd) (n : ℕ) :
    let e := WP2.primEdge ω univ 0 n
    (∀ j < n + 1, WP2.primAt ω univ 0 j ∉ WP2.cluster ω pc univ e.2) ↔
      pc < WP2.weight ω e.1 e.2 := by
  let e := WP2.primEdge ω univ 0 n
  let A := WP2.visited ω univ 0 n
  obtain ⟨hu, hz, hAdj, hMin⟩ := invasion_prefix_minimizer ω n
  constructor
  · intro h
    by_contra! hOpen
    obtain ⟨j, hj, hjAt⟩ := mem_visited_iff.mp hu
    have hBack : WP2.opened ω pc e.2 e.1 := invasion_open_symm ⟨hAdj, hOpen⟩
    exact h j (Nat.lt_succ_of_le hj) (hjAt.symm ▸
      (invasion_cluster_reachable ω pc e.2 e.1).mpr (Relation.ReflTransGen.single hBack))
  · intro h j hj hConn
    have hjA : WP2.primAt ω univ 0 j ∈ A :=
      mem_visited_iff.mpr ⟨j, Nat.le_of_lt_succ hj, rfl⟩
    have hPath := (invasion_cluster_reachable ω pc e.2 (WP2.primAt ω univ 0 j)).mp hConn
    obtain ⟨v, hv, u, hu', hBond, _⟩ := path_crosses (A := Aᶜ) hPath hz (by simpa using hjA)
    have hBack : WP2.opened ω pc u v := invasion_open_symm hBond
    have huA : u ∈ A := by simpa using hu'
    exact h.not_ge ((hMin _ huA _ hv hBack.1).trans hBack.2)

private def entranceSlice (z : Site dd) (idx : ℕ × Finset (Site dd)) : Set (SpreadWgt dd 1) :=
  {ω | ω ∈ prefixSlice 0 idx.1 idx.2 ∧ ∃ e : Site dd × Site dd,
    ordinaryPrimNext ω idx.2 = some e ∧ e.2 = z ∧ pc < spreadWeight ω e.1 e.2}

private theorem entranceSlice_info (z : Site dd) (idx : ℕ × Finset (Site dd)) :
    MeasurableSet[labelInfo (incidentBonds idx.2)] (entranceSlice z idx) := by
  have hWin : MeasurableSet {ω : SpreadWgt dd 1 | ∃ e : Site dd × Site dd,
      ordinaryPrimNext ω idx.2 = some e ∧ e.2 = z ∧ pc < spreadWeight ω e.1 e.2} := by
    refine (Measurable.exists fun e => (measurable_ordinaryPrimNext measurable_const).eq_const (some e)
      |>.and (measurable_const.and (measurable_const.lt (measurable_spreadWeight e.1 e.2)))).setOf
  apply (prefixSlice_info 0 idx.1 idx.2).inter
  refine measurableSet_labelInfo hWin fun ω η hEq ⟨e, he, hz, hGap⟩ => ?_
  have hWeights (uv : Site dd × Site dd) (h : ordinaryEligible 1 idx.2 uv) :
      spreadWeight ω uv.1 uv.2 = spreadWeight η uv.1 uv.2 := by
    rw [spreadWeight_eq_label _ h.2.2, spreadWeight_eq_label _ h.2.2]
    exact congrArg Subtype.val (hEq ⟨uv.1, h.1, Sym2.mem_mk_left _ _⟩)
  have heMin := (ordinaryPrimNext_minimizes he).1
  exact ⟨e, (ordinaryPrimNext_congr hWeights).symm.trans he, hz, hWeights e heMin ▸ hGap⟩

private theorem entranceSlice_disjoint (z : Site dd) :
    Pairwise (Disjoint on entranceSlice z) := by
  intro i j hne
  refine disjoint_left.mpr fun ω hi hj => ?_
  have hEnter {k : ℕ × Finset (Site dd)} (h : ω ∈ entranceSlice z k) :
      z ∉ ordinaryPrimSites ω {0} k.1 ∧ z ∈ ordinaryPrimSites ω {0} (k.1 + 1) := by
    obtain ⟨hP, e, he, hz, _⟩ := h
    change ordinaryPrimSites ω {0} k.1 = k.2 at hP
    refine ⟨hP.symm ▸ (hz ▸ (ordinaryPrimNext_minimizes he).1.2.1), ?_⟩
    rw [ordinaryPrimSites, hP, he]
    exact Finset.mem_insert.mpr (Or.inl hz.symm)
  have hLt {a b : ℕ × Finset (Site dd)} (ha : ω ∈ entranceSlice z a)
      (hb : ω ∈ entranceSlice z b) : ¬ a.1 < b.1 :=
    fun h => (hEnter hb).1 (ordinaryPrimSites_mono ω {0} h (hEnter ha).2)
  have hn : i.1 = j.1 := le_antisymm (le_of_not_gt (hLt hj hi)) (le_of_not_gt (hLt hi hj))
  have hiP : ordinaryPrimSites ω {0} i.1 = i.2 := hi.1
  have hjP : ordinaryPrimSites ω {0} j.1 = j.2 := hj.1
  exact hne (Prod.ext hn (hiP.symm.trans (hn ▸ hjP)))

private theorem entranceSlices_ae (z : Site dd) (hz : z ≠ 0) :
    nearestLabels ⁻¹' criticalEntrance z =ᵐ[spreadLaw dd 1] ⋃ idx, entranceSlice z idx := by
  filter_upwards [spreadLaw_ae_injective (d := dd) (R := 1)] with ω hω
  apply propext
  constructor
  · rintro ⟨n, hAt, hFirst⟩
    cases n with
    | zero => exact (hz hAt.symm).elim
    | succ n =>
      let e := WP2.primEdge (nearestLabels ω) univ 0 n
      have he : e.2 = z := hAt
      have hWeight := (entrance_succ_iff (nearestLabels ω) n).mp (he.symm ▸ hFirst)
      obtain ⟨_, _, hAdj, _⟩ := invasion_prefix_minimizer (nearestLabels ω) n
      refine mem_iUnion.mpr ⟨(n, ordinaryPrimSites ω {0} n), rfl, e, ?_, he, ?_⟩
      · rw [ordinarySites_nearest ω hω, ordinaryNext_nearest ω hω]
      · exact nearestWeight_eq ω hAdj ▸ hWeight
  · intro h
    obtain ⟨⟨n, A⟩, hP, e, he, hz', hWeight⟩ := mem_iUnion.mp h
    let a := WP2.primEdge (nearestLabels ω) univ 0 n
    have hEq : a = e := by
      have hP' : ordinaryPrimSites ω {0} n = A := hP
      rw [← hP', ordinarySites_nearest ω hω, ordinaryNext_nearest ω hω] at he
      exact Option.some.inj he
    obtain ⟨_, _, hAdj, _⟩ := invasion_prefix_minimizer (nearestLabels ω) n
    have hAt : a.2 = z := hEq ▸ hz'
    refine ⟨n + 1, hAt, hAt ▸ (entrance_succ_iff (nearestLabels ω) n).mpr ?_⟩
    have hLabels := congrArg (fun v : Site dd × Site dd => spreadWeight ω v.1 v.2) hEq
    exact hWeight.trans_eq (hLabels.symm.trans (nearestWeight_eq ω hAdj).symm)

private def exteriorConnection (A : Finset (Site dd)) (z x : Site dd) : Set (SpreadWgt dd 1) :=
  {ω | x ∈ regionCluster (A : Set (Site dd))ᶜ {z} (fun _ _ => pc) ω}

private theorem exteriorConnection_info (A : Finset (Site dd)) (z x : Site dd) :
    MeasurableSet[labelInfo (cubeBonds 1 (A : Set (Site dd))ᶜ)] (exteriorConnection A z x) := by
  refine measurableSet_labelInfo (measurable_regionCluster _ _ _ _) fun ω η hEq hω => ?_
  obtain ⟨u, hu, huz, hux, hPath⟩ := hω
  exact ⟨u, hu, huz, hux, hPath.mono (fun a b hab => by
    obtain ⟨ha, hb, hOpen⟩ := hab
    have h := opened_agree hEq pc a b fun _ t ht => (Sym2.mem_iff.mp ht).elim (· ▸ ha) (· ▸ hb)
    rw [nearestOpened_iff, nearestOpened_iff] at h
    exact ⟨ha, hb, h.mp hOpen⟩) _ _⟩

private theorem exteriorConnection_subset (A : Finset (Site dd)) (z x : Site dd) :
    exteriorConnection A z x ⊆ {ω | x ∈ spreadCluster ω pc z} := by
  rintro ω ⟨u, hu, _, _, hPath⟩
  obtain rfl := mem_singleton_iff.mp hu
  exact hPath.mono (fun _ _ h => h.2.2) _ _

private theorem entrance_cluster_exterior {z x : Site dd} {idx : ℕ × Finset (Site dd)}
    {ω : SpreadWgt dd 1} (h : ω ∈ entranceSlice z idx) (hx : x ∈ spreadCluster ω pc z) :
    ω ∈ exteriorConnection idx.2 z x := by
  obtain ⟨_, e, he, hz, hWeight⟩ := h
  obtain ⟨⟨_, hOut, _⟩, hMin⟩ := ordinaryPrimNext_minimizes he
  have hzOut : z ∉ idx.2 := hz ▸ hOut
  have hClosed (u v : Site dd) (hu : u ∈ idx.2) (hv : v ∉ idx.2) (hAdj : spreadAdj 1 u v) :
      pc < spreadWeight ω u v := hWeight.trans_le (hMin (u, v) ⟨hu, hv, hAdj⟩)
  have hReach (y : Site dd) (hPath : Relation.ReflTransGen (spreadOpened ω pc) z y) :
      y ∉ idx.2 ∧ connectedIn (idx.2 : Set (Site dd))ᶜ (spreadOpened ω pc) z y := by
    induction hPath with
    | refl => exact ⟨hzOut, hzOut, hzOut, Relation.ReflTransGen.refl⟩
    | @tail a b _ hab ih =>
      have hb : b ∉ idx.2 := by
        intro hIn
        have hBack := spreadOpened_symm hab
        exact (hClosed b a hIn ih.1 hBack.1).not_ge hBack.2
      exact ⟨hb, hzOut, hb, ih.2.2.2.tail ⟨ih.1, hb, hab⟩⟩
  exact ⟨z, mem_singleton z, (hReach x hx).2⟩

/-- [PROVED] The joint probability of an entrance at a specified site and a
connection in its critical cluster is bounded by the entrance probability
times the unrestricted critical two-point function. Each entrance slice
uses the bonds incident to its preceding prefix. The new cluster uses only
bonds with both endpoints outside that prefix. -/
theorem invasion_fresh_critical_cluster (z x : Site dd) :
    WP2.prob (criticalEntrance z ∩ {ω | x ∈ WP2.cluster ω pc univ z}) ≤
      entranceProbability z * tau pc (x - z) := by
  let law := spreadLaw dd 1
  let E := nearestLabels ⁻¹' criticalEntrance z
  let B := {ω : SpreadWgt dd 1 | x ∈ spreadCluster ω pc z}
  have hB : law.real B = tau pc (x - z) := connection_eq_tau pc z x
  have hp : entranceProbability z = law.real E := nearestProb_eq _
  rw [nearestProb_eq, hp, ← hB]
  have hPre : nearestLabels ⁻¹' (criticalEntrance z ∩ {ω | x ∈ WP2.cluster ω pc univ z}) = E ∩ B := by
    ext ω
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, nearestCluster_eq, E, B]
  rw [hPre]
  by_cases hz : z = 0
  · have hE : E = univ := eq_univ_of_forall fun ω => ⟨0, hz.symm, by simp⟩
    simp [hE, law]
  · let S := entranceSlice z
    have hEq := entranceSlices_ae z hz
    have hMeas (idx : ℕ × Finset (Site dd)) : MeasurableSet (S idx) :=
      labelInfo_le _ _ (entranceSlice_info z idx)
    have hTerm (idx : ℕ × Finset (Site dd)) : law (S idx ∩ B) ≤ law (S idx) * law B := by
      let C := exteriorConnection idx.2 z x
      have hDisj : Disjoint (incidentBonds idx.2) (cubeBonds 1 (idx.2 : Set (Site dd))ᶜ) := by
        refine disjoint_left.mpr ?_
        rintro e ⟨a, ha, he⟩ hCube
        exact hCube a he ha
      have hEq : S idx ∩ B = S idx ∩ C := by
        ext ω
        exact and_congr_right (fun hs =>
          ⟨entrance_cluster_exterior hs, fun h => exteriorConnection_subset idx.2 z x h⟩)
      rw [hEq]
      have hIndep := spreadLaw_real_inter hDisj (entranceSlice_info z idx) (exteriorConnection_info idx.2 z x)
      have hProb : law (S idx ∩ C) = law (S idx) * law C := by
        change (law (S idx ∩ C)).toReal = (law (S idx)).toReal * (law C).toReal at hIndep
        rw [← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff' (measure_ne_top law _)
          (ENNReal.mul_ne_top (measure_ne_top law _) (measure_ne_top law _))] at hIndep
        exact hIndep
      exact hProb.le.trans (mul_le_mul' le_rfl (measure_mono (exteriorConnection_subset idx.2 z x)))
    have hEq' : E ∩ B =ᵐ[law] (⋃ idx, S idx) ∩ B := hEq.inter Filter.EventuallyEq.rfl
    have hMeasure : law (E ∩ B) ≤ law E * law B := calc
      _ = law ((⋃ idx, S idx) ∩ B) := measure_congr hEq'
      _ ≤ ∑' idx, law (S idx ∩ B) := by rw [iUnion_inter]; exact measure_iUnion_le _
      _ ≤ ∑' idx, law (S idx) * law B := ENNReal.tsum_le_tsum hTerm
      _ = _ := by
        rw [ENNReal.tsum_mul_right, ← measure_iUnion (entranceSlice_disjoint z) hMeas, measure_congr hEq]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top law _) (measure_ne_top law _))
      hMeasure).trans_eq ENNReal.toReal_mul

end MSF10
