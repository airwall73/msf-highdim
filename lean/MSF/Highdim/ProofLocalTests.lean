import MSF.Highdim.ProofLocal

/-! Near-critical arms and connections to the target, Lemma 17 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox coe_finiteBox card_finiteBox)
open scoped BigOperators Classical

open private connectedIn edgesBetween innerBoundary twoPointIn from MSF.Highdim.StatementsA
open private cubeRim localTargetTest localTestRadius exteriorCriticalCluster weakExitLaw_isProbabilityMeasure
  from MSF.Highdim.StatementsB
open private cubeBonds labelInfo measurableSet_exteriorCluster_eq measurableSet_labelInfo path_crosses
  spreadLaw_probability spreadLaw_real_inter spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private rad_le_of_spreadAdj rad_triangle from MSF.Highdim.ProofDyadicDensity
open private shellCount from MSF.Highdim.Vocabulary
open private connectionEvent connectionEvent_labelInfo clusterEvent cluster_exit_factor
  critical_exit_closed criticalCluster_stable cube_mass last_departure twoPoint_mono_domain twoPoint_sprinkling
  from MSF.Highdim.ProofLocal
open private connection connection_congr connection_probability critical_twoPoint_le
  measurable_connection weakExit_real_inter weakWeight_eq_of_eqOn from MSF.Highdim.ProofExploration
open private measurable_weakLabels resampleLabels weakLabels weakLabels_map weakLabels_weight weakThreshold_edge
  from MSF.Highdim.ProofPropUpper
open private incidentEdge weakExit_map_eval weakMarginal_exit weakWeight_incident
  from MSF.Highdim.ProofPropPoint

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure

variable {d R : ℕ} {D : Finset (Site d)}

private theorem center_mem_box (z : Site d) (r : ℕ) : z ∈ box z r := by
  simp [box, rad]

private theorem rad_triangle_nat (x y z : Site d) :
    rad (x - z) ≤ rad (x - y) + rad (y - z) := by
  exact_mod_cast rad_triangle x y z

private theorem adj_mem_box {u v : Site d} (ha : spreadAdj R u v) : v ∈ box u R :=
  rad_le_of_spreadAdj (SimpleGraph.Adj.symm (G := spreadGraph d R) ha)

private def hitEvent (R : ℕ) (Q W : Set (Site d)) (p : ℝ) (z : Site d) : Set (SpreadWgt d R) :=
  {ω | ∃ y ∈ W, connectedIn Q (spreadOpened ω p) z y}

private def armEvent (R : ℕ) (p : ℝ) (z : Site d) (m : ℕ) : Set (SpreadWgt d R) :=
  {ω | ∃ y ∈ spreadCluster ω p z, m ≤ rad (y - z)}

private theorem hitEvent_labelInfo (Q W : Set (Site d)) (p : ℝ) (z : Site d) :
    MeasurableSet[labelInfo (cubeBonds R Q)] (hitEvent R Q W p z) := by
  have he : hitEvent R Q W p z = ⋃ y ∈ W, connectionEvent R Q p z y := by
    ext ω
    simp [hitEvent]
  rw [he]
  exact MeasurableSet.biUnion W.to_countable (fun y _ => connectionEvent_labelInfo Q p z y)

private theorem hitEvent_mono_domain {Q Q' W : Set (Site d)} (hQ : Q ⊆ Q') (p : ℝ) (z : Site d) :
    hitEvent R Q W p z ⊆ hitEvent R Q' W p z := by
  rintro ω ⟨y, hy, hzQ, hyQ, hPath⟩
  exact ⟨y, hy, hQ hzQ, hQ hyQ,
    Relation.ReflTransGen.mono (fun _ _ h => ⟨hQ h.1, hQ h.2.1, h.2.2⟩) _ _ hPath⟩

private theorem hitEvent_subset_arm {Q W : Set (Site d)} {p : ℝ} {z : Site d} {m : ℕ}
    (hW : ∀ y ∈ W, m ≤ rad (y - z)) : hitEvent R Q W p z ⊆ armEvent R p z m := by
  rintro ω ⟨y, hy, _, _, hPath⟩
  exact ⟨y, Relation.ReflTransGen.mono (fun _ _ he => he.2.2) _ _ hPath, hW y hy⟩

private theorem armEvent_subset_hitEvent (p : ℝ) (z : Site d) (m : ℕ) :
    armEvent R p z m ⊆ hitEvent R (box z (m + R)) {y | m ≤ rad (y - z)} p z := by
  let Q := box z (m + R)
  let E := hitEvent R Q {y | m ≤ rad (y - z)} p z
  have hTruncate (ω : SpreadWgt d R) {y : Site d}
      (hp : Relation.ReflTransGen (spreadOpened ω p) z y) :
      connectedIn Q (spreadOpened ω p) z y ∨ ω ∈ E := by
    induction hp with
    | refl => exact Or.inl ⟨center_mem_box z _, center_mem_box z _, .refl⟩
    | @tail u v _ he ih =>
      rcases ih with hc | hHit
      · by_cases hu : m ≤ rad (u - z)
        · exact Or.inr ⟨u, hu, hc⟩
        · have hStep : rad (v - u) ≤ R := adj_mem_box he.1
          have hv : v ∈ Q := (rad_triangle_nat v u z).trans (by omega)
          exact Or.inl ⟨hc.1, hv, hc.2.2.tail ⟨hc.2.1, hv, he⟩⟩
      · exact Or.inr hHit
  rintro ω ⟨y, hy, hm⟩
  exact (hTruncate ω hy).elim (fun hc => ⟨y, hm, hc⟩) id

/-- For each critical cluster, the exit band and the path in its complement
factor as in the two-point sprinkling inequality. -/
private theorem cluster_exit_hit_factor {Q S : Finset (Site d)} {z u v : Site d}
    (hz : z ∈ Q) (hu : u ∈ S) (hv : v ∈ Q) (hvS : v ∉ S) (ha : spreadAdj R u v)
    {h : ℝ} (hh : 0 ≤ h) (hTop : (spreadPc d R : ℝ) + h ≤ 1)
    (hpc : (spreadPc d R : ℝ) < 1) (W : Set (Site d)) :
    let q : ℝ := spreadPc d R
    let p := q + h
    let K := clusterEvent R Q S z
    let A := (Q : Set (Site d)) \ S
    let E := {ω : SpreadWgt d R | spreadWeight ω u v ∈ Ioc q p}
    (spreadLaw d R).real ((K ∩ E) ∩ hitEvent R A W p v) =
      (h / (1 - q)) * (spreadLaw d R).real K * (spreadLaw d R).real (hitEvent R A W p v) := by
  intro q p K A E
  let μ := spreadLaw d R
  let e : SpreadBond d R := ⟨s(u, v), ha⟩
  have hvA : v ∈ A := ⟨hv, hvS⟩
  have hRefl : connectionEvent R A p v v = univ := by
    ext ω
    exact ⟨fun _ => mem_univ _, fun _ => ⟨hvA, hvA, .refl⟩⟩
  have hBand : μ.real (K ∩ E) = (h / (1 - q)) * μ.real K := by
    have hFactor := cluster_exit_factor hz hu hv hvS ha hh hTop hpc (y := v)
    change μ.real ((K ∩ E) ∩ connectionEvent R A p v v) =
      (h / (1 - q)) * μ.real K * μ.real (connectionEvent R A p v v) at hFactor
    simpa [hRefl] using hFactor
  have hE : E = (fun ω : SpreadWgt d R => ω e) ⁻¹'
      {l : unitInterval | (l : ℝ) ∈ Ioc q p} := by
    ext ω
    simp only [E, mem_ofPred_eq, mem_preimage, spreadWeight_eq_label ω ha, e]
  have hEm : MeasurableSet E := by
    rw [hE]
    exact measurable_pi_apply e (continuous_subtype_val.measurable measurableSet_Ioc)
  have hInfo : MeasurableSet[labelInfo (cubeBonds R A)ᶜ] (K ∩ E) := by
    apply measurableSet_labelInfo ((measurableSet_exteriorCluster_eq ..).inter hEm)
    rintro ω η hEq ⟨hK, hω⟩
    refine ⟨criticalCluster_stable hz hK (fun a haS b _ => ?_), ?_⟩
    · refine and_congr_right fun hab => ?_
      have he' : (⟨s(a, b), hab⟩ : SpreadBond d R) ∈ (cubeBonds R A)ᶜ :=
        fun hb => (hb a (Sym2.mem_mk_left a b)).2 haS
      rw [spreadWeight_eq_label ω hab, spreadWeight_eq_label η hab, hEq he']
    · have he' : e ∈ (cubeBonds R A)ᶜ := fun hb => (hb u (Sym2.mem_mk_left u v)).2 hu
      rw [hE] at hω ⊢
      change (η e : ℝ) ∈ Ioc q p
      rw [← hEq he']
      exact hω
  rw [spreadLaw_real_inter disjoint_compl_left hInfo (hitEvent_labelInfo A W p v), hBand]

/-- On leaving the critical cluster for the last time, the remaining arm
uses only bonds in its complement. -/
private theorem hit_sprinkling (Q U : Finset (Site d)) (W : Set (Site d))
    {z : Site d} (hz : z ∈ Q) (hW : W ⊆ (U : Set (Site d))ᶜ)
    {h : ℝ} (hh : 0 ≤ h) (hTop : (spreadPc d R : ℝ) + h ≤ 1)
    (hpc : (spreadPc d R : ℝ) < 1) {a : ℝ} (ha : 0 ≤ a)
    (hSuffix : ∀ u ∈ U, ∀ v ∈ Q.filter (spreadAdj R u),
      (spreadLaw d R).real (hitEvent R Q W ((spreadPc d R : ℝ) + h) v) ≤ a) :
    let q : ℝ := spreadPc d R
    (spreadLaw d R).real (hitEvent R Q W (q + h) z) ≤
      (spreadLaw d R).real (hitEvent R Q (U : Set (Site d))ᶜ q z) +
      (h / (1 - q)) * (∑ u ∈ U, ∑ _v ∈ Q.filter (spreadAdj R u), twoPointIn R Q q z u) * a := by
  intro q
  let p := q + h
  let μ := spreadLaw d R
  let bad := hitEvent R Q (U : Set (Site d))ᶜ q z
  let slices (u v : Site d) := Q.powerset.filter fun S => u ∈ S ∧ v ∉ S
  let exit (u v : Site d) := ⋃ S ∈ slices u v,
    (clusterEvent R Q S z ∩ {ω | spreadWeight ω u v ∈ Ioc q p}) ∩
      hitEvent R ((Q : Set (Site d)) \ (S : Set (Site d))) W p v
  have hCover : hitEvent R Q W p z ⊆ bad ∪ ⋃ u ∈ U, ⋃ v ∈ Q.filter (spreadAdj R u), exit u v := by
    rintro ω ⟨y, hyW, hPath⟩
    by_cases hBad : ω ∈ bad
    · exact Or.inl hBad
    let K := exteriorCriticalCluster ω (Q : Set (Site d)) z
    have hKU : K ⊆ (U : Set (Site d)) := fun u hu => by
      by_contra huU
      exact hBad ⟨u, huU, hu⟩
    have hzK : z ∈ K := ⟨hz, hz, .refl⟩
    have hyK : y ∉ K := fun hy => hW hyW (hKU hy)
    obtain ⟨u, hu, v, hv, huv, hPath'⟩ := last_departure hPath.2.2 hzK ⟨hPath.2.1, hyK⟩
    let S := Q.filter (· ∈ K)
    have hS : (S : Set (Site d)) = K := by
      ext w
      exact Finset.mem_filter.trans ⟨fun hw => hw.2, fun hw => ⟨hw.2.1, hw⟩⟩
    have huS : u ∈ (S : Set (Site d)) := hS.symm ▸ hu.1
    have hSlice : S ∈ slices u v := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), huS,
        fun hvS => hv.2 (hS ▸ (show v ∈ (S : Set (Site d)) from hvS))⟩
    refine Or.inr (mem_iUnion₂.mpr ⟨u, hKU hu.1, mem_iUnion₂.mpr
      ⟨v, Finset.mem_filter.mpr ⟨hv.1, huv.1⟩, mem_iUnion₂.mpr ⟨S, hSlice, ?_⟩⟩⟩)
    refine ⟨⟨hS.symm, critical_exit_closed rfl hu.1 hv huv.1, huv.2⟩, ?_⟩
    rw [hS]
    exact ⟨y, hyW, hv, ⟨hPath.2.1, hyK⟩, hPath'⟩
  have hExit (u v : Site d) (hu : u ∈ U) (hv : v ∈ Q.filter (spreadAdj R u)) :
      μ.real (exit u v) ≤ (h / (1 - q)) * twoPointIn R Q q z u * a := by
    have hSum : ∑ S ∈ slices u v, μ.real (clusterEvent R Q S z) ≤ twoPointIn R Q q z u := by
      have hDis : (↑(slices u v) : Set (Finset (Site d))).PairwiseDisjoint (fun S => clusterEvent R Q S z) := by
        intro S _ T _ hne
        exact Set.disjoint_left.mpr fun _ hS hT => hne (Finset.coe_injective (hS.symm.trans hT))
      rw [← measureReal_biUnion_finset (μ := μ) hDis (fun S _ => measurableSet_exteriorCluster_eq ..)]
      refine measureReal_mono ?_
      intro ω hω
      obtain ⟨S, hS, hK⟩ := mem_iUnion₂.mp hω
      change u ∈ exteriorCriticalCluster ω (Q : Set (Site d)) z
      rw [show exteriorCriticalCluster ω (Q : Set (Site d)) z = S from hK]
      exact (Finset.mem_filter.mp hS).2.1
    have hr : 0 ≤ h / (1 - q) := div_nonneg hh (sub_nonneg.mpr hpc.le)
    calc
      _ ≤ ∑ S ∈ slices u v, μ.real ((clusterEvent R Q S z ∩
          {ω | spreadWeight ω u v ∈ Ioc q p}) ∩
          hitEvent R ((Q : Set (Site d)) \ (S : Set (Site d))) W p v) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ slices u v, (h / (1 - q)) * μ.real (clusterEvent R Q S z) * a := by
        refine Finset.sum_le_sum fun S hS => ?_
        obtain ⟨hvQ, huv⟩ := Finset.mem_filter.mp hv
        obtain ⟨huS, hvS⟩ := (Finset.mem_filter.mp hS).2
        rw [cluster_exit_hit_factor hz huS hvQ hvS huv hh hTop hpc W]
        exact mul_le_mul_of_nonneg_left
          ((measureReal_mono (hitEvent_mono_domain Set.sdiff_subset p v)).trans (hSuffix u hu v hv))
          (mul_nonneg hr measureReal_nonneg)
      _ = (h / (1 - q)) * (∑ S ∈ slices u v, μ.real (clusterEvent R Q S z)) * a := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hr) ha
  refine (measureReal_mono hCover).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u hu =>
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun v hv => hExit u v hu hv))

private theorem critical_exit_mass (mf : MeanField d R) :
    ∃ J : ℝ, 0 < J ∧ ∀ (Q U : Finset (Site d)) (x z : Site d) (L : ℕ),
      1 ≤ L → U ⊆ finiteBox x L → z ∈ box x L →
      (∑ u ∈ U, ∑ _v ∈ Q.filter (spreadAdj R u), twoPointIn R Q (spreadPc d R : ℝ) z u) ≤
        J * (L : ℝ) ^ 2 := by
  obtain ⟨C, hC, hPoint⟩ := critical_twoPoint_le mf
  let B : ℝ := (2 * (R : ℝ) + 1) ^ d
  let J := B * C * shellCount d * 9
  have hd : 1 ≤ d := by have := mf.dim_gt_six; omega
  refine ⟨J, by dsimp [J, B, shellCount]; positivity, fun Q U x z L hL hU hz => ?_⟩
  have hCard (u : Site d) : ((Q.filter (spreadAdj R u)).card : ℝ) ≤ B := by
    dsimp only [B]
    exact_mod_cast ((Finset.card_le_card (t := finiteBox u R) fun v hv =>
      (mem_finiteBox ..).mpr (adj_mem_box (Finset.mem_filter.mp hv).2)).trans_eq (card_finiteBox u R))
  have hMass : (∑ u ∈ U, k 2 (u - z)) ≤ shellCount d * (3 * (L : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ u ∈ finiteBox x L, k 2 (u - z) :=
        Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => by unfold k; positivity
      _ ≤ shellCount d * (2 * (L : ℝ) + 1) ^ 2 := by
        simpa only [Real.rpow_two] using cube_mass hd hz (by norm_num : (1 : ℝ) ≤ 2)
      _ ≤ _ := by
        have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
        gcongr
        · unfold shellCount; positivity
        · linarith
  calc
    _ = ∑ u ∈ U, ((Q.filter (spreadAdj R u)).card : ℝ) * twoPointIn R Q (spreadPc d R : ℝ) z u := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ U, (B * C) * k 2 (u - z) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [mul_assoc]
      exact mul_le_mul (hCard u) (hPoint Q z u) measureReal_nonneg (by dsimp [B]; positivity)
    _ = B * C * ∑ u ∈ U, k 2 (u - z) := by rw [Finset.mul_sum]
    _ ≤ B * C * (shellCount d * (3 * (L : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hMass (by dsimp [B]; positivity)
    _ = J * (L : ℝ) ^ 2 := by dsimp only [J]; ring

private theorem div_sq_le_of_le_mul {a m s b : ℝ} (ha : 0 ≤ a) (hm : 0 < m) (hs : 0 < s)
    (h : m ≤ b * s) : a / s ^ 2 ≤ (b ^ 2 * a) / m ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
  rw [mul_assoc, mul_left_comm (b ^ 2), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le h 2) ha

/-- The induction on the arm radius implements the absorption in lines 1300–1305. -/
private theorem near_arm (inputs : paperLemPercolationInputs) (mf : MeanField d R)
    (hpc : (spreadPc d R : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {h : ℝ}, 0 ≤ h → (spreadPc d R : ℝ) + h ≤ 1 →
        ∀ m : ℕ, 1 ≤ m → h * (m : ℝ) ^ 2 ≤ ε → ∀ z : Site d,
          (spreadLaw d R).real (armEvent R ((spreadPc d R : ℝ) + h) z m) ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨_, _, B, hB, hCritical, _, _⟩ := inputs d R mf
  obtain ⟨J, hJ, hMass⟩ := critical_exit_mass mf
  let q : ℝ := spreadPc d R
  let N : ℕ := 8 * (R + 1)
  let C := (N : ℝ) ^ 2 + 18 * B
  let ε := (1 - q) / (32 * J)
  have hDen : 0 < 1 - q := sub_pos.mpr hpc
  refine ⟨ε, by dsimp [ε]; positivity, C, by dsimp [C]; positivity, ?_⟩
  intro h hh hTop m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hSmall z
    have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    by_cases hmN : m ≤ N
    · refine measureReal_le_one.trans ((le_div_iff₀ (sq_pos_of_pos hm')).mpr ?_)
      simpa only [one_mul] using (pow_le_pow_left₀ hm'.le (Nat.cast_le.mpr hmN) 2).trans
        (show (N : ℝ) ^ 2 ≤ C from le_add_of_nonneg_right (by positivity))
    let p := q + h
    let Q := finiteBox z (m + R)
    let U := finiteBox z (m / 2)
    let W : Set (Site d) := {y | m ≤ rad (y - z)}
    let s := m / 3
    have hLarge : 8 * (R + 1) < m := lt_of_not_ge hmN
    have hs : 1 ≤ s := by dsimp [s]; omega
    have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
    have hsm : s < m := by dsimp [s]; omega
    have hms : (m : ℝ) ≤ 4 * (s : ℝ) := by
      exact_mod_cast (show m ≤ 4 * s by dsimp [s]; omega)
    have hHalf : 2 * R + 2 ≤ m / 2 := by omega
    have hsSmall : h * (s : ℝ) ^ 2 ≤ ε :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs'.le (Nat.cast_le.mpr hsm.le) 2) hh).trans hSmall
    have hSuffix (u : Site d) (hu : u ∈ U) (v : Site d) (hv : v ∈ Q.filter (spreadAdj R u)) :
        (spreadLaw d R).real (hitEvent R Q W p v) ≤ C / (s : ℝ) ^ 2 := by
      have hu' : rad (u - z) ≤ m / 2 := (mem_finiteBox ..).mp hu
      have hv' : rad (v - u) ≤ R := adj_mem_box (Finset.mem_filter.mp hv).2
      refine (measureReal_mono (hitEvent_subset_arm fun y hy => ?_)).trans (ih s hsm hs hsSmall v)
      have hDist := rad_triangle_nat v u z
      have hArm := rad_triangle_nat y v z
      change m ≤ rad (y - z) at hy
      dsimp [s]
      omega
    have hW : W ⊆ (U : Set (Site d))ᶜ := by
      intro y hy hyU
      have hy' : rad (y - z) ≤ m / 2 := (mem_finiteBox ..).mp hyU
      change m ≤ rad (y - z) at hy
      omega
    have hBad : (spreadLaw d R).real (hitEvent R Q (U : Set (Site d))ᶜ q z) ≤
        B / ((m / 2 : ℕ) : ℝ) ^ 2 := by
      have hIn := hCritical 0 (↑(m / 2 : ℕ)) z le_rfl
        (div_nonneg (spreadPc d R).property.1 (by norm_num)) (by exact_mod_cast hHalf)
      have hCover : hitEvent R Q (U : Set (Site d))ᶜ q z ⊆
          {ω | ∃ u ∈ innerBoundary R (box z (m / 2)), u ∈ spreadCluster ω q z} := by
        rintro ω ⟨y, hy, _, _, hPath⟩
        have hOut : y ∉ box z (m / 2) := fun hIn => hy ((mem_finiteBox ..).mpr hIn)
        have hOpen := Relation.ReflTransGen.mono (fun _ _ he => he.2.2) _ _ hPath
        obtain ⟨u, hu, v, hv, he, hReach⟩ := path_crosses hOpen (center_mem_box z _) hOut
        exact ⟨u, ⟨hu, v, hv, he.1⟩, hReach⟩
      exact (measureReal_mono hCover).trans (by simpa [q, zpow_neg, div_eq_mul_inv] using hIn)
    have hMass' := hMass Q U z z (m / 2) (by omega) (by rfl) (center_mem_box z _)
    have hStep := hit_sprinkling Q U W ((mem_finiteBox ..).mpr (center_mem_box z _)) hW hh hTop hpc
      (show 0 ≤ C / (s : ℝ) ^ 2 by dsimp [C]; positivity) hSuffix
    have hHalfPos : 0 < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m / 2 by omega)
    have hCompareHalf : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 3 * (m / 2) by omega)
    have hFirst : B / ((m / 2 : ℕ) : ℝ) ^ 2 ≤ (C / (m : ℝ) ^ 2) / 2 := by
      refine (div_sq_le_of_le_mul hB.le hm' hHalfPos hCompareHalf).trans ?_
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by dsimp only [C]; nlinarith only [sq_nonneg (N : ℝ)]) (by positivity)
    have hFactor : 32 * J * (h * (m : ℝ) ^ 2) / (1 - q) ≤ 1 := by
      have h := (le_div_iff₀ (by positivity : 0 < 32 * J)).mp hSmall
      exact (div_le_one hDen).mpr (by simpa only [mul_comm (32 * J)] using h)
    have hSecond : (h / (1 - q)) * (J * ((m / 2 : ℕ) : ℝ) ^ 2) * (C / (s : ℝ) ^ 2) ≤
        (C / (m : ℝ) ^ 2) / 2 := by
      have hRadius : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m / 2 ≤ m by omega)
      calc
        _ ≤ (h / (1 - q)) * (J * (m : ℝ) ^ 2) * ((4 : ℝ) ^ 2 * C / (m : ℝ) ^ 2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hHalfPos.le hRadius 2) hJ.le) (div_nonneg hh hDen.le)
          · exact div_sq_le_of_le_mul (by dsimp [C]; positivity) hm' hs' hms
          · dsimp [C]; positivity
          · positivity
        _ = (32 * J * (h * (m : ℝ) ^ 2) / (1 - q)) * ((C / (m : ℝ) ^ 2) / 2) := by ring
        _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hFactor (show 0 ≤ (C / (m : ℝ) ^ 2) / 2 by dsimp [C]; positivity)
    calc
      _ ≤ (spreadLaw d R).real (hitEvent R Q W p z) := by
        rw [coe_finiteBox]
        exact measureReal_mono (armEvent_subset_hitEvent p z m)
      _ ≤ _ := hStep
      _ ≤ B / ((m / 2 : ℕ) : ℝ) ^ 2 +
          (h / (1 - q)) * (J * ((m / 2 : ℕ) : ℝ) ^ 2) * (C / (s : ℝ) ^ 2) :=
        add_le_add hBad (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMass' (div_nonneg hh hDen.le)) (by dsimp [C]; positivity))
      _ ≤ C / (m : ℝ) ^ 2 := (add_le_add hFirst hSecond).trans_eq (by ring)

/-- The oriented bonds from the test domain to the complement of `D`. -/
private def terminalPairs (R : ℕ) (D Q : Finset (Site d)) : Finset (Site d × Site d) :=
  Q.biUnion fun u => ((finiteBox u R).filter fun v => v ∉ D ∧ spreadAdj R u v).image (Prod.mk u)

private theorem mem_terminalPairs {Q : Finset (Site d)} {e : Site d × Site d} :
    e ∈ terminalPairs R D Q ↔ e.1 ∈ Q ∧ e.2 ∉ D ∧ spreadAdj R e.1 e.2 := by
  constructor
  · intro he
    obtain ⟨u, hu, h⟩ := Finset.mem_biUnion.mp he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hu, (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨hu, hv, ha⟩
    exact Finset.mem_biUnion.mpr ⟨e.1, hu, Finset.mem_image.mpr
      ⟨e.2, Finset.mem_filter.mpr ⟨(mem_finiteBox ..).mpr (adj_mem_box ha), hv, ha⟩, rfl⟩⟩

private def terminalFlux (R : ℕ) (D Q : Finset (Site d)) (p : ℝ) (z : Site d) : ℝ :=
  ∑ e ∈ terminalPairs R D Q, twoPointIn R Q p z e.1

private theorem terminalFlux_le_pioneer {Q : Finset (Site d)} (hQD : Q ⊆ D) (z : Site d) :
    terminalFlux R D Q (spreadPc d R : ℝ) z ≤
      ∑' e : edgesBetween R (D : Set (Site d)) (D : Set (Site d))ᶜ,
        twoPointIn R D (spreadPc d R : ℝ) z e.val.1 := by
  have hPairs : edgesBetween R (D : Set (Site d)) (D : Set (Site d))ᶜ =
      (terminalPairs R D D : Set (Site d × Site d)) := by
    ext e
    exact mem_terminalPairs.symm
  let f (e : Site d × Site d) := twoPointIn R D (spreadPc d R : ℝ) z e.1
  have hSum : (∑' e : (terminalPairs R D D : Set (Site d × Site d)), f e.val) =
      ∑ e ∈ terminalPairs R D D, f e := by
    rw [tsum_subtype, ← sum_eq_tsum_indicator]
  change terminalFlux R D Q (spreadPc d R : ℝ) z ≤
    ∑' e : edgesBetween R (D : Set (Site d)) (D : Set (Site d))ᶜ, f e.val
  rw [hPairs, hSum]
  have hSub : terminalPairs R D Q ⊆ terminalPairs R D D := by
    intro e he
    obtain ⟨hu, hv, ha⟩ := mem_terminalPairs.mp he
    exact mem_terminalPairs.mpr ⟨hQD hu, hv, ha⟩
  exact (Finset.sum_le_sum fun e _ => twoPoint_mono_domain hQD _ z e.1).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => measureReal_nonneg)

private theorem terminalFlux_sprinkling {Q : Finset (Site d)} {z : Site d} (hz : z ∈ Q)
    {h : ℝ} (hh : 0 ≤ h) (hTop : (spreadPc d R : ℝ) + h ≤ 1) (hpc : (spreadPc d R : ℝ) < 1)
    {M : ℝ} (hM : ∀ v ∈ Q, terminalFlux R D Q ((spreadPc d R : ℝ) + h) v ≤ M) :
    let q : ℝ := spreadPc d R
    terminalFlux R D Q (q + h) z ≤ terminalFlux R D Q q z +
      (h / (1 - q)) * (∑ u ∈ Q, ∑ _v ∈ Q.filter (spreadAdj R u), twoPointIn R Q q z u) * M := by
  intro q
  let p := q + h
  let F := terminalPairs R D Q
  let β := h / (1 - q)
  let τ (u : Site d) := twoPointIn R Q q z u
  have hSum : (∑ e ∈ F, ∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u), τ u * twoPointIn R Q p v e.1) =
      ∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u), τ u * terminalFlux R D Q p v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    simp only [terminalFlux, F, Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ F, (τ e.1 + β * ∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u),
        τ u * twoPointIn R Q p v e.1) :=
      Finset.sum_le_sum fun _ _ => twoPoint_sprinkling Q hz hh hTop hpc
    _ = terminalFlux R D Q q z + β *
        ∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u), τ u * terminalFlux R D Q p v := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSum]
      rfl
    _ ≤ terminalFlux R D Q q z + β * (∑ u ∈ Q, ∑ _v ∈ Q.filter (spreadAdj R u), τ u * M) := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (div_nonneg hh (sub_nonneg.mpr hpc.le)))
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (hM v (Finset.mem_filter.mp hv).1) measureReal_nonneg
    _ = _ := by simp only [← Finset.sum_mul, β, τ, mul_assoc]

/-- The critical pioneer estimate remains bounded in the cube at the
near-critical scale, as in lines 1313–1321. -/
private theorem terminal_flux_bound (inputs : paperLemPercolationInputs) (mf : MeanField d R)
    (hpos : 0 < (spreadPc d R : ℝ)) (hpc : (spreadPc d R : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ E : ℝ, 0 < E ∧
      ∀ {h : ℝ}, 0 ≤ h → (spreadPc d R : ℝ) + h ≤ 1 →
        ∀ (D Q : Finset (Site d)) (x : Site d) (L : ℕ), 1 ≤ L → h * (L : ℝ) ^ 2 ≤ ε →
        Q ⊆ D → Q ⊆ finiteBox x L → ∀ z ∈ Q, terminalFlux R D Q ((spreadPc d R : ℝ) + h) z ≤ E := by
  obtain ⟨_, _, B, hB, _, _, hPioneer⟩ := inputs d R mf
  obtain ⟨J, hJ, hMass⟩ := critical_exit_mass mf
  let q : ℝ := spreadPc d R
  let ε := (1 - q) / (2 * J)
  have hDen : 0 < 1 - q := sub_pos.mpr hpc
  refine ⟨ε, by dsimp only [ε]; positivity, 2 * (B / q), by positivity, ?_⟩
  intro h hh hTop D Q x L hL hSmall hQD hQ z hz
  let F := terminalFlux R D Q (q + h)
  obtain ⟨w, hw, hMax⟩ := Finset.exists_max_image Q F ⟨z, hz⟩
  have hCrit : terminalFlux R D Q q w ≤ B / q := by
    refine (terminalFlux_le_pioneer (R := R) hQD w).trans ?_
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact hPioneer D ⟨w, hQD hw⟩
  have hCoeff : (h / (1 - q)) * (J * (L : ℝ) ^ 2) ≤ 1 / 2 := by
    calc
      _ = (h * (L : ℝ) ^ 2) * J / (1 - q) := by ring
      _ ≤ ε * J / (1 - q) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSmall hJ.le) hDen.le
      _ = 1 / 2 := by dsimp only [ε]; field_simp
  have hFw : 0 ≤ F w := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hRec : F w ≤ B / q + (1 / 2) * F w := by
    calc
      _ ≤ _ := terminalFlux_sprinkling (D := D) hw hh hTop hpc hMax
      _ ≤ B / q + (h / (1 - q)) * (J * (L : ℝ) ^ 2) * F w :=
        add_le_add hCrit (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hMass Q Q x w L hL hQ ((mem_finiteBox ..).mp (hQ hw))) (div_nonneg hh hDen.le)) hFw)
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoeff hFw)
  exact (hMax z hz).trans (by linarith only [hRec])

private theorem weak_terminal_factor {Q : Finset (Site d)} (hQD : Q ⊆ D) (z : Site d)
    {u v : Site d} (hu : u ∈ D) (hv : v ∉ D) (ha : spreadAdj R u v)
    {h : ℝ} (hh : 0 ≤ h) (hTop : (spreadPc d R : ℝ) + h ≤ 1) (hpc : (spreadPc d R : ℝ) < 1) :
    let q : ℝ := spreadPc d R
    let p := q + h
    (weakExitLaw R D).real (connection Q p z u ∩ {ω | spreadOpened (weakExitExtend ω) p u v}) =
      (h / (1 - q)) * twoPointIn R Q p z u := by
  intro q p
  let μ := weakExitLaw R D
  let e := incidentEdge hu ha
  let B : Set unitInterval := {l | (l : ℝ) ≤ p}
  let E : Set (WeakExitWgt R D) := (fun ω => ω e) ⁻¹' B
  have hB : MeasurableSet B := measurableSet_le continuous_subtype_val.measurable measurable_const
  have hE : {ω : WeakExitWgt R D | spreadOpened (weakExitExtend ω) p u v} = E := by
    ext ω
    change (spreadAdj R u v ∧ spreadWeight (weakExitExtend ω) u v ≤ p) ↔ (ω e : ℝ) ≤ p
    simp only [ha, true_and, weakWeight_incident ω hu ha, e]
  have hOutside : ∃ x ∈ e.val.val, x ∉ D := ⟨v, Sym2.mem_mk_right u v, hv⟩
  have hDen : 0 < 1 - q := sub_pos.mpr hpc
  let a : unitInterval := ⟨h / (1 - q), div_nonneg hh hDen.le,
    (div_le_one hDen).mpr (by linarith only [hTop])⟩
  have hPre : (Icc.convexComb (spreadPc d R) 1) ⁻¹' B = Iic a := by
    ext l
    change (1 - (l : ℝ)) * q + (l : ℝ) * 1 ≤ q + h ↔ (l : ℝ) ≤ h / (1 - q)
    rw [le_div_iff₀ hDen]
    constructor <;> intro h <;> linarith only [h]
  have hMass : μ.real E = h / (1 - q) := by
    change μ.real ((fun ω => ω e) ⁻¹' B) = _
    rw [← map_measureReal_apply (measurable_pi_apply e) hB, weakExit_map_eval, weakMarginal_exit e hOutside,
      Measure.real, Measure.map_apply (Icc.continuous_convexComb _ _).measurable hB, hPre,
      unitInterval.volume_Iic, ENNReal.toReal_ofReal (div_nonneg hh hDen.le)]
  have hDis : Disjoint (cubeBonds R (Q : Set (Site d))) {e.val} := by
    refine Set.disjoint_left.mpr fun f hf he => ?_
    obtain rfl : f = e.val := mem_singleton_iff.mp he
    exact hv (hQD (hf v (Sym2.mem_mk_right u v)))
  rw [hE, weakExit_real_inter hDis (measurable_connection ..) (measurable_pi_apply e hB),
      connection_probability hQD, hMass, mul_comm]
  · intro ω η hEq hConn
    refine connection_congr (fun a haQ b hbQ hab => weakWeight_eq_of_eqOn hEq (hQD haQ) hab ?_) hConn
    intro y hy
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact haQ
    · exact hbQ
  · intro ω η hEq hω
    change η e ∈ B
    rw [← hEq (mem_singleton e.val)]
    exact hω

private def terminalEvent (R : ℕ) (D Q : Finset (Site d)) (p : ℝ) (z : Site d) : Set (WeakExitWgt R D) :=
  ⋃ e ∈ terminalPairs R D Q, connection Q p z e.1 ∩
    {ω | spreadOpened (weakExitExtend ω) p e.1 e.2}

private theorem weak_terminal_le {Q : Finset (Site d)} (hQD : Q ⊆ D) (z : Site d)
    {h : ℝ} (hh : 0 ≤ h) (hTop : (spreadPc d R : ℝ) + h ≤ 1) (hpc : (spreadPc d R : ℝ) < 1) :
    (weakExitLaw R D).real (terminalEvent R D Q ((spreadPc d R : ℝ) + h) z) ≤
      (h / (1 - (spreadPc d R : ℝ))) * terminalFlux R D Q ((spreadPc d R : ℝ) + h) z := by
  unfold terminalEvent terminalFlux
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨hu, hv, ha⟩ := mem_terminalPairs.mp he
  exact (weak_terminal_factor hQD z (hQD hu) hv ha hh hTop hpc).le

private def weakHitEvent (R : ℕ) (D : Finset (Site d)) (Q W : Set (Site d)) (p : ℝ) (z : Site d) :
    Set (WeakExitWgt R D) := {ω | ∃ y ∈ W, ω ∈ connection Q p z y}

private theorem weak_hit_probability {Q W : Set (Site d)} (hQD : Q ⊆ (D : Set (Site d)))
    (p : ℝ) (z : Site d) :
    (weakExitLaw R D).real (weakHitEvent R D Q W p z) = (spreadLaw d R).real (hitEvent R Q W p z) := by
  have hE : MeasurableSet (weakHitEvent R D Q W p z) :=
    (Measurable.exists fun y => measurable_const.and
      (measurableSet_setOfPred.mp (measurable_connection Q p z y))).setOf
  rw [← weakLabels_map D, map_measureReal_apply (measurable_weakLabels D) hE]
  congr 1
  ext ω
  have he (u v : Site d) (hu : u ∈ Q) (hv : v ∈ Q) :
      spreadOpened (weakExitExtend (weakLabels D ω)) p u v ↔ spreadOpened ω p u v := by
    refine and_congr_right fun ha => ?_
    rw [weakLabels_weight ω (hQD hu) ha, spreadWeight_eq_label _ ha, spreadWeight_eq_label ω ha]
    simp only [resampleLabels, weakThreshold_edge (D : Set (Site d)) (hQD hu) ha,
      ite_eq_left (hQD hv), Icc.convexComb_zero_one]
  constructor <;> rintro ⟨y, hy, hzQ, hyQ, hPath⟩
  · exact ⟨y, hy, hzQ, hyQ, Relation.ReflTransGen.mono (fun u v h =>
      ⟨h.1, h.2.1, (he u v h.1 h.2.1).mp h.2.2⟩) _ _ hPath⟩
  · exact ⟨y, hy, hzQ, hyQ, Relation.ReflTransGen.mono (fun u v h =>
      ⟨h.1, h.2.1, (he u v h.1 h.2.1).mpr h.2.2⟩) _ _ hPath⟩

private theorem radius_scale {h c t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (hr : t ≤ c / Real.sqrt h) :
    h * t ^ 2 ≤ c ^ 2 := by
  have hSq := pow_le_pow_left₀ (mul_nonneg ht (Real.sqrt_nonneg h))
    ((le_div_iff₀ (Real.sqrt_pos.2 hh)).mp hr) 2
  rw [mul_pow, Real.sq_sqrt hh.le, mul_comm] at hSq
  exact hSq

/-- The common cutoff ensures the arm and terminal-flux estimates apply at
the radius of the test, with its rim at distance of order `h⁻¹ᐟ²`. -/
theorem localTests_proved (inputs : paperLemPercolationInputs) : paperLemLocalTests := by
  intro d R mf b_max hb_max
  obtain ⟨hb, hpcLower, hpcUpper⟩ := hb_max
  let q : ℝ := spreadPc d R
  have hpos : 0 < q := by dsimp only [q]; linarith only [hb, hpcLower]
  have hpc : q < 1 := by dsimp only [q]; linarith only [hb, hpcUpper]
  have hDen : 0 < 1 - q := sub_pos.mpr hpc
  obtain ⟨ε_arm, hε_arm, C_arm, hC_arm, hNear⟩ := near_arm inputs mf hpc
  obtain ⟨ε_exit, hε_exit, E, hE, hFlux⟩ := terminal_flux_bound inputs mf hpos hpc
  let c_arm := Real.sqrt (min ε_arm ε_exit)
  let N : ℕ := 40 * (R + 1)
  let h₀ := min b_max ((c_arm / (N : ℝ)) ^ 2)
  let C := C_arm + (36 * C_arm / c_arm ^ 2 + E / (1 - q))
  have hc : 0 < c_arm := Real.sqrt_pos.2 (lt_min hε_arm hε_exit)
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hh₀ : 0 < h₀ := lt_min hb (by positivity : 0 < (c_arm / (N : ℝ)) ^ 2)
  have hh₀max : h₀ ≤ b_max := min_le_left _ _
  have hTop {h : ℝ} (hh : h ≤ h₀) : q + h ≤ 1 := by
    have hb' := hh.trans hh₀max
    dsimp only [q]
    linarith only [hb, hpcUpper, hb']
  have hcSq : c_arm ^ 2 = min ε_arm ε_exit := Real.sq_sqrt (lt_min hε_arm hε_exit).le
  have hArm {h : ℝ} (hh : 0 < h) (hh₀ : h ≤ h₀) {m : ℕ} (hm : 1 ≤ m)
      (hmRange : (m : ℝ) ≤ c_arm / Real.sqrt h) (z : Site d) :
      (spreadLaw d R).real (armEvent R (q + h) z m) ≤ C_arm / (m : ℝ) ^ 2 := by
    have hScale := (radius_scale hh (Nat.cast_nonneg m) hmRange).trans (hcSq.le.trans (min_le_left _ _))
    exact hNear hh.le (hTop hh₀) m hm hScale z
  refine ⟨h₀, hh₀, hh₀max, c_arm, hc, C, by dsimp only [C]; positivity, fun h hh hh₀ => ⟨?_, ?_⟩⟩
  · intro m hm hmRange
    have hC_le : C_arm ≤ C := le_add_of_nonneg_right (by positivity)
    simpa [armEvent, zpow_neg, div_eq_mul_inv] using
      (hArm hh hh₀ hm hmRange 0).trans (div_le_div_of_nonneg_right hC_le (sq_nonneg (m : ℝ)))
  · intro D x r hr hrL z hz hzD
    let L := localTestRadius c_arm h
    let Q := D ∩ finiteBox x L
    let p := q + h
    let m := L / 2
    let A := weakHitEvent R D Q (cubeRim R (box x L)) p z
    let T := terminalEvent R D Q p z
    have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
    have hFloor : (L : ℝ) ≤ c_arm / Real.sqrt h := Nat.floor_le (by positivity)
    have hL : 40 * (R + 1) ≤ L := by
      have hBound : Real.sqrt h ≤ c_arm / (N : ℝ) := by
        have hSq := Real.sqrt_le_sqrt (hh₀.trans (min_le_right b_max ((c_arm / (N : ℝ)) ^ 2)))
        rwa [Real.sqrt_sq (by positivity : 0 ≤ c_arm / (N : ℝ))] at hSq
      change N ≤ ⌊c_arm / Real.sqrt h⌋₊
      have hMul := (le_div_iff₀ hN).mp hBound
      rw [mul_comm (Real.sqrt h) (N : ℝ)] at hMul
      exact Nat.le_floor ((le_div_iff₀ hs).mpr hMul)
    have hm : 1 ≤ m := by dsimp only [m]; omega
    have hmRange : (m : ℝ) ≤ c_arm / Real.sqrt h := (Nat.cast_le.mpr (Nat.div_le_self L 2)).trans hFloor
    have hQD : Q ⊆ D := Finset.inter_subset_left
    have hQB : Q ⊆ finiteBox x L := Finset.inter_subset_right
    have hQ : (Q : Set (Site d)) = (D : Set (Site d)) ∩ box x L := by
      simp only [Q, Finset.coe_inter, coe_finiteBox]
    have hzL : z ∈ box x L := (show rad (z - x) ≤ r from hz).trans (by omega)
    have hzQ : z ∈ Q := Finset.mem_inter.mpr ⟨hzD, (mem_finiteBox ..).mpr hzL⟩
    have hRim (y : Site d) (hy : y ∈ cubeRim R (box x L)) : m ≤ rad (y - z) := by
      obtain ⟨_, w, hw, ha⟩ := hy
      have hOut : L < rad (w - x) := lt_of_not_ge hw
      have hStep : rad (w - y) ≤ R := adj_mem_box ha
      have hZ : rad (z - x) ≤ r := hz
      have hW := rad_triangle_nat w y x
      have hY := rad_triangle_nat y z x
      dsimp only [m]
      omega
    have hCover : {ω | localTargetTest ω h x L z} ⊆ A ∪ T := by
      rintro ω ⟨y, hy, hHit⟩
      have hConn : ω ∈ connection (Q : Set (Site d)) p z y := by
        rw [hQ]
        exact hy
      rcases hHit with hR | ⟨w, hw, hOpen⟩
      · exact Or.inl ⟨y, hR, hConn⟩
      · have he : (y, w) ∈ terminalPairs R D Q := mem_terminalPairs.mpr ⟨hConn.2.1, hw, hOpen.1⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨(y, w), he, hConn, hOpen⟩)
    have hCompare : c_arm ≤ (6 * Real.sqrt h) * (m : ℝ) := by
      have hF : c_arm / Real.sqrt h < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have hL' : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      have hm' : (L : ℝ) ≤ 3 * (m : ℝ) := by
        exact_mod_cast (show L ≤ 3 * m from by dsimp only [m]; omega)
      calc
        c_arm ≤ (6 * (m : ℝ)) * Real.sqrt h := (div_le_iff₀ hs).mp (by linarith only [hF, hL', hm'])
        _ = _ := by ring
    have hArmProb : (weakExitLaw R D).real A ≤ (36 * C_arm / c_arm ^ 2) * h := by
      calc
        _ ≤ C_arm / (m : ℝ) ^ 2 := by
          dsimp only [A]
          rw [weak_hit_probability (fun _ hy => hQD hy)]
          exact (measureReal_mono (hitEvent_subset_arm hRim)).trans (hArm hh hh₀ hm hmRange z)
        _ ≤ ((6 * Real.sqrt h) ^ 2 * C_arm) / c_arm ^ 2 :=
          div_sq_le_of_le_mul hC_arm.le hc (Nat.cast_pos.mpr hm) hCompare
        _ = _ := by rw [mul_pow, Real.sq_sqrt hh.le]; ring
    have hExitProb : (weakExitLaw R D).real T ≤ (E / (1 - q)) * h := by
      have hScale := (radius_scale hh (Nat.cast_nonneg L) hFloor).trans (hcSq.le.trans (min_le_right _ _))
      calc
        _ ≤ (h / (1 - q)) * terminalFlux R D Q p z := weak_terminal_le hQD z hh.le (hTop hh₀) hpc
        _ ≤ (h / (1 - q)) * E := mul_le_mul_of_nonneg_left
          (hFlux hh.le (hTop hh₀) D Q x L (by omega) hScale hQD hQB z hzQ) (div_nonneg hh.le hDen.le)
        _ = _ := by ring
    refine (measureReal_mono hCover).trans ((measureReal_union_le A T).trans
      ((add_le_add hArmProb hExitProb).trans ?_))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC_arm.le) hh.le

end MSF.Highdim
