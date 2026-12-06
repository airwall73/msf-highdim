import MSF.Highdim.ProofExploration

/-! Two-point bounds in a cube, Lemma 8 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox coe_finiteBox card_finiteBox)
open scoped BigOperators Classical

open private connectedIn cubeTwoPointBounds twoPointIn from MSF.Highdim.StatementsA
open private exteriorCriticalCluster measurable_reflTransGen from MSF.Highdim.StatementsB
open private cubeBonds labelInfo measurableSet_exteriorCluster_eq measurableSet_labelInfo
  measurable_spreadOpened spreadLaw_probability spreadLaw_real_inter spreadWeight_eq_label
  from MSF.Highdim.ProofForestLower
open private kernel_two_pos rad_le_of_spreadAdj rad_triangle from MSF.Highdim.ProofDyadicDensity
open private kernel_near spreadPc_lt_one_of_meanField from MSF.Highdim.ProofPropPoint
open private kernel_nonneg kernel_sub_comm from MSF.Highdim.ProofPropUpper
open private critical_twoPoint_le from MSF.Highdim.ProofExploration
open private count_layer shellCount shellRadius shellRadius_pos from MSF.Highdim.Vocabulary

attribute [local instance] spreadLaw_probability

variable {d R : ℕ}

private abbrev connectionEvent (R : ℕ) (A : Set (Site d)) (p : ℝ) (z y : Site d) :
    Set (SpreadWgt d R) := {ω | connectedIn A (spreadOpened ω p) z y}

private theorem twoPoint_mono_domain {A B : Set (Site d)} (h : A ⊆ B) (p : ℝ)
    (z y : Site d) : twoPointIn R A p z y ≤ twoPointIn R B p z y := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨hz, hy, hp⟩
  exact ⟨h hz, h hy, Relation.ReflTransGen.mono
    (fun _ _ hab => ⟨h hab.1, h hab.2.1, hab.2.2⟩) _ _ hp⟩

private theorem connectionEvent_labelInfo (A : Set (Site d)) (p : ℝ) (z y : Site d) :
    MeasurableSet[labelInfo (cubeBonds R A)] (connectionEvent R A p z y) := by
  refine measurableSet_labelInfo ?_ ?_
  · exact (measurable_const.and (measurable_const.and (measurable_reflTransGen
      (fun u v => measurable_const.and (measurable_const.and (measurable_spreadOpened p u v)))
      z y))).setOf
  · rintro ω η hEq ⟨hz, hy, hp⟩
    refine ⟨hz, hy, Relation.ReflTransGen.mono ?_ _ _ hp⟩
    rintro u v ⟨hu, hv, ha, ho⟩
    refine ⟨hu, hv, ha, ?_⟩
    have he : (⟨s(u, v), ha⟩ : SpreadBond d R) ∈ cubeBonds R A := by
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hu
      · exact hv
    rwa [spreadWeight_eq_label η ha, ← hEq he, ← spreadWeight_eq_label ω ha]

private abbrev clusterEvent (R : ℕ) (Q S : Finset (Site d)) (z : Site d) :
    Set (SpreadWgt d R) := {ω | exteriorCriticalCluster ω (Q : Set (Site d)) z = S}

private theorem criticalCluster_stable {Q S : Set (Site d)} {ω η : SpreadWgt d R}
    {z : Site d} (hz : z ∈ Q) (hS : exteriorCriticalCluster ω Q z = S)
    (hAgree : ∀ a ∈ S, ∀ b ∈ Q,
      spreadOpened ω (spreadPc d R : ℝ) a b ↔ spreadOpened η (spreadPc d R : ℝ) a b) :
    exteriorCriticalCluster η Q z = S := by
  have hForward {a : Site d} (hp : Relation.ReflTransGen
      (fun u v => u ∈ Q ∧ v ∈ Q ∧ spreadOpened ω (spreadPc d R : ℝ) u v) z a) :
      a ∈ exteriorCriticalCluster η Q z := by
    induction hp with
    | refl => exact ⟨hz, hz, .refl⟩
    | @tail u v hp he ih =>
      have hu : u ∈ exteriorCriticalCluster ω Q z := ⟨hz, he.1, hp⟩
      exact ⟨hz, he.2.1, ih.2.2.tail ⟨he.1, he.2.1, (hAgree u (hS ▸ hu) v he.2.1).mp he.2.2⟩⟩
  have hBackward {a : Site d} (hp : Relation.ReflTransGen
      (fun u v => u ∈ Q ∧ v ∈ Q ∧ spreadOpened η (spreadPc d R : ℝ) u v) z a) :
      a ∈ exteriorCriticalCluster ω Q z := by
    induction hp with
    | refl => exact ⟨hz, hz, .refl⟩
    | @tail u v _ he ih =>
      exact ⟨hz, he.2.1, ih.2.2.tail ⟨he.1, he.2.1, (hAgree u (hS ▸ ih) v he.2.1).mpr he.2.2⟩⟩
  rw [← hS]
  exact Set.Subset.antisymm (fun _ h => hBackward h.2.2) (fun _ h => hForward h.2.2)

private theorem critical_exit_closed {Q S : Set (Site d)} {ω : SpreadWgt d R} {z u v : Site d}
    (hS : exteriorCriticalCluster ω Q z = S) (hu : u ∈ S) (hv : v ∈ Q \ S)
    (ha : spreadAdj R u v) : (spreadPc d R : ℝ) < spreadWeight ω u v := by
  apply lt_of_not_ge
  intro he
  have hzu : u ∈ exteriorCriticalCluster ω Q z := hS.symm ▸ hu
  have hzv : v ∈ exteriorCriticalCluster ω Q z :=
    ⟨hzu.1, hv.1, hzu.2.2.tail ⟨hzu.2.1, hv.1, ha, he⟩⟩
  exact hv.2 (hS ▸ hzv)

/-- For a specified critical cluster, an exit label is uniform above the critical
threshold. Connections in the exterior use independent labels. -/
private theorem cluster_exit_factor {Q S : Finset (Site d)} {z u v y : Site d}
    (hz : z ∈ Q) (hu : u ∈ S) (hv : v ∈ Q) (hvS : v ∉ S) (ha : spreadAdj R u v)
    {h : ℝ} (hh : 0 ≤ h) (hTop : (spreadPc d R : ℝ) + h ≤ 1)
    (hpc : (spreadPc d R : ℝ) < 1) :
    (spreadLaw d R).real ((clusterEvent R Q S z ∩
      {ω | spreadWeight ω u v ∈ Ioc (spreadPc d R : ℝ) ((spreadPc d R : ℝ) + h)}) ∩
      connectionEvent R ((Q : Set (Site d)) \ S) ((spreadPc d R : ℝ) + h) v y) =
    (h / (1 - (spreadPc d R : ℝ))) * (spreadLaw d R).real (clusterEvent R Q S z) *
      twoPointIn R ((Q : Set (Site d)) \ S) ((spreadPc d R : ℝ) + h) v y := by
  let μ := spreadLaw d R
  let q := spreadPc d R
  let p : unitInterval := ⟨(q : ℝ) + h, add_nonneg q.property.1 hh, hTop⟩
  let e : SpreadBond d R := ⟨s(u, v), ha⟩
  let K := clusterEvent R Q S z
  let F := cubeBonds R ((Q : Set (Site d)) \ S)
  let L (J : Set unitInterval) := (fun ω : SpreadWgt d R => ω e) ⁻¹' J
  let H := (fun ω : SpreadWgt d R => Function.update ω e 1) ⁻¹' K
  have hK : MeasurableSet K := measurableSet_exteriorCluster_eq _ _ _
  have heF : e ∈ Fᶜ := fun he => (he u (Sym2.mem_mk_left u v)).2 hu
  have hClosed (ω : SpreadWgt d R) (hω : q < ω e) :
      ω ∈ K ↔ Function.update ω e 1 ∈ K := by
    have hAgree (a b : Site d) :
        spreadOpened ω (q : ℝ) a b ↔ spreadOpened (Function.update ω e 1) (q : ℝ) a b := by
      refine and_congr_right fun hab => ?_
      rw [spreadWeight_eq_label ω hab, spreadWeight_eq_label _ hab]
      let f : SpreadBond d R := ⟨s(a, b), hab⟩
      change (ω f : ℝ) ≤ q ↔ (Function.update ω e 1 f : ℝ) ≤ q
      by_cases hf : f = e
      · rw [hf, Function.update_self]
        exact iff_of_false (not_le_of_gt hω) (not_le_of_gt hpc)
      · rw [Function.update_of_ne hf]
    exact ⟨fun hKω => criticalCluster_stable hz hKω fun a _ b _ => hAgree a b,
      fun hKω => criticalCluster_stable hz hKω fun a _ b _ => (hAgree a b).symm⟩
  have hKC : K = H ∩ L (Ioi q) := by
    ext ω
    constructor
    · intro hω
      have hExit := critical_exit_closed hω hu ⟨hv, hvS⟩ ha
      rw [spreadWeight_eq_label ω ha] at hExit
      exact ⟨(hClosed ω hExit).mp hω, hExit⟩
    · exact fun ⟨hω, he⟩ => (hClosed ω he).mpr hω
  have hBand : {ω : SpreadWgt d R | spreadWeight ω u v ∈ Ioc (q : ℝ) ((q : ℝ) + h)} =
      L (Ioc q p) := by
    ext ω
    simp only [mem_ofPred_eq, spreadWeight_eq_label ω ha]
    rfl
  have hHL {J : Set unitInterval} (hJ : MeasurableSet J) :
      μ.real (H ∩ L J) = μ.real H * (volume : Measure unitInterval).real J := by
    have hMap : μ.map (fun ω => ω e) = (volume : Measure unitInterval) :=
      Measure.infinitePi_map_eval (fun _ : SpreadBond d R => (volume : Measure unitInterval)) e
    rw [← hMap, map_measureReal_apply (measurable_pi_apply e) hJ]
    refine spreadLaw_real_inter (E := ({e} : Set (SpreadBond d R))ᶜ) (F := {e})
      disjoint_compl_left (measurableSet_labelInfo (measurable_update_left hK) ?_)
      (measurableSet_labelInfo (measurable_pi_apply e hJ) ?_)
    · intro ω η hEq hω
      have hReset : Function.update ω e 1 = Function.update η e 1 := by
        funext f
        by_cases hf : f = e
        · subst f; simp
        · rw [Function.update_of_ne hf, Function.update_of_ne hf]
          exact hEq (fun h => hf (mem_singleton_iff.mp h))
      change Function.update η e 1 ∈ K
      rw [← hReset]
      exact hω
    · intro ω η hEq hω
      change η e ∈ J
      rw [← hEq (mem_singleton e)]
      exact hω
  have hClusterBand : K ∩ L (Ioc q p) = H ∩ L (Ioc q p) := by
    rw [hKC, inter_assoc]
    congr 1
    exact inter_eq_right.mpr fun _ hω => hω.1
  have hBandMass : μ.real (K ∩ L (Ioc q p)) = (h / (1 - (q : ℝ))) * μ.real K := by
    rw [hClusterBand, hHL measurableSet_Ioc, hKC, hHL measurableSet_Ioi]
    have hWidth : (p : ℝ) - (q : ℝ) = h := by dsimp [p]; ring
    simp only [Measure.real, unitInterval.volume_Ioc, unitInterval.volume_Ioi, hWidth,
      ENNReal.toReal_ofReal hh,
      ENNReal.toReal_ofReal (sub_nonneg.mpr q.property.2)]
    calc
      _ = (h / (1 - (q : ℝ)) * (1 - (q : ℝ))) * (μ H).toReal := by
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (show (q : ℝ) < 1 from hpc)))]
        exact mul_comm _ _
      _ = _ := by ring
  have hInfo : MeasurableSet[labelInfo Fᶜ] (K ∩ L (Ioc q p)) := by
    refine measurableSet_labelInfo (hK.inter (measurable_pi_apply e measurableSet_Ioc)) ?_
    rintro ω η hEq ⟨hω, he⟩
    refine ⟨criticalCluster_stable hz hω (fun a haS b _ => ?_), ?_⟩
    · refine and_congr_right fun hab => ?_
      have hOutside : (⟨s(a, b), hab⟩ : SpreadBond d R) ∈ Fᶜ :=
        fun hf => (hf a (Sym2.mem_mk_left a b)).2 haS
      rw [spreadWeight_eq_label ω hab, spreadWeight_eq_label η hab, hEq hOutside]
    · change η e ∈ Ioc q p
      rw [← hEq heF]
      exact he
  change μ.real ((K ∩ _) ∩ _) = _
  rw [hBand, spreadLaw_real_inter disjoint_compl_left hInfo (connectionEvent_labelInfo _ _ _ _),
    hBandMass]
  rfl

private theorem last_departure {V : Type*} {Q S : Set V} {edge : V → V → Prop} {z y : V}
    (path : Relation.ReflTransGen (fun u v => u ∈ Q ∧ v ∈ Q ∧ edge u v) z y)
    (hz : z ∈ S) (hy : y ∈ Q \ S) :
    ∃ u ∈ S ∩ Q, ∃ v ∈ Q \ S, edge u v ∧
      Relation.ReflTransGen (fun a b => a ∈ Q \ S ∧ b ∈ Q \ S ∧ edge a b) v y := by
  induction path with
  | refl => exact (hy.2 hz).elim
  | @tail a b _ he ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ⟨ha, he.1⟩, b, hy, he.2.2, .refl⟩
    · obtain ⟨u, hu, v, hv, huv, hPath⟩ := ih ⟨he.1, ha⟩
      exact ⟨u, hu, v, hv, huv, hPath.tail ⟨⟨he.1, ha⟩, hy, he.2.2⟩⟩

/-- The sprinkling inequality in lines 519–525, obtained by taking the last
departure from the critical cluster of the source. -/
private theorem twoPoint_sprinkling (Q : Finset (Site d)) {z y : Site d} (hz : z ∈ Q)
    {h : ℝ} (hh : 0 ≤ h) (hTop : (spreadPc d R : ℝ) + h ≤ 1)
    (hpc : (spreadPc d R : ℝ) < 1) :
    twoPointIn R Q ((spreadPc d R : ℝ) + h) z y ≤ twoPointIn R Q (spreadPc d R : ℝ) z y +
      (h / (1 - (spreadPc d R : ℝ))) * ∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u),
        twoPointIn R Q (spreadPc d R : ℝ) z u * twoPointIn R Q ((spreadPc d R : ℝ) + h) v y := by
  let μ := spreadLaw d R
  let q : ℝ := spreadPc d R
  let p := q + h
  let slices (u v : Site d) := Q.powerset.filter fun S => u ∈ S ∧ v ∉ S
  let exit (u v : Site d) := ⋃ S ∈ slices u v,
    (clusterEvent R Q S z ∩ {ω | spreadWeight ω u v ∈ Ioc q p}) ∩
      connectionEvent R ((Q : Set (Site d)) \ S) p v y
  have hCover : connectionEvent R Q p z y ⊆ connectionEvent R Q q z y ∪
      ⋃ u ∈ Q, ⋃ v ∈ Q.filter (spreadAdj R u), exit u v := by
    intro ω hPath
    let K := exteriorCriticalCluster ω (Q : Set (Site d)) z
    by_cases hy : y ∈ K
    · exact Or.inl hy
    · have hzK : z ∈ K := ⟨hz, hz, .refl⟩
      obtain ⟨u, hu, v, hv, huv, hSuffix⟩ := last_departure hPath.2.2 hzK ⟨hPath.2.1, hy⟩
      let S := Q.filter (· ∈ K)
      have hS : (S : Set (Site d)) = K := by
        ext a
        exact Finset.mem_filter.trans ⟨fun ha => ha.2, fun ha => ⟨ha.2.1, ha⟩⟩
      have huS : u ∈ (S : Set (Site d)) := hS.symm ▸ hu.1
      have hSlice : S ∈ slices u v := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), huS,
          fun hvS => hv.2 (hS ▸ (show v ∈ (S : Set (Site d)) from hvS))⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨u, hu.2, mem_iUnion₂.mpr
        ⟨v, Finset.mem_filter.mpr ⟨hv.1, huv.1⟩, mem_iUnion₂.mpr ⟨S, hSlice, ?_⟩⟩⟩)
      refine ⟨⟨hS.symm, critical_exit_closed rfl hu.1 hv huv.1, huv.2⟩, ?_⟩
      change connectedIn ((Q : Set (Site d)) \ (S : Set (Site d))) (spreadOpened ω p) v y
      rw [hS]
      exact ⟨hv, ⟨hPath.2.1, hy⟩, hSuffix⟩
  have hExit (u v : Site d) (hv : v ∈ Q.filter (spreadAdj R u)) :
      μ.real (exit u v) ≤ (h / (1 - q)) *
        (twoPointIn R Q q z u * twoPointIn R Q p v y) := by
    have hSum : ∑ S ∈ slices u v, μ.real (clusterEvent R Q S z) ≤ twoPointIn R Q q z u := by
      have hDis : (↑(slices u v) : Set (Finset (Site d))).PairwiseDisjoint (fun S => clusterEvent R Q S z) := by
        intro S _ T _ hne
        exact Set.disjoint_left.mpr fun _ hS hT => hne (Finset.coe_injective (hS.symm.trans hT))
      rw [← measureReal_biUnion_finset (μ := μ) hDis (fun S _ => measurableSet_exteriorCluster_eq _ _ _)]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      rintro ω hω
      obtain ⟨S, hS, hK⟩ := mem_iUnion₂.mp hω
      change u ∈ exteriorCriticalCluster ω (Q : Set (Site d)) z
      rw [show exteriorCriticalCluster ω (Q : Set (Site d)) z = S from hK]
      exact (Finset.mem_filter.mp hS).2.1
    have hr : 0 ≤ h / (1 - q) := div_nonneg hh (sub_nonneg.mpr hpc.le)
    calc
      _ ≤ ∑ S ∈ slices u v, μ.real ((clusterEvent R Q S z ∩
          {ω | spreadWeight ω u v ∈ Ioc q p}) ∩ connectionEvent R ((Q : Set (Site d)) \ S) p v y) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ slices u v, (h / (1 - q)) * μ.real (clusterEvent R Q S z) * twoPointIn R Q p v y := by
        refine Finset.sum_le_sum fun S hS => ?_
        obtain ⟨hvQ, ha⟩ := Finset.mem_filter.mp hv
        obtain ⟨huS, hvS⟩ := (Finset.mem_filter.mp hS).2
        rw [cluster_exit_factor hz huS hvQ hvS ha hh hTop hpc]
        exact mul_le_mul_of_nonneg_left (twoPoint_mono_domain Set.sdiff_subset p v y)
          (mul_nonneg hr measureReal_nonneg)
      _ = (h / (1 - q)) * (∑ S ∈ slices u v, μ.real (clusterEvent R Q S z)) * twoPointIn R Q p v y := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hr) measureReal_nonneg
  have hUnion : μ.real (⋃ u ∈ Q, ⋃ v ∈ Q.filter (spreadAdj R u), exit u v) ≤
      (h / (1 - q)) * ∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u),
        twoPointIn R Q q z u * twoPointIn R Q p v y := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun v hv => hExit u v hv)
  exact (measureReal_mono hCover).trans ((measureReal_union_le _ _).trans (add_le_add (le_refl _) hUnion))

private theorem kernel_mass_le (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    (S : Finset (Site d)) (hRad : ∀ w ∈ S, shellRadius w ≤ m) {j : ℝ} (hj : 1 ≤ j) :
    (∑ w ∈ S, k j w) ≤ shellCount d * (m : ℝ) ^ j := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hCount : 0 ≤ shellCount d := by unfold shellCount; positivity
  have hLayer (t : ℕ) (ht : t ∈ Finset.Ioc 0 m) :
      (∑ w ∈ S with shellRadius w = t, k j w) ≤ shellCount d * (m : ℝ) ^ (j - 1) := by
    have ht' := (Finset.mem_Ioc.mp ht).1
    have htPos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht'
    calc
      _ = ∑ _w ∈ S with shellRadius _w = t, (t : ℝ) ^ (j - (d : ℝ)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have he : (t : ℝ) = 1 + (rad w : ℝ) := by
          rw [← (Finset.mem_filter.mp hw).2, shellRadius, Nat.cast_add, Nat.cast_one, add_comm]
        rw [k, ← he]
      _ = ((S.filter fun w => shellRadius w = t).card : ℝ) * (t : ℝ) ^ (j - (d : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (shellCount d * (t : ℝ) ^ (d - 1)) * (t : ℝ) ^ (j - (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (count_layer hd S t ht') (by positivity)
      _ = shellCount d * (t : ℝ) ^ (j - 1) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add htPos, Nat.cast_sub hd, Nat.cast_one]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow htPos.le (Nat.cast_le.mpr (Finset.mem_Ioc.mp ht).2) (sub_nonneg.mpr hj)) hCount
  have hMaps (w : Site d) (hw : w ∈ S) : shellRadius w ∈ Finset.Ioc 0 m :=
    Finset.mem_Ioc.mpr ⟨shellRadius_pos w, hRad w hw⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  calc
    _ ≤ ∑ _t ∈ Finset.Ioc 0 m, shellCount d * (m : ℝ) ^ (j - 1) := Finset.sum_le_sum hLayer
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      calc
        _ = shellCount d * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (j - 1)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hm', show 1 + (j - 1) = j by ring]

private theorem cube_diameter {x z y : Site d} {n : ℕ} (hz : z ∈ box x n) (hy : y ∈ box x n) :
    rad (y - z) ≤ 2 * n := by
  have hz' : (rad (z - x) : ℝ) ≤ n := Nat.cast_le.mpr hz
  have hy' : (rad (y - x) : ℝ) ≤ n := Nat.cast_le.mpr hy
  have h := rad_triangle y x z
  have hSymm : (rad (x - z) : ℝ) = (rad (z - x) : ℝ) := by
    simpa only [WP2.ModelChecks.rad_eq_norm, dist_eq_norm] using dist_comm x z
  rw [hSymm] at h
  exact_mod_cast (show (rad (y - z) : ℝ) ≤ 2 * (n : ℝ) from by linarith)

private theorem cube_mass (hd : 1 ≤ d) {x z : Site d} {n : ℕ} (hz : z ∈ box x n)
    {j : ℝ} (hj : 1 ≤ j) :
    (∑ w ∈ finiteBox x n, k j (w - z)) ≤ shellCount d * (2 * (n : ℝ) + 1) ^ j := by
  let S := (finiteBox x n).image (· - z)
  have hRad (w : Site d) (hw : w ∈ S) : shellRadius w ≤ 2 * n + 1 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact Nat.add_le_add_right (cube_diameter hz ((mem_finiteBox _ _ _).mp hv)) 1
  have h := kernel_mass_le hd (by omega) S hRad hj
  simpa only [S, Finset.sum_image (fun _ _ _ _ he => sub_left_injective he),
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using h

private theorem kernel_half_distance {j : ℝ} (hj : j ≤ d) {v w : Site d}
    (hle : 1 + (rad w : ℝ) ≤ 2 * (1 + (rad v : ℝ))) :
    k j v ≤ (2 : ℝ) ^ ((d : ℝ) - j) * k j w := by
  unfold k
  calc
    _ ≤ ((1 + (rad w : ℝ)) / 2) ^ (j - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (sub_nonpos.mpr hj)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub, mul_comm]

/-- The finite-volume convolution in lines 533 and 541–542. Summing the
radial kernels up to the cube diameter suffices for the absorption estimate. -/
private theorem cube_kernel_sum (hd : 6 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x z y : Site d) (n : ℕ), z ∈ box x n → y ∈ box x n →
      ∀ j ∈ Icc (1 : ℝ) 2, (∑ w ∈ finiteBox x n, k j (w - z) * k 2 (y - w)) ≤
        K * (2 * (n : ℝ) + 1) ^ 2 * k j (y - z) := by
  let M := (2 : ℝ) ^ ((d : ℝ) - 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hd₁ : 1 ≤ d := by omega
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  refine ⟨2 * M * shellCount d, by dsimp [shellCount]; positivity, fun x z y n hz hy j hj => ?_⟩
  let L := 2 * (n : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hDist : 1 + (rad (y - z) : ℝ) ≤ L := by
    have h := Nat.cast_le (α := ℝ).mpr (cube_diameter hz hy)
    push_cast at h
    dsimp [L]
    linarith
  have hCompare : k 2 (y - z) ≤ L ^ (2 - j) * k j (y - z) := by
    unfold k
    rw [show 2 - (d : ℝ) = (2 - j) + (j - d) by ring, Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hDist (sub_nonneg.mpr hj.2))
      (by positivity)
  have hPoint (w : Site d) : k j (w - z) * k 2 (y - w) ≤
      M * (k j (y - z) * k 2 (y - w) + k 2 (y - z) * k j (w - z)) := by
    have hM' : (2 : ℝ) ^ ((d : ℝ) - j) ≤ M :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hj.1])
    have hM'' : (2 : ℝ) ^ ((d : ℝ) - 2) ≤ M :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    by_cases hw : 1 + (rad (y - z) : ℝ) ≤ 2 * (1 + (rad (w - z) : ℝ))
    · have hK := (kernel_half_distance (hj.2.trans hd₂) hw).trans
        (mul_le_mul_of_nonneg_right hM' (kernel_nonneg _ _))
      calc
        _ ≤ (M * k j (y - z)) * k 2 (y - w) := mul_le_mul_of_nonneg_right hK (kernel_nonneg _ _)
        _ = M * (k j (y - z) * k 2 (y - w)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (kernel_nonneg _ _) (kernel_nonneg _ _))) hM.le
    · have hw' : 1 + (rad (y - z) : ℝ) ≤ 2 * (1 + (rad (y - w) : ℝ)) := by
        linarith only [rad_triangle y w z, lt_of_not_ge hw]
      have hK := (kernel_half_distance hd₂ hw').trans
        (mul_le_mul_of_nonneg_right hM'' (kernel_nonneg _ _))
      calc
        _ ≤ k j (w - z) * (M * k 2 (y - z)) := mul_le_mul_of_nonneg_left hK (kernel_nonneg _ _)
        _ = M * (k 2 (y - z) * k j (w - z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (mul_nonneg (kernel_nonneg _ _) (kernel_nonneg _ _))) hM.le
  have hFirst : (∑ w ∈ finiteBox x n, k 2 (y - w)) ≤ shellCount d * L ^ (2 : ℕ) := by
    simp_rw [kernel_sub_comm 2 y]
    rw [← Real.rpow_two]
    exact cube_mass hd₁ hy (by norm_num)
  have hSecond : (∑ w ∈ finiteBox x n, k j (w - z)) ≤ shellCount d * L ^ j := cube_mass hd₁ hz hj.1
  have hPower : L ^ (2 - j) * L ^ j = L ^ (2 : ℕ) := by
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_two]
  calc
    _ ≤ ∑ w ∈ finiteBox x n, M * (k j (y - z) * k 2 (y - w) + k 2 (y - z) * k j (w - z)) :=
      Finset.sum_le_sum fun w _ => hPoint w
    _ = M * (k j (y - z) * (∑ w ∈ finiteBox x n, k 2 (y - w)) +
        k 2 (y - z) * (∑ w ∈ finiteBox x n, k j (w - z))) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ M * (k j (y - z) * (shellCount d * L ^ (2 : ℕ)) +
        (L ^ (2 - j) * k j (y - z)) * (shellCount d * L ^ j)) := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      refine add_le_add (mul_le_mul_of_nonneg_left hFirst (kernel_nonneg _ _)) ?_
      exact mul_le_mul hCompare hSecond (Finset.sum_nonneg fun _ _ => kernel_nonneg _ _)
        (mul_nonneg (by positivity) (kernel_nonneg _ _))
    _ = _ := by
      change _ = 2 * M * shellCount d * L ^ (2 : ℕ) * k j (y - z)
      rw [show (L ^ (2 - j) * k j (y - z)) * (shellCount d * L ^ j) =
        (L ^ (2 - j) * L ^ j) * k j (y - z) * shellCount d by ring, hPower]
      ring

private theorem cube_edge_sum (hd : 6 < d) (R : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x z y : Site d) (n : ℕ), z ∈ box x n → y ∈ box x n →
      ∀ j ∈ Icc (1 : ℝ) 2,
        (∑ u ∈ finiteBox x n, ∑ v ∈ (finiteBox x n).filter (spreadAdj R u),
          k j (u - z) * k 2 (y - v)) ≤ K * (2 * (n : ℝ) + 1) ^ 2 * k j (y - z) := by
  obtain ⟨K, hK, hConv⟩ := cube_kernel_sum (d := d) hd
  let J := (2 * (R : ℝ) + 1) ^ d * (1 + (R : ℝ)) ^ ((d : ℝ) - 2)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  refine ⟨J * K, by positivity, fun x z y n hz hy j hj => ?_⟩
  let Q := finiteBox x n
  have hShift (u : Site d) : (∑ v ∈ Q.filter (spreadAdj R u), k 2 (y - v)) ≤ J * k 2 (y - u) := by
    have hCard : (Q.filter (spreadAdj R u)).card ≤ (2 * R + 1) ^ d := by
      rw [← card_finiteBox u R]
      exact Finset.card_le_card fun v hv => (mem_finiteBox _ _ _).mpr
        (rad_le_of_spreadAdj (d := d) (x := v) (y := u)
          (SimpleGraph.Adj.symm (G := spreadGraph d R) (Finset.mem_filter.mp hv).2))
    calc
      _ ≤ ∑ _v ∈ Q.filter (spreadAdj R u), (1 + (R : ℝ)) ^ ((d : ℝ) - 2) * k 2 (y - u) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have ha := (Finset.mem_filter.mp hv).2
        simpa only [kernel_sub_comm 2 v y, kernel_sub_comm 2 u y] using
          kernel_near hd' u v y (rad_le_of_spreadAdj ha)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, J, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (kernel_nonneg _ _))
        exact_mod_cast hCard
  calc
    _ ≤ ∑ u ∈ Q, k j (u - z) * (J * k 2 (y - u)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hShift u) (kernel_nonneg _ _)
    _ = J * ∑ u ∈ Q, k j (u - z) * k 2 (y - u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hConv x z y n hz hy j hj) hJ.le).trans_eq (by ring)

private theorem containing_halfSpace (hd : 1 ≤ d) {x z : Site d} {n : ℕ}
    (hz : z ∈ box x n) (hNear : n < rad (z - x) + R) :
    ∃ (i : Fin d) (a : ℤ) (above : Bool),
      box x n ⊆ {w | if above then a ≤ w i else w i ≤ a} ∧ (z i - a).natAbs ≤ R := by
  have hNonempty : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hNonempty (fun i => (z i - x i).natAbs)
  change rad (z - x) = (z i - x i).natAbs at hi
  rw [hi] at hNear
  have hCoord (w : Site d) (hw : w ∈ box x n) : (w i - x i).natAbs ≤ n :=
    (WP2.ModelChecks.rad_le_iff (w - x) n).mp hw i
  have hZ := hCoord z hz
  by_cases hs : 0 ≤ z i - x i
  · refine ⟨i, x i + (n : ℤ), false, ?_, ?_⟩
    · intro w hw
      have h := hCoord w hw
      change w i ≤ x i + (n : ℤ)
      omega
    · omega
  · refine ⟨i, x i - (n : ℤ), true, ?_, ?_⟩
    · intro w hw
      have h := hCoord w hw
      change x i - (n : ℤ) ≤ w i
      omega
    · omega

/-- Lemma 8, with the positive sprinkling window obtained by finite-volume absorption. -/
theorem local_proved : paperLemPercolationInputs → paperLemLocal := by
  intro inputs d R mf
  obtain ⟨_, _, F, hF, _, hHalfSpace, _⟩ := inputs d R mf
  obtain ⟨B, hB, hBulk⟩ := critical_twoPoint_le mf
  obtain ⟨K, hK, hEdges⟩ := cube_edge_sum mf.dim_gt_six R
  let q : ℝ := spreadPc d R
  have hq : 0 < 1 - q := sub_pos.mpr (spreadPc_lt_one_of_meanField mf)
  let C := B + F
  let G := K / (1 - q)
  have hC : 0 < C := by dsimp [C]; positivity
  have hG : 0 < G := div_pos hK hq
  let c := min (1 - q) (1 / (18 * G * C))
  have hc : 0 < c := lt_min hq (by positivity)
  refine ⟨c, hc, 2 * C, by positivity, ?_⟩
  intro x ℓ h hℓ hhℓ hWindow A hA z hz y hy
  let n := ⌊ℓ⌋₊
  let Q := finiteBox x n
  let p := q + h
  let L := 2 * (n : ℝ) + 1
  let ε := G * C * (h * L ^ 2)
  have hn : (n : ℝ) ≤ ℓ := Nat.floor_le (by linarith)
  have hh : 0 ≤ h := nonneg_of_mul_nonneg_left hhℓ (sq_pos_of_pos (zero_lt_one.trans_le hℓ))
  have hhLe : h ≤ h * ℓ ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ ℓ ^ 2 from by nlinarith) hh
  have hp : p ≤ 1 := by
    have hCap : c ≤ 1 - q := min_le_left _ _
    dsimp [p]
    linarith only [hhLe, hWindow, hCap]
  have hScale : h * L ^ 2 ≤ 9 * c := by
    have hL : L ≤ 3 * ℓ := by dsimp [L]; linarith
    calc
      _ ≤ h * (3 * ℓ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [L]; positivity) hL 2) hh
      _ = 9 * (h * ℓ ^ 2) := by ring
      _ ≤ _ := by linarith only [hWindow]
  have hε : ε ≤ 1 / 2 := by
    have hCap : c * (18 * G * C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    calc
      _ ≤ G * C * (9 * c) := mul_le_mul_of_nonneg_left hScale (by positivity)
      _ = (c * (18 * G * C)) / 2 := by ring
      _ ≤ _ := by linarith only [hCap]
  have hEstimate {a b : Site d} (ha : a ∈ Q) (hb : b ∈ Q) {j : ℝ} (hj : j ∈ Icc (1 : ℝ) 2)
      {M : ℝ} (hM : 0 ≤ M) (hCrit : ∀ u ∈ Q, twoPointIn R Q q a u ≤ C * k j (u - a))
      (hSpr : ∀ v ∈ Q, twoPointIn R Q p v b ≤ M * k 2 (b - v)) :
      twoPointIn R Q p a b ≤ (C + ε * M) * k j (b - a) := by
    have hTerms :
        (∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u), twoPointIn R Q q a u * twoPointIn R Q p v b) ≤
          (C * M) * ∑ u ∈ Q, ∑ v ∈ Q.filter (spreadAdj R u), k j (u - a) * k 2 (b - v) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      calc
        _ ≤ (C * k j (u - a)) * (M * k 2 (b - v)) := mul_le_mul (hCrit u hu)
          (hSpr v (Finset.mem_filter.mp hv).1) measureReal_nonneg (mul_nonneg hC.le (kernel_nonneg _ _))
        _ = _ := by ring
    have hEdge := hEdges x a b n ((mem_finiteBox _ _ _).mp ha) ((mem_finiteBox _ _ _).mp hb) j hj
    calc
      _ ≤ _ := twoPoint_sprinkling Q ha hh hp (sub_pos.mp hq)
      _ ≤ C * k j (b - a) + (h / (1 - q)) * (C * M * (K * L ^ 2 * k j (b - a))) :=
        add_le_add (hCrit b hb) (mul_le_mul_of_nonneg_left (hTerms.trans
          (mul_le_mul_of_nonneg_left hEdge (mul_nonneg hC.le hM))) (div_nonneg hh hq.le))
      _ = _ := by dsimp only [ε, G]; ring
  have hBulkCrit (a u : Site d) : twoPointIn R Q q a u ≤ C * k 2 (u - a) :=
    (hBulk Q a u).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le) (kernel_nonneg _ _))
  let pairs := Q.product Q
  have hx : x ∈ Q := by
    apply (mem_finiteBox _ _ _).mpr
    change rad (x - x) ≤ n
    rw [WP2.ModelChecks.rad_le_iff]
    simp
  have hPairs : pairs.Nonempty := ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩⟩
  let ratio (ab : Site d × Site d) := twoPointIn R Q p ab.1 ab.2 / k 2 (ab.2 - ab.1)
  let M := pairs.sup' hPairs ratio
  have hRatio (a b : Site d) (ha : a ∈ Q) (hb : b ∈ Q) : twoPointIn R Q p a b ≤ M * k 2 (b - a) := by
    apply (div_le_iff₀ (kernel_two_pos _)).mp
    change ratio (a, b) ≤ M
    have hab : (a, b) ∈ pairs := Finset.mem_product.mpr ⟨ha, hb⟩
    exact Finset.le_sup' ratio hab
  obtain ⟨⟨a, b⟩, hab, hM⟩ := Finset.exists_mem_eq_sup' hPairs ratio
  change M = twoPointIn R Q p a b / k 2 (b - a) at hM
  have hM₀ : 0 ≤ M := by rw [hM]; exact div_nonneg measureReal_nonneg (kernel_nonneg _ _)
  have hAbsorb : M ≤ 2 * C := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hbnd := hEstimate ha hb (by norm_num : (2 : ℝ) ∈ Icc (1 : ℝ) 2) hM₀
      (fun u _ => hBulkCrit a u) (fun v hv => hRatio v b hv hb)
    have hR : M ≤ C + ε * M := hM.le.trans ((div_le_iff₀ (kernel_two_pos _)).mpr hbnd)
    have := mul_le_mul_of_nonneg_right hε hM₀
    linarith only [hR, this]
  have hA' : A ⊆ (Q : Set (Site d)) := by simpa only [Q, coe_finiteBox] using hA
  have hzQ := hA' hz
  have hyQ := hA' hy
  have hRestrict := twoPoint_mono_domain (R := R) hA' p z y
  refine ⟨hRestrict.trans ((hRatio z y hzQ hyQ).trans
    (mul_le_mul_of_nonneg_right hAbsorb (kernel_nonneg _ _))), fun hNear => ?_⟩
  have hzBox := (mem_finiteBox _ _ _).mp hzQ
  obtain ⟨i, a, above, hHalf, hDepth⟩ := containing_halfSpace (by have := mf.dim_gt_six; omega) hzBox hNear
  let H : Set (Site d) := {w | if above then a ≤ w i else w i ≤ a}
  have hQH : (Q : Set (Site d)) ⊆ H := by simpa only [Q, coe_finiteBox] using hHalf
  have hFaceCrit (u : Site d) (hu : u ∈ Q) : twoPointIn R Q q z u ≤ C * k 1 (u - z) :=
    (twoPoint_mono_domain hQH q z u).trans ((hHalfSpace i a above z (hQH hzQ) u (hQH hu) hDepth).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (kernel_nonneg _ _)))
  have hFace := hEstimate hzQ hyQ (by norm_num : (1 : ℝ) ∈ Icc (1 : ℝ) 2) hM₀
    hFaceCrit (fun v hv => hRatio v y hv hyQ)
  have hE := (mul_le_mul_of_nonneg_right hε hM₀).trans
    (mul_le_mul_of_nonneg_left hAbsorb (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact hRestrict.trans (hFace.trans (mul_le_mul_of_nonneg_right (by linarith only [hE]) (kernel_nonneg _ _)))

end MSF.Highdim

end
