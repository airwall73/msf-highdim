import MSF.Highdim.ProofForestLower

/-! The invasion two-point lower bound from a single completed history. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory ProbabilityTheory Set
open WP2 (Site box rad)
open scoped BigOperators Classical

open private bondAcross captureContinuationLaw capturePrefix capturedByRim
  completionRecordInfo completionSize completionStep
  completionThreshold cubeRim exteriorCriticalCluster markedContactWeight ordinaryPrimNext
  ordinaryPrimSites prefixFrontier from MSF.Highdim.StatementsB
open private box_finite CompletionShape completionSize_comparison completionStratum
  completionStratum_record completionStratum_softSetBounds completionStratum_unique
  completionThreshold_bounds contactBond_across contactBonds continuationLaw_eq_map
  continuationLaw_probability continuationLaw_rectangle continuationMixture
  continuationMixture_apply continuation_frontier_closed continueLabel cubeBonds
  eq_measure_on_labels exteriorCluster_eq_full exteriorCluster_stable exteriorEvent
  goodCompletion goodCompletion_eq_iUnion halfCube_capturePrefix historyThreshold
  integrable_continuation_real labelInfo labelInfo_le markEvent markEvent_info markEvent_real
  markedContactWeight_eq markedContactWeight_nonneg measurableSet_completionStratum
  measurableSet_exteriorCluster_eq measurableSet_labelInfo measurable_continueLabels
  measurable_historyThreshold measurable_ordinaryPrimSites_from ordinaryPrimNext_congr
  ordinaryPrimNext_exists ordinaryPrimNext_minimizes ordinaryPrimSites_add ordinaryPrimSites_mono
  path_crosses real_bound_across_partition recordedThreshold_eq rectangle_real
  spreadAdj_reachable spreadLaw_coordinate_ae spreadLaw_probability spreadLaw_real_inter
  spreadOpened_symm spreadPc_lt_one spreadPc_pos spreadWeight_eq_label threshold_scale
  from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability continuationLaw_probability

variable {d R : ℕ}

private def invasionEvent (P : Finset (Site d)) (x : Site d) : Set (SpreadWgt d R) :=
  {ω | ∃ n, x ∈ ordinaryPrimSites ω P n}

private theorem measurableSet_invasionEvent (P : Finset (Site d)) (x : Site d) :
    MeasurableSet (invasionEvent (R := R) P x) := by
  exact (Measurable.exists fun n =>
    (measurable_of_countable (fun S : Finset (Site d) => x ∈ S)).comp
      (measurable_ordinaryPrimSites_from P n)).setOf

private theorem invasionEvent_exterior (P : Finset (Site d)) (x : Site d) :
    MeasurableSet[labelInfo (cubeBonds R (P : Set (Site d)))ᶜ] (invasionEvent P x) := by
  refine measurableSet_labelInfo (measurableSet_invasionEvent P x) (fun ω ω' hEq h => ?_)
  have hSites (n : ℕ) : ordinaryPrimSites ω P n = ordinaryPrimSites ω' P n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hNext : ordinaryPrimNext ω (ordinaryPrimSites ω P n) =
          ordinaryPrimNext ω' (ordinaryPrimSites ω P n) := by
        apply ordinaryPrimNext_congr
        intro e he
        have hext : (⟨s(e.1, e.2), he.2.2⟩ : SpreadBond d R) ∉ cubeBonds R (P : Set (Site d)) :=
          fun hInt => he.2.1 (ordinaryPrimSites_mono ω P (Nat.zero_le n)
            (hInt e.2 (Sym2.mem_mk_right _ _)))
        rw [spreadWeight_eq_label ω he.2.2, spreadWeight_eq_label ω' he.2.2, hEq hext]
      rw [ordinaryPrimSites, ordinaryPrimSites, hNext, ih]
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hSites n ▸ hn⟩

/-- An open path to an unvisited target forces the next edge to be open.
In a finite set closed under open edges, this forces a visit to the target. -/
private theorem invasion_reaches_open_path {ω : SpreadWgt d R} {P S : Finset (Site d)}
    {p : ℝ} {y x : Site d} (hy : y ∈ P) (hPath : x ∈ spreadCluster ω p y) (hP : P ⊆ S)
    (hClosed : ∀ u ∈ S, ∀ v, spreadOpened ω p u v → v ∈ S) : ω ∈ invasionEvent P x := by
  by_contra hn
  change ¬ ∃ n, x ∈ ordinaryPrimSites ω P n at hn
  push Not at hn
  have hGrow (n : ℕ) : ordinaryPrimSites ω P n ⊆ S ∧
      (ordinaryPrimSites ω P n).card = P.card + n := by
    induction n with
    | zero => exact ⟨hP, by simp [ordinaryPrimSites]⟩
    | succ n ih =>
      obtain ⟨u, hu, v, hv, huv, _⟩ := path_crosses
        (A := (ordinaryPrimSites ω P n : Set (Site d))) hPath
        (ordinaryPrimSites_mono ω P (Nat.zero_le n) hy) (hn n)
      obtain ⟨e, he⟩ := ordinaryPrimNext_exists (ω := ω) ⟨(u, v), hu, hv, huv.1⟩
      have hMin := ordinaryPrimNext_minimizes he
      have hOpen : spreadOpened ω p e.1 e.2 :=
        ⟨hMin.1.2.2, (hMin.2 (u, v) ⟨hu, hv, huv.1⟩).trans huv.2⟩
      rw [ordinaryPrimSites, he, Finset.card_insert_of_notMem hMin.1.2.1, ih.2]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hClosed _ (ih.1 hMin.1.1) _ hOpen, ih.1⟩, rfl⟩
  have hCard := Finset.card_le_card (hGrow (S.card + 1)).1
  rw [(hGrow (S.card + 1)).2] at hCard
  omega

/-- The entry edge into a new critical cluster is above the critical level.
At entry the previous sites have a closed frontier, so the invasion exhausts
the finite cluster using critical edges before another edge above that level. -/
private theorem invasion_exhausts_cluster {ω : SpreadWgt d R} {P K : Finset (Site d)}
    {x : Site d} {p : ℝ} (hCluster : spreadCluster ω p x = (K : Set (Site d)))
    (hDis : Disjoint P K) (hHit : ∃ n, (ordinaryPrimSites ω P n ∩ K).Nonempty) :
    ω ∈ invasionEvent P x := by
  have hNe : Nat.find hHit ≠ 0 := by
    intro hZero
    have hNow := Nat.find_spec hHit
    rw [hZero, ordinaryPrimSites] at hNow
    obtain ⟨v, hv⟩ := hNow
    exact Finset.disjoint_left.mp hDis (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  obtain ⟨n, hFirst⟩ := Nat.exists_eq_succ_of_ne_zero hNe
  let S := ordinaryPrimSites ω P n
  have hPrev : Disjoint S K := Finset.disjoint_left.mpr (fun v hv hvK =>
    Nat.find_min hHit (by omega : n < Nat.find hHit) ⟨v, Finset.mem_inter.mpr ⟨hv, hvK⟩⟩)
  have hNow : (ordinaryPrimSites ω P (n + 1) ∩ K).Nonempty := by
    simpa only [hFirst] using Nat.find_spec hHit
  cases he : ordinaryPrimNext ω S with
  | none =>
    have hSame : ordinaryPrimSites ω P (n + 1) = S := by
      rw [ordinaryPrimSites, show ordinaryPrimNext ω (ordinaryPrimSites ω P n) = none from he]
    rw [hSame] at hNow
    obtain ⟨v, hv⟩ := hNow
    exact (Finset.disjoint_left.mp hPrev (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).elim
  | some e =>
    have hNext : ordinaryPrimSites ω P (n + 1) = insert e.2 S := by
      rw [ordinaryPrimSites, show ordinaryPrimNext ω (ordinaryPrimSites ω P n) = some e from he]
    rw [hNext] at hNow
    obtain ⟨v, hv⟩ := hNow
    have heK : e.2 ∈ K := by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv).1 with rfl | hvS
      · exact (Finset.mem_inter.mp hv).2
      · exact (Finset.disjoint_left.mp hPrev hvS (Finset.mem_inter.mp hv).2).elim
    have hMin := ordinaryPrimNext_minimizes he
    have hFromX : e.2 ∈ spreadCluster ω p x := by rwa [hCluster]
    have hWeight : p < spreadWeight ω e.1 e.2 := by
      apply lt_of_not_ge
      intro hopen
      have hu : e.1 ∈ spreadCluster ω p x := hFromX.tail (spreadOpened_symm ⟨hMin.1.2.2, hopen⟩)
      have huK : e.1 ∈ K := by rwa [hCluster] at hu
      exact Finset.disjoint_left.mp hPrev hMin.1.1 huK
    have hClosed (u : Site d) (hu : u ∈ S ∪ K) (v : Site d) (huv : spreadOpened ω p u v) :
        v ∈ S ∪ K := by
      rcases Finset.mem_union.mp hu with huS | huK
      · by_cases hvS : v ∈ S
        · exact Finset.mem_union_left _ hvS
        · exact (hWeight.not_ge ((hMin.2 (u, v) ⟨huS, hvS, huv.1⟩).trans huv.2)).elim
      · have hxu : u ∈ spreadCluster ω p x := by rwa [hCluster]
        have hxv : v ∈ spreadCluster ω p x := hxu.tail huv
        rw [hCluster] at hxv
        exact Finset.mem_union_right _ hxv
    let : Std.Symm (spreadOpened ω p) := ⟨fun _ _ h => spreadOpened_symm h⟩
    have hToX : x ∈ spreadCluster ω p e.2 := symm hFromX
    have hReach := invasion_reaches_open_path (P := insert e.2 S) (Finset.mem_insert_self _ _)
      hToX (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ heK, Finset.subset_union_left⟩)
      hClosed
    obtain ⟨j, hj⟩ := hReach
    exact ⟨n + 1 + j, by rwa [ordinaryPrimSites_add, hNext]⟩

private def singleEntrance (P K : Finset (Site d)) (q : ℝ) : Set (SpreadWgt d R) :=
  {ω | ∃ e : SpreadBond d R, bondAcross e (P : Set (Site d)) K ∧ (ω e : ℝ) ≤ q}

/-- Mark the late contact bonds with fresh uniforms at most `b`. The marks
are independent of the exterior cluster, and every marked bond is open at `q`. -/
private theorem single_continuation_entrance {P G K : Finset (Site d)}
    (hG : G ⊆ P) (hK : (K : Set (Site d)) ⊆ (P : Set (Site d))ᶜ)
    (x : Site d) (b : unitInterval) (q : ℝ) (θ : SpreadWgt d R)
    (hThreshold : ∀ e : SpreadBond d R, bondAcross e (G : Set (Site d)) K → (θ e : ℝ) + (b : ℝ) ≤ q) :
    let C := exteriorEvent (R := R) P x K
    let law := captureContinuationLaw R P (fun _ => 0) θ
    markedContactWeight R G (K : Set (Site d)) b * (spreadLaw d R).real C ≤
      law.real (C ∩ singleEntrance P K q) := by
  let W := (P : Set (Site d))ᶜ
  let C := exteriorEvent (R := R) P x K
  let F := cubeBonds R W
  let I := contactBonds R G K
  have hGK : Disjoint G K := Finset.disjoint_left.mpr (fun u hu huK => hK huK (hG hu))
  have hDis : Disjoint (I : Set (SpreadBond d R)) F := by
    refine Set.disjoint_left.mpr fun e he hF => ?_
    obtain ⟨u, hu, huG⟩ := (contactBond_across (G := G) (K := K) he).1
    exact hF u hu (hG huG)
  have hC : MeasurableSet C := measurableSet_exteriorCluster_eq W x K
  have hCF : MeasurableSet[labelInfo F] C := by
    refine measurableSet_labelInfo hC (fun ω ω' he hw => ?_)
    change exteriorCriticalCluster ω' W x = _
    rwa [← exteriorCluster_stable he x]
  have hMass : (spreadLaw d R).real (markEvent I b ∩ C) =
      markedContactWeight R G (K : Set (Site d)) b * (spreadLaw d R).real C := by
    rw [spreadLaw_real_inter hDis (markEvent_info I b) hCF, markEvent_real, markedContactWeight_eq hGK]
  have hEntrance : MeasurableSet (singleEntrance (R := R) P K q) := by
    have hOpen (e : SpreadBond d R) : Measurable (fun ω : SpreadWgt d R => (ω e : ℝ) ≤ q) :=
      (continuous_subtype_val.measurable.comp (measurable_pi_apply e)).le' measurable_const
    exact (Measurable.exists fun e : SpreadBond d R => measurable_const.and (hOpen e)).setOf
  let f (fresh : SpreadWgt d R) : SpreadWgt d R := fun e => continueLabel P θ e (fresh e)
  have hf : Measurable f := (measurable_continueLabels (θ := fun _ => θ) measurable_const).comp
    (measurable_prodMk_left (x := θ))
  change _ ≤ (captureContinuationLaw R P (fun _ => 0) θ).real (C ∩ singleEntrance P K q)
  rw [← hMass, continuationLaw_eq_map, map_measureReal_apply hf (hC.inter hEntrance)]
  apply measureReal_mono (h₂ := measure_ne_top (spreadLaw d R) _)
  rintro fresh ⟨⟨e, he, hb⟩, hCluster⟩
  have hKeep : Set.EqOn fresh (f fresh) F := by
    intro a ha
    have hi : a ∉ cubeBonds R (P : Set (Site d)) := by
      intro hi
      obtain ⟨u, hu⟩ : ∃ u, u ∈ a.val := a.val.inductionOn fun u v => ⟨u, Sym2.mem_mk_left u v⟩
      exact ha u hu (hi u hu)
    have hNotFront : ¬ prefixFrontier a P := fun ⟨⟨u, hu, huP⟩, _⟩ => ha u hu huP
    simp only [f, continueLabel, ite_eq_right hi, ite_eq_right hNotFront]
  have hAcross := contactBond_across (G := G) (K := K) he
  obtain ⟨u, hu, huG⟩ := hAcross.1
  obtain ⟨v, hv, hvK⟩ := hAcross.2
  have hi : e ∉ cubeBonds R (P : Set (Site d)) := fun h => hK hvK (h v hv)
  have hFront : prefixFrontier e P := ⟨⟨u, hu, hG huG⟩, v, hv, hK hvK⟩
  refine ⟨?_, ⟨e, ⟨hFront.1, hAcross.2⟩, ?_⟩⟩
  · change exteriorCriticalCluster (f fresh) W x = _
    rwa [← exteriorCluster_stable hKeep x]
  · rw [show f fresh e = Icc.convexComb (θ e) 1 (fresh e) from by
          simp only [f, continueLabel, ite_eq_right hi, ite_eq_left hFront]]
    change (1 - (fresh e : ℝ)) * (θ e : ℝ) + (fresh e : ℝ) * 1 ≤ q
    change (fresh e : ℝ) ≤ (b : ℝ) at hb
    have hProd := mul_nonneg (fresh e).property.1 (θ e).property.1
    linarith [hThreshold e hAcross]

private theorem competing_for_one (competing : paperLemCompeting) (mf : MeanField d R)
    {Aq : ℝ} (hAq : 0 < Aq) : ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∀ (o : Site d) (P : Finset (Site d)),
      capturePrefix R P (box o ℓ) (1 / 2 * (ℓ : ℝ)) →
      ∀ θ : SpreadWgt d R, (∀ e, prefixFrontier e P → spreadPc d R ≤ θ e ∧ θ e < 1) →
      ∀ q : ℝ, (spreadPc d R : ℝ) < q → q ≤ (spreadPc d R : ℝ) + Aq / (ℓ : ℝ) ^ (2 : ℕ) →
      ∀ (K : Finset (Site d)), (K : Set (Site d)) ⊆ (P : Set (Site d))ᶜ → ∀ x : K,
        let law := captureContinuationLaw R P (fun _ => 0) θ
        let H := exteriorEvent (R := R) P x.val K ∩ singleEntrance P K q
        Real.exp (-C * (ℓ : ℝ) ^ (-4 : ℤ) * (P.card : ℝ)) * law.real H ≤
          law.real (H ∩ {ω | capturedByRim ω P K (cubeRim R (box o ℓ))}) := by
  obtain ⟨ℓ₀, hℓ₀, C, hC, hComp⟩ := competing d R mf (1 / 2) Aq (by norm_num) hAq
  refine ⟨ℓ₀, hℓ₀, C, hC, fun ℓ hℓ o P hP θ hθ q hq hq' K hK x => ?_⟩
  have hBoxes (i j : Fin 1) (hne : i ≠ j) : Disjoint (box o ℓ) (box o ℓ) :=
    (hne (Subsingleton.elim i j)).elim
  have hU : Finset.univ.biUnion (fun _ : Fin 1 => P) = P := by
    ext u
    simp
  have h := (hComp ℓ hℓ 1 le_rfl (by decide) (fun _ => o) (fun _ => P) hBoxes (fun _ => hP)
    (fun _ => 0) θ (hU.symm ▸ hθ) K (hU.symm ▸ hK) x q hq hq').2
  simpa [hU, exteriorEvent, singleEntrance] using h

/-- Sum over the possible finite exterior clusters of `x` under the original
product law. Their entrance and capture events give a lower bound on a visit. -/
private theorem single_continuation_lower {P G : Finset (Site d)} {x : Site d}
    (hx : x ∉ P) (hG : G ⊆ P)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    (θ : SpreadWgt d R) (b : unitInterval) (q a L : ℝ) (ha : 0 ≤ a)
    (hθ : ∀ e, prefixFrontier e P → spreadPc d R ≤ θ e ∧ θ e < 1)
    (hLate : ∀ e : SpreadBond d R, bondAcross e (G : Set (Site d)) (P : Set (Site d))ᶜ →
      (θ e : ℝ) + (b : ℝ) ≤ q) (rim : Set (Site d))
    (hComp : ∀ K : Finset (Site d), (K : Set (Site d)) ⊆ (P : Set (Site d))ᶜ → x ∈ K →
      let C := exteriorEvent (R := R) P x K ∩ singleEntrance P K q
      let law := captureContinuationLaw R P (fun _ => 0) θ
      a * law.real C ≤ law.real (C ∩ {ω | capturedByRim ω P K rim}))
    (hSoft : L ≤ ∫ ω, markedContactWeight R G
      (exteriorCriticalCluster ω (P : Set (Site d))ᶜ x) b ∂spreadLaw d R) :
    a * L ≤ (captureContinuationLaw R P (fun _ => 0) θ).real (invasionEvent P x) := by
  let μ := spreadLaw d R
  let law := captureContinuationLaw R P (fun _ => 0) θ
  let W := (P : Set (Site d))ᶜ
  let C (K : Finset (Site d)) := exteriorEvent (R := R) P x K
  let w (K : Set (Site d)) := markedContactWeight R G K (b : ℝ)
  let s (ω : SpreadWgt d R) := w (exteriorCriticalCluster ω W x)
  let f (K : Finset (Site d)) := (C K).indicator (fun _ => ENNReal.ofReal (w K))
  let A (K : Finset (Site d)) := C K ∩ invasionEvent (R := R) P x
  have hC (K) : MeasurableSet (C K) := measurableSet_exteriorCluster_eq W x K
  have hf (K) : Measurable (f K) := measurable_const.indicator (hC K)
  have hA (K) : MeasurableSet (A K) := (hC K).inter (measurableSet_invasionEvent P x)
  have hDis : Pairwise (fun K J => Disjoint (C K) (C J)) := by
    intro K J hne
    refine Set.disjoint_left.mpr fun ω hK hJ => hne (Finset.coe_injective ?_)
    exact (show exteriorCriticalCluster ω W x = (K : Set (Site d)) from hK).symm.trans hJ
  have hSum : ∀ᵐ ω ∂μ, ENNReal.ofReal (s ω) = ∑' K, f K ω := by
    filter_upwards [hFinite] with ω hω
    have hFin : (exteriorCriticalCluster ω W x).Finite := (hω x).subset fun _ hy =>
      Relation.ReflTransGen.mono (fun _ _ he => he.2.2) _ _ hy.2.2
    let K := hFin.toFinset
    have hωK : ω ∈ C K := hFin.coe_toFinset.symm
    rw [tsum_eq_single K (fun J hne => Set.indicator_of_notMem
      (fun hJ => Set.disjoint_left.mp (hDis hne) hJ hωK) _)]
    simp only [Set.indicator_of_mem hωK]
    change ENNReal.ofReal (w (exteriorCriticalCluster ω W x)) = ENNReal.ofReal (w (K : Set (Site d)))
    rw [hFin.coe_toFinset]
  have hs0 (ω) : 0 ≤ s ω := markedContactWeight_nonneg ..
  have hs1 (ω) : s ω ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr b.property.2) _)
  have hMeasSum : Measurable (fun ω => ∑' K, f K ω) := by
    simp_rw [ENNReal.tsum_eq_iSup_sum]
    exact .iSup fun J => J.measurable_fun_sum fun K _ => hf K
  have hInt : Integrable s μ := by
    refine (integrable_const (1 : ℝ)).mono' (hMeasSum.ennreal_toReal.aestronglyMeasurable.congr
      (hSum.mono fun ω hω => ?_)) (ae_of_all _ fun ω => (Real.norm_of_nonneg (hs0 ω)).trans_le (hs1 ω))
    change (∑' K, f K ω).toReal = s ω
    rw [← hω, ENNReal.toReal_ofReal (hs0 ω)]
  have hTerm (K : Finset (Site d)) : ENNReal.ofReal a * (∫⁻ ω, f K ω ∂μ) ≤ law (A K) := by
    rw [show (∫⁻ ω, f K ω ∂μ) = ENNReal.ofReal (w K) * μ (C K) from lintegral_indicator_const (hC K) _]
    have hLower : a * (w K * μ.real (C K)) ≤ law.real (A K) := by
      by_cases hNonempty : (C K).Nonempty
      · obtain ⟨ω, hω⟩ := hNonempty
        change exteriorCriticalCluster ω W x = (K : Set (Site d)) at hω
        have hKW : (K : Set (Site d)) ⊆ W := hω ▸ fun _ hy => hy.2.1
        have hxK : x ∈ K := by
          change x ∈ (K : Set (Site d))
          rw [← hω]
          exact ⟨hx, hx, .refl⟩
        have hEntry := single_continuation_entrance hG hKW x b q θ (fun e he => hLate e
          ⟨he.1, let ⟨v, hv, hvK⟩ := he.2; ⟨v, hv, hKW hvK⟩⟩)
        refine ((mul_le_mul_of_nonneg_left hEntry ha).trans (hComp K hKW hxK)).trans ?_
        apply ENNReal.toReal_mono (measure_ne_top law _) (measure_mono_ae ?_)
        filter_upwards [continuation_frontier_closed P θ hθ] with v hClosed hv
        have hvCluster : exteriorCriticalCluster v W x = (K : Set (Site d)) := hv.1.1
        have hFull := (exteriorCluster_eq_full hx hClosed).symm.trans hvCluster
        obtain ⟨n, hn, _⟩ := hv.2
        exact ⟨hv.1.1, invasion_exhausts_cluster hFull
          (Finset.disjoint_left.mpr fun u hu huK => hKW huK hu) ⟨n, hn⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hNonempty, measureReal_empty, mul_zero, mul_zero]
        exact measureReal_nonneg
    have h := ENNReal.ofReal_le_ofReal hLower
    rwa [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (markedContactWeight_nonneg ..),
      ofReal_measureReal (measure_ne_top μ _), ofReal_measureReal (measure_ne_top law _)] at h
  apply (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
  rw [ENNReal.ofReal_mul ha, ofReal_measureReal (measure_ne_top law _)]
  calc
    ENNReal.ofReal a * ENNReal.ofReal L ≤ ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (s ω) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hs0)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hSoft) _
    _ = ENNReal.ofReal a * ∑' K, ∫⁻ ω, f K ω ∂μ := by
      rw [lintegral_congr_ae hSum, lintegral_tsum fun K => (hf K).aemeasurable]
    _ ≤ ∑' K, law (A K) := by rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum hTerm
    _ = law (⋃ K, A K) := (measure_iUnion (fun K J hne =>
      (hDis hne).mono Set.inter_subset_left Set.inter_subset_left) hA).symm
    _ ≤ law (invasionEvent P x) := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)

/-- Extend the completed-record law from finite rectangles to the exterior
event that the continuation from the visited set reaches `x`. -/
private theorem single_record_continuation (completedLaw : paperLemCompletedLaw) (mf : MeanField d R)
    {o : Site d} {ℓ : ℝ} {m lambdaP n : ℕ} {P G : Finset (Site d)} {η energyBound β : ℝ}
    (hm : 1 ≤ m) (hLambda : 1 ≤ lambdaP) (hℓ : 0 ≤ ℓ) (hη : η ≤ 1)
    {A : Set (SpreadWgt d R)} (hA : MeasurableSet[labelInfo (cubeBonds R (P : Set (Site d)))ᶜ] A) :
    let H := completionStratum (R := R) o ℓ m lambdaP η energyBound β (n, P, G)
    let θ := historyThreshold (R := R) o ℓ m lambdaP n
    (spreadLaw d R).real (H ∩ A) =
      ∫ ω in H, (captureContinuationLaw R P (fun _ => 0) (θ ω)).real A ∂spreadLaw d R := by
  let μ := spreadLaw d R
  let H := completionStratum (R := R) o ℓ m lambdaP η energyBound β (n, P, G)
  let E := (cubeBonds R (P : Set (Site d)))ᶜ
  let θ := historyThreshold (R := R) o ℓ m lambdaP n
  let ν := continuationMixture (μ.restrict H) P θ
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hθ := measurable_historyThreshold (R := R) o ℓ m lambdaP n
  have hA' := labelInfo_le E A hA
  change μ.real (H ∩ A) = ∫ ω in H, (captureContinuationLaw R P (fun _ => 0) (θ ω)).real A ∂μ
  rw [← continuationMixture_apply (μ.restrict H) P hθ hA', inter_comm H A, ← measureReal_restrict_apply hA']
  apply congrArg ENNReal.toReal
  change μ.restrict H A = ν A
  apply eq_measure_on_labels (E := E) _ hA
  intro I hI B hB
  let J := Set.pi (↑I : Set (SpreadBond d R)) B
  have hJ : MeasurableSet J := MeasurableSet.pi I.countable_toSet hB
  apply (measureReal_eq_measureReal_iff (by finiteness) (measure_ne_top ν _)).mp
  change (μ.restrict H).real J = ν.real J
  rw [measureReal_restrict_apply hJ, inter_comm, continuationMixture_apply _ P hθ hJ]
  have hH := measurableSet_completionStratum (R := R) (o := o) (ℓ := ℓ) (m := m)
    (lambdaP := lambdaP) (energyBound := energyBound) (β := β) hη (n, P, G)
  obtain ⟨T, hT, hRep⟩ := completionStratum_record (R := R) (o := o) (ℓ := ℓ) (m := m)
    (lambdaP := lambdaP) (energyBound := energyBound) (β := β) hη (n, P, G)
  have hInfo : MeasurableSet[completionRecordInfo R o ℓ m lambdaP] H := by
    change MeasurableSet[completionRecordInfo R o ℓ m lambdaP]
      (completionStratum o ℓ m lambdaP η energyBound β (n, P, G))
    rw [hRep]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨T, hT, rfl⟩
  have hOutside (ω) (hω : ω ∈ H) : ∃ n, completionStep ω o ℓ m lambdaP = some n ∧
      ∀ e ∈ I, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {o} n := by
    refine ⟨n, hω.1.1, fun e he => ?_⟩
    have hExt : ¬ ∀ x ∈ e.val, x ∈ P := hI he
    push Not at hExt
    rwa [hω.2.1]
  change (spreadLaw d R).real (H ∩ {ω | ∀ e ∈ I, ω e ∈ B e}) = _
  rw [completedLaw d R mf o ℓ hℓ m lambdaP hm hLambda I B hB H hInfo hOutside]
  apply setIntegral_congr_fun hH
  intro ω hω
  change (∏ e ∈ I, ((volume : Measure unitInterval).map
      (Icc.convexComb (completionThreshold ω o ((completionStep ω o ℓ m lambdaP).getD 0) e) 1)).real
        (B e)) = (captureContinuationLaw R P (fun _ => 0) (θ ω)).real (Set.pi (↑I) B)
  rw [continuationLaw_rectangle P (θ ω) I B hB]
  simp only [hω.1.1, Option.getD_some]
  apply Finset.prod_congr rfl
  intro e he
  have hExt : e ∉ cubeBonds R (P : Set (Site d)) := hI he
  have hThreshold : θ ω e = completionThreshold ω o n e := recordedThreshold_eq hω.1.1 e
  have hLabel : continueLabel P (θ ω) e = Icc.convexComb (completionThreshold ω o n e) 1 := by
    by_cases hFront : prefixFrontier e P
    · funext u
      simp only [continueLabel, ite_eq_right hExt, ite_eq_left hFront, hThreshold]
    · have hZero : completionThreshold ω o n e = 0 := by
        rw [completionThreshold, hω.2.1, ite_eq_right hFront]
      funext u
      simp only [continueLabel, ite_eq_right hExt, ite_eq_right hFront, hZero, Icc.convexComb_zero_one]
  rw [map_measureReal_apply (Icc.continuous_convexComb _ _).measurable (hB e he), hLabel]

private theorem fixed_path_invasion_positive (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    (x : Site d) : 0 < (spreadLaw d R).real (invasionEvent {0} x) := by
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
  have hLe : (spreadLaw d R).real A ≤ (spreadLaw d R).real (invasionEvent {0} x) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hFinite] with ω hFin hA'
    let S := (hFin 0).toFinset
    have h0 : (0 : Site d) ∈ S := (hFin 0).mem_toFinset.mpr .refl
    refine invasion_reaches_open_path (Finset.mem_singleton_self 0) (hI ω hA')
      (Finset.singleton_subset_iff.mpr h0) (fun u hu v huv => ?_)
    exact (hFin 0).mem_toFinset.mpr (((hFin 0).mem_toFinset.mp hu).tail huv)
  exact (hA.symm ▸ pow_pos (spreadPc_pos mf) I.card).trans_le hLe

private theorem bounded_invasionLower (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite)
    (r₀ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ x : Site d, rad x ≤ r₀ →
      c * k 4 x ≤ (spreadLaw d R).real (invasionEvent {0} x) := by
  obtain ⟨z, _, hMin⟩ := Set.exists_min_image (box (0 : Site d) r₀)
    (fun x => (spreadLaw d R).real (invasionEvent {0} x)) (box_finite 0 r₀) ⟨0, by simp [box, rad]⟩
  have hz := fixed_path_invasion_positive mf hFinite z
  refine ⟨_, hz, fun x hx => ?_⟩
  have hDim : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by have := mf.dim_gt_six; omega)
  have hK : k 4 x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (sub_nonpos.mpr hDim)
  exact (mul_le_of_le_one_right hz.le hK).trans (hMin x (by simpa [box] using hx))

private theorem invasion_power_comparison {d : ℕ} {r m cm : ℝ} (hr : 0 < r)
    (hm : cm * r ^ (4 : ℕ) ≤ m) :
    cm * r ^ (4 - (d : ℝ)) ≤ r ^ (-2 : ℤ) * m * r ^ (2 - (d : ℝ)) := by
  calc
    _ = r ^ (-2 : ℤ) * (cm * r ^ (4 : ℕ)) * r ^ (2 - (d : ℝ)) := by
      rw [show (4 - (d : ℝ)) = ((2 : ℕ) : ℝ) + (2 - (d : ℝ)) by norm_num; ring,
        Real.rpow_add hr, Real.rpow_natCast, zpow_neg]
      field_simp
    _ ≤ _ := by gcongr

private theorem invasionLower_large (completedLaw : paperLemCompletedLaw)
    (location : paperLemCompletedLocation) (prefixBound : paperLemCompletedPrefix)
    (oneSoft : paperLemOneSoftSet) (competing : paperLemCompeting) (mf : MeanField d R)
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ z, (spreadCluster ω (spreadPc d R : ℝ) z).Finite) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ x : Site d, r₀ ≤ rad x →
      c * k 4 x ≤ (spreadLaw d R).real (invasionEvent {0} x) := by
  obtain ⟨lambdaP, hLambdaP, ε, hε, hLocation⟩ := location d R mf
  obtain ⟨energyBound, hEnergy, cHist, hHist, hPrefix⟩ :=
    prefixBound d R mf lambdaP ε hLambdaP hε hLocation
  let lambdaStar := max (lambdaP : ℝ) (max energyBound 1)
  have hLambda : (lambdaP : ℝ) ≤ lambdaStar := le_max_left _ _
  have hEnergyStar : energyBound ≤ lambdaStar := (le_max_left _ _).trans (le_max_right _ _)
  have hStar : 1 ≤ lambdaStar := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨η₀, hη₀, cSoft, hcSoft, hSoft⟩ := oneSoft d R mf lambdaStar hStar
  let η := min η₀ (1 / 8)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hηOne : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hηSmall : η < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨β, hβ, ℓHist, _, hHistory⟩ := hPrefix η hη hηSmall
  let cm := ε / (2 * 16 ^ (4 : ℕ))
  have hcm : 0 < cm := by dsimp [cm]; positivity
  have hcmε : cm ≤ ε := div_le_self hε.le (by norm_num)
  obtain ⟨rSoft, hrSoftOne, hSoft⟩ := hSoft cm ε hcm hcmε η hη (min_le_left _ _)
  let β' := β / Real.sqrt cm
  let Aq := β' + 1
  have hAq : 0 < Aq := by dsimp [Aq, β']; positivity
  obtain ⟨ℓCapture, hℓCapture, C, hC, hCompeting⟩ := competing_for_one competing mf hAq
  let a := Real.exp (-C * ((lambdaP : ℝ) * ε))
  have ha : 0 < a := Real.exp_pos _
  have hpc := spreadPc_lt_one mf hFinite
  have hWeights : ∀ᵐ ω ∂spreadLaw d R, ∀ e, ω e < 1 := by
    apply spreadLaw_coordinate_ae (fun u => u < 1)
    have h : ∀ᵐ u ∂(volume : Measure unitInterval), u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [h] with u hu
    change (u : ℝ) < 1
    exact lt_of_le_of_ne u.property.2 (fun h => hu (Subtype.ext h))
  let r₀ := max rSoft (16 * max (max ℓCapture ⌈ℓHist⌉₊) (max 1 ⌈2 / ε⌉₊))
  refine ⟨a * cSoft * cm * cHist, by positivity, r₀, fun x hx => ?_⟩
  let r := (rad x : ℝ)
  let ℓ := rad x / 8
  let m := completionSize ε (ℓ : ℝ)
  have hrSoft : rSoft ≤ rad x := (le_max_left _ _).trans hx
  have hrOne : 1 ≤ r := by
    change (1 : ℝ) ≤ (rad x : ℝ)
    exact_mod_cast hrSoftOne.trans hrSoft
  have hr : 0 < r := zero_lt_one.trans_le hrOne
  have hLarge : 16 * max (max ℓCapture ⌈ℓHist⌉₊) (max 1 ⌈2 / ε⌉₊) ≤ rad x :=
    (le_max_right _ _).trans hx
  have hℓ : ℓCapture ≤ ℓ := by dsimp [ℓ]; omega
  have hℓHist : ℓHist ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [ℓ]; omega))
  have hℓPos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr (hℓCapture.trans hℓ)
  have hℓr : (ℓ : ℝ) ≤ r := Nat.cast_le.mpr (Nat.div_le_self _ _)
  obtain ⟨hm, hmLower, hmUpper⟩ := completionSize_comparison hε
    ((Nat.mul_le_mul_left 16 (le_max_right (max ℓCapture ⌈ℓHist⌉₊) _)).trans hLarge)
  have hSizeUpper : (m : ℝ) ≤ ε * (ℓ : ℝ) ^ (4 : ℕ) := Nat.floor_le (by positivity)
  have hHalfRadius : ⌊(ℓ : ℝ) / 2⌋₊ ≤ ⌊r / 10⌋₊ := by
    have hℓ8 : (ℓ : ℝ) * 8 ≤ r := by
      dsimp only [r]
      exact_mod_cast (show ℓ * 8 ≤ rad x by dsimp [ℓ]; omega)
    exact Nat.floor_mono (by linarith)
  let b : unitInterval := ⟨r ^ (-2 : ℤ), by
    rw [zpow_neg]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hrOne)⟩⟩
  let q := (spreadPc d R : ℝ) + Aq * (b : ℝ)
  have hb : 0 < (b : ℝ) := zpow_pos hr _
  have hq : (spreadPc d R : ℝ) < q := lt_add_of_pos_right _ (mul_pos hAq hb)
  have hqUpper : q ≤ (spreadPc d R : ℝ) + Aq / (ℓ : ℝ) ^ (2 : ℕ) := by
    dsimp only [q, b]
    rw [zpow_neg, ← div_eq_mul_inv]
    gcongr
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hℓr 2
  have hThresholdSize : β / Real.sqrt m ≤ β' * (b : ℝ) := threshold_scale hr hcm hβ.le hmLower
  let μ := spreadLaw d R
  let H := goodCompletion (R := R) (0 : Site d) (ℓ : ℝ) m lambdaP η energyBound β
  have hHistoryMass : cHist ≤ μ.real H := hHistory ℓ hℓHist 0
  let Hs (s : CompletionShape d) := completionStratum (R := R) (0 : Site d) (ℓ : ℝ)
    m lambdaP η energyBound β s
  have hHs (s : CompletionShape d) : MeasurableSet (Hs s) := measurableSet_completionStratum hηOne s
  have hDis : Pairwise (fun s t => Disjoint (Hs s) (Hs t)) := fun _ _ hne =>
    Set.disjoint_left.mpr (fun _ hs ht => hne (completionStratum_unique hs ht))
  let L := cSoft * (b : ℝ) * (m : ℝ) * r ^ (2 - (d : ℝ))
  have hL : 0 < L := by dsimp only [L]; positivity
  have hFiber (s : CompletionShape d) :
      (a * L) * μ.real (Hs s) ≤ μ.real (Hs s ∩ invasionEvent {0} x) := by
    rcases s with ⟨n, P, G⟩
    let s : CompletionShape d := (n, P, G)
    change (a * L) * μ.real (Hs s) ≤ μ.real (Hs s ∩ invasionEvent {0} x)
    by_cases hNonempty : (Hs s).Nonempty
    · obtain ⟨past, hpast⟩ := hNonempty
      have hHalf : (P : Set (Site d)) ⊆ box 0 ⌊(ℓ : ℝ) / 2⌋₊ := hpast.2.1 ▸ hpast.1.2.1
      have hBox : (P : Set (Site d)) ⊆ box 0 ⌊r / 10⌋₊ := fun u hu => (hHalf hu).trans hHalfRadius
      have hxP : x ∉ P := by
        intro hxP
        have hxr : rad x ≤ ⌊r / 10⌋₊ := by simpa [box] using hBox hxP
        have hFloor : (⌊r / 10⌋₊ : ℝ) ≤ r / 10 := Nat.floor_le (by positivity)
        have : r ≤ r / 10 := (Nat.cast_le.mpr hxr).trans hFloor
        linarith
      have hPref := halfCube_capturePrefix hpast.2.1 hHalf
      have hBounds := completionStratum_softSetBounds hpast hη.le hLambda hEnergyStar
      have hSoftBound : L ≤ ∫ ω, markedContactWeight R G
          (exteriorCriticalCluster ω (P : Set (Site d))ᶜ x) b ∂μ :=
        hSoft x hrSoft m hmLower hmUpper P G hBox hBounds
      let A := invasionEvent (R := R) P x
      let θ := historyThreshold (R := R) (0 : Site d) (ℓ : ℝ) m lambdaP n
      have hAPos (ω : SpreadWgt d R) (hw : ω ∈ Hs s) (hω : ∀ e, ω e < 1) :
          a * L ≤ (captureContinuationLaw R P (fun _ => 0) (θ ω)).real A := by
        have hEq (e : SpreadBond d R) : θ ω e = completionThreshold ω 0 n e :=
          recordedThreshold_eq hw.1.1 e
        have hθ (e : SpreadBond d R) (he : prefixFrontier e P) : spreadPc d R ≤ θ ω e ∧ θ ω e < 1 := by
          rw [hEq]
          exact completionThreshold_bounds hw.1.1 hpc hω (hw.2.1.symm ▸ he)
        have hLate (e : SpreadBond d R) (he : bondAcross e (G : Set (Site d)) (P : Set (Site d))ᶜ) :
            (θ ω e : ℝ) + (b : ℝ) ≤ q := by
          have hh := hw.2.2.2.2 e he
          rw [hEq]
          dsimp only [q, Aq]
          linarith
        have hCard : (P.card : ℝ) ≤ ((lambdaP : ℝ) * ε) * (ℓ : ℝ) ^ (4 : ℕ) := by
          have hSize : (P.card : ℝ) ≤ (lambdaP : ℝ) * (m : ℝ) := by
            rw [← hw.2.1]
            exact_mod_cast hw.1.2.2.2
          rw [mul_assoc]
          exact hSize.trans (mul_le_mul_of_nonneg_left hSizeUpper (Nat.cast_nonneg _))
        have hExponent : (ℓ : ℝ) ^ (-4 : ℤ) * (P.card : ℝ) ≤ (lambdaP : ℝ) * ε := by
          have h := mul_le_mul_of_nonneg_left hCard (zpow_pos hℓPos (-4 : ℤ)).le
          have heq : (ℓ : ℝ) ^ (-4 : ℤ) * (((lambdaP : ℝ) * ε) * (ℓ : ℝ) ^ (4 : ℕ)) =
              (lambdaP : ℝ) * ε := by
            rw [zpow_neg]
            field_simp
          exact h.trans_eq heq
        have hFactor : a ≤ Real.exp (-C * (ℓ : ℝ) ^ (-4 : ℤ) * (P.card : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h := mul_le_mul_of_nonneg_left hExponent hC.le
          linarith
        apply single_continuation_lower hxP hBounds.1 hFinite (θ ω) b q a L ha.le hθ hLate
          (cubeRim R (box 0 ℓ)) _ hSoftBound
        intro K hK hxK
        exact (mul_le_mul_of_nonneg_right hFactor measureReal_nonneg).trans
          (hCompeting ℓ hℓ 0 P hPref (θ ω) hθ q hq hqUpper K hK ⟨x, hxK⟩)
      have hA := invasionEvent_exterior (R := R) P x
      have hmA := labelInfo_le (cubeBonds R (P : Set (Site d)))ᶜ A hA
      have hRestrict : ∀ᵐ ω ∂μ.restrict (Hs s),
          a * L ≤ (captureContinuationLaw R P (fun _ => 0) (θ ω)).real A := by
        filter_upwards [ae_restrict_mem (hHs s), ae_restrict_of_ae hWeights] with ω hw hω
        exact hAPos ω hw hω
      have hIntegral := integral_mono_ae (integrable_const (a * L))
        (integrable_continuation_real (μ.restrict (Hs s)) P (measurable_historyThreshold ..) hmA) hRestrict
      change ∫ ω in Hs s, a * L ∂μ ≤ _ at hIntegral
      rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real (Hs s))] at hIntegral
      have hRecord := single_record_continuation completedLaw mf (o := (0 : Site d)) (n := n) (G := G)
        (energyBound := energyBound) (β := β) hm hLambdaP (Nat.cast_nonneg ℓ) hηOne hA
      have hEvent : μ.real (Hs s ∩ A) ≤ μ.real (Hs s ∩ invasionEvent {0} x) := by
        apply measureReal_mono (h₂ := measure_ne_top μ _)
        rintro ω ⟨hw, j, hj⟩
        exact ⟨hw, n + j, by rwa [ordinaryPrimSites_add, hw.2.1]⟩
      exact (hIntegral.trans_eq hRecord.symm).trans hEvent
    · rw [Set.not_nonempty_iff_eq_empty.mp hNonempty, Set.empty_inter, measureReal_empty, mul_zero]
  have hLower := real_bound_across_partition μ (mul_nonneg ha.le hL.le) hHs
    (measurableSet_invasionEvent {0} x) hDis hFiber
  change (a * L) * μ.real (⋃ s, Hs s) ≤ _ at hLower
  rw [← goodCompletion_eq_iUnion] at hLower
  have hDim : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by have := mf.dim_gt_six; omega)
  have hKernel : k 4 x ≤ r ^ (4 - (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hr (by dsimp [r]; linarith) (sub_nonpos.mpr hDim)
  have hPow := invasion_power_comparison (d := d) hr hmLower
  calc
    _ ≤ (a * cSoft * cm * cHist) * r ^ (4 - (d : ℝ)) := mul_le_mul_of_nonneg_left hKernel (by positivity)
    _ = a * cSoft * (cm * r ^ (4 - (d : ℝ))) * cHist := by ring
    _ ≤ (a * L) * cHist := by
      have h := mul_le_mul_of_nonneg_left hPow (mul_nonneg ha.le hcSoft.le)
      simpa only [L, b, mul_assoc] using mul_le_mul_of_nonneg_right h hHist.le
    _ ≤ (a * L) * μ.real H := mul_le_mul_of_nonneg_left hHistoryMass (by positivity)
    _ ≤ _ := hLower

/-- The invasion lower bound (paper lines 2995–3028). The completion parameters
come from Result 28 (lines 2504–2509, invoked at line 2552). Result 27
(lines 2485–2491) supplies the conditional law used at lines 3010–3016. -/
theorem invasionLower_of_inputs :
    paperLemPercolationInputs → paperLemCompletedPrefix → paperLemOneSoftSet →
    paperLemCompeting → paperLemCompletedLaw → paperLemCompletedLocation → paperPropInvasionLower := by
  intro percolation prefixBound oneSoft competing completedLaw location d R mf
  have hFinite := criticalFiniteness_of_percolationInputs percolation d R mf
  obtain ⟨cLarge, hLarge, r₀, hFar⟩ :=
    invasionLower_large completedLaw location prefixBound oneSoft competing mf hFinite
  obtain ⟨cSmall, hSmall, hNear⟩ := bounded_invasionLower mf hFinite r₀
  refine ⟨min cLarge cSmall, lt_min hLarge hSmall, fun x => ?_⟩
  have hK : 0 ≤ k 4 x := Real.rpow_nonneg (by positivity) _
  rcases le_total r₀ (rad x) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hK).trans (hFar x h)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hK).trans (hNear x h)

end MSF.Highdim

end
