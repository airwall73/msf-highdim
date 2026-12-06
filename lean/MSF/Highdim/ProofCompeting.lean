import MSF.Highdim.ProofTwoSoftSets
import MSF.Highdim.ProofLocalTests
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Result 32 of the manuscript, capture of a prescribed exterior cluster. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox coe_finiteBox card_finiteBox)
open scoped BigOperators Classical

open private bondAcross captureContinuationLaw capturePrefix capturedByRim cubeRim
  exteriorCriticalCluster ordinaryPrimNext ordinaryPrimSites prefixFrontier
  from MSF.Highdim.StatementsB
open private ordinaryEligible ordinaryPrimNext_exists ordinaryPrimNext_minimizes
  ordinaryPrimSites_mono cubeBonds labelInfo labelInfo_le measurableSet_labelInfo
  measurableSet_exteriorCluster_eq measurable_capturedByRim spreadLaw_probability
  spreadLaw_real_inter spreadWeight_eq_label rectangle_real
  from MSF.Highdim.ProofForestLower
open private criticalCluster_stable from MSF.Highdim.ProofLocal
open private armEvent armEvent_subset_hitEvent center_mem_box critical_exit_mass div_sq_le_of_le_mul
  hitEvent hitEvent_labelInfo hitEvent_subset_arm hit_sprinkling near_arm
  from MSF.Highdim.ProofLocalTests
open private spreadPc_lt_one_of_meanField from MSF.Highdim.ProofPropPoint
open private rad_le_of_spreadAdj rad_triangle from MSF.Highdim.ProofDyadicDensity
open private rad_sub_rev from MSF.Highdim.ProofExploration
open private ports mem_ports Port contactCandidates from MSF.Highdim.ProofTwoSoftSets

attribute [local instance] spreadLaw_probability

variable {d R : ℕ}

private abbrev remaining (U K : Finset (Site d)) : Set (Site d) :=
  (U : Set (Site d))ᶜ \ (K : Set (Site d))

private abbrev rimTest (R : ℕ) (U K : Finset (Site d)) (Q : Set (Site d)) (q : ℝ)
    (y : Site d) : Set (SpreadWgt d R) :=
  hitEvent R (remaining U K ∩ Q) (cubeRim R Q) q y

private def portBond {P : Finset (Site d)} {D : Set (Site d)} (a : Port R P D) :
    SpreadBond d R :=
  ⟨s(a.val.1, a.val.2), (mem_ports.mp a.property).2.2⟩

private theorem ports_card_le (P : Finset (Site d)) (D : Set (Site d)) :
    (ports R P D).card ≤ P.card * (2 * R + 1) ^ d := by
  unfold ports contactCandidates
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans
    (by simp only [Finset.product_eq_sprod, Finset.card_product, card_finiteBox, le_refl]))

private theorem prefix_off_rim {P : Finset (Site d)} {Q : Set (Site d)} {b : ℝ}
    (hP : capturePrefix R P Q b) (hRb : (R : ℝ) < b) :
    (P : Set (Site d)) ⊆ Q \ cubeRim R Q := by
  intro u hu
  refine ⟨hP.1 hu, ?_⟩
  rintro ⟨_, v, hv, ha⟩
  exact (hRb.trans_le (hP.2.2 u hu v hv)).not_ge
    (Nat.cast_le.mpr (rad_le_of_spreadAdj ha))

private theorem rim_distance {P : Finset (Site d)} {Q : Set (Site d)} {b : ℝ}
    (hP : capturePrefix R P Q b) {u y z : Site d} (hu : u ∈ P)
    (huy : spreadAdj R u y) (hz : z ∈ cubeRim R Q) :
    b - 2 * (R : ℝ) ≤ (rad (z - y) : ℝ) := by
  obtain ⟨_, v, hv, hzv⟩ := hz
  have h₁ := rad_triangle u y v
  have h₂ := rad_triangle y z v
  rw [rad_sub_rev y z] at h₂
  have huy' : (rad (u - y) : ℝ) ≤ R := Nat.cast_le.mpr (rad_le_of_spreadAdj huy)
  have hzv' : (rad (z - v) : ℝ) ≤ R := Nat.cast_le.mpr (rad_le_of_spreadAdj hzv)
  linarith only [hP.2.2 u hu v hv, h₁, h₂, huy', hzv']

/-- An open entrance supplies a candidate at every step before the target is hit.
The closed rim contacts confine those steps to a finite region. Lines 2841–2849. -/
private theorem capture_of_region {ω : SpreadWgt d R} {q : ℝ}
    {P K B : Finset (Site d)} {T rim : Set (Site d)}
    (hP : (P : Set (Site d)) ⊆ T) (hB : T ⊆ B) (hRim : Disjoint T rim)
    (hStep : ∀ ⦃u v⦄, u ∈ T → spreadOpened ω q u v → v ∈ T ∨ v ∈ K)
    {a b : Site d} (ha : a ∈ P) (hb : b ∈ K) (hOpen : spreadOpened ω q a b)
    (hPK : Disjoint (P : Set (Site d)) K) : capturedByRim ω P K rim := by
  by_contra hCapture
  let seen := ordinaryPrimSites ω P
  have hInvariant (n : ℕ) : (seen n : Set (Site d)) ⊆ T ∧
      Disjoint (seen n : Set (Site d)) K ∧ n ≤ (seen n).card := by
    induction n with
    | zero => exact ⟨hP, hPK, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨hIn, hAvoid, hCard⟩ := ih
      have hEligible : ordinaryEligible R (seen n) (a, b) :=
        ⟨ordinaryPrimSites_mono ω P (Nat.zero_le n) ha,
          fun hv => Set.disjoint_left.mp hAvoid hv hb, hOpen.1⟩
      obtain ⟨e, he⟩ := ordinaryPrimNext_exists (ω := ω) ⟨_, hEligible⟩
      have hMin := ordinaryPrimNext_minimizes he
      have hNext : seen (n + 1) = insert e.2 (seen n) := by
        change (match ordinaryPrimNext ω (seen n) with
          | some f => insert f.2 (seen n)
          | none => seen n) = _
        rw [he]
      have hAvoidNext : Disjoint (seen (n + 1) : Set (Site d)) K := by
        refine Set.disjoint_left.mpr fun v hv hvK => hCapture ⟨n + 1, ⟨v, Finset.mem_inter.mpr
          ⟨hv, hvK⟩⟩, fun j hj => hRim.mono_left ?_⟩
        exact fun z hz => hIn (ordinaryPrimSites_mono ω P (Nat.lt_succ_iff.mp hj) hz)
      have heT : e.2 ∈ T :=
        (hStep (hIn hMin.1.1) ⟨hMin.1.2.2, (hMin.2 _ hEligible).trans hOpen.2⟩).resolve_right
          (fun hv => Set.disjoint_left.mp hAvoidNext (by rw [hNext]; simp) hv)
      refine ⟨?_, hAvoidNext, ?_⟩
      · intro v hv
        rw [hNext] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact heT
        · exact hIn hv
      · rw [hNext, Finset.card_insert_of_notMem hMin.1.2.1]
        exact Nat.succ_le_succ hCard
  obtain ⟨hIn, _, hCard⟩ := hInvariant (B.card + 1)
  exact (Nat.not_succ_le_self B.card) (hCard.trans (Finset.card_le_card (hIn.trans hB)))

private theorem open_between {ω : SpreadWgt d R} {q : ℝ} {P K : Finset (Site d)}
    (hPK : Disjoint (P : Set (Site d)) K) {e : SpreadBond d R}
    (he : bondAcross e (P : Set (Site d)) K) (hle : (ω e : ℝ) ≤ q) :
    ∃ a ∈ P, ∃ b ∈ K, spreadOpened ω q a b := by
  obtain ⟨⟨a, ha, haP⟩, b, hb, hbK⟩ := he
  have hab : a ≠ b := fun h => Set.disjoint_left.mp hPK (h ▸ haP) hbK
  have hEq := (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩
  have hAdj : spreadAdj R a b := by
    simpa only [hEq, SimpleGraph.mem_edgeSet, spreadGraph] using e.property
  refine ⟨a, haP, b, hbK, hAdj, ?_⟩
  rw [spreadWeight_eq_label ω hAdj, show (⟨s(a, b), hAdj⟩ : SpreadBond d R) = e from
    Subtype.ext hEq.symm]
  exact hle

private theorem capture_of_rim_edges {ι : Type*} [Fintype ι] {ω : SpreadWgt d R}
    {q : ℝ} (P : ι → Finset (Site d)) (Q : ι → Set (Site d)) (K : Finset (Site d))
    (hBoxes : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hP : ∀ i, (P i : Set (Site d)) ⊆ Q i \ cubeRim R (Q i))
    {i : ι} {B : Finset (Site d)} (hB : Q i ⊆ B) :
    let U := Finset.univ.biUnion P
    (K : Set (Site d)) ⊆ (U : Set (Site d))ᶜ →
    (∀ a : Port R (P i) (remaining U K ∩ Q i),
      ω ∈ rimTest R U K (Q i) q a.val.2 → q < (ω (portBond a) : ℝ)) →
    (∃ e, bondAcross e (P i : Set (Site d)) K ∧ (ω e : ℝ) ≤ q) →
    capturedByRim ω (P i) K (cubeRim R (Q i)) := by
  dsimp only
  let U := Finset.univ.biUnion P
  intro hK hClosed hEntrance
  let D := remaining U K ∩ Q i
  let S := {y | ω ∈ rimTest R U K (Q i) q y}
  let T := (P i : Set (Site d)) ∪ (D \ S)
  have hPK : Disjoint (P i : Set (Site d)) K := Set.disjoint_left.mpr fun u hu huK =>
    hK huK (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hu⟩)
  obtain ⟨e, he, heq⟩ := hEntrance
  obtain ⟨a, ha, b, hb, hab⟩ := open_between hPK he heq
  have hInside : T ⊆ Q i \ cubeRim R (Q i) := by
    rintro u (hu | ⟨hu, huS⟩)
    · exact hP i hu
    · exact ⟨hu.2, fun huR => huS ⟨u, huR, hu, hu, .refl⟩⟩
  refine capture_of_region (T := T) (B := B) (subset_union_left)
    (fun _ hu => hB (hInside hu).1) (Set.disjoint_left.mpr fun _ hu => (hInside hu).2)
    ?_ ha hb hab hPK
  intro u v hu huv
  by_cases hvK : v ∈ K
  · exact Or.inr hvK
  left
  have hvQ : v ∈ Q i := by
    by_contra hvQ
    exact (hInside hu).2 ⟨(hInside hu).1, v, hvQ, huv.1⟩
  by_cases hvU : v ∈ U
  · obtain ⟨j, _, hvP⟩ := Finset.mem_biUnion.mp hvU
    have hji : j = i := by
      by_contra hji
      exact Set.disjoint_left.mp (hBoxes j i hji) (hP j hvP).1 hvQ
    exact Or.inl (hji ▸ hvP)
  have hvD : v ∈ D := ⟨⟨hvU, hvK⟩, hvQ⟩
  refine Or.inr ⟨hvD, ?_⟩
  intro hvS
  rcases hu with huP | ⟨huD, huS⟩
  · let f : Port R (P i) D := ⟨(u, v), mem_ports.mpr ⟨huP, hvD, huv.1⟩⟩
    apply (hClosed f hvS).not_ge
    change (ω (⟨s(u, v), huv.1⟩ : SpreadBond d R) : ℝ) ≤ q
    rw [← spreadWeight_eq_label ω huv.1]
    exact huv.2
  · obtain ⟨z, hz, _, hzD, hp⟩ := hvS
    exact huS ⟨z, hz, huD, hzD, (Relation.ReflTransGen.single ⟨huD, hvD, huv⟩).trans hp⟩

private theorem labelInfo_mono {A B : Set (SpreadBond d R)} (h : A ⊆ B) :
    labelInfo A ≤ labelInfo B := by
  unfold labelInfo
  exact iSup₂_le fun e he => le_iSup_of_le e (le_iSup_of_le (h he) le_rfl)

private theorem exp_neg_twice_le {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, ← one_div,
    div_le_iff₀ (Real.exp_pos _)]
  have hProd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * t))
    (show 0 ≤ 1 - t by linarith)
  have hSmall := mul_nonneg ht (show 0 ≤ 1 - 2 * t by linarith)
  nlinarith only [hProd, hSmall]

/-- Expose the finitely many rim tests, then close the incident marked edges.
The weights of the resulting partition sum to one, and the mean of its
cardinality is the sum of the individual test probabilities. Lines 2821–2838. -/
private theorem closed_contacts_bound {ι : Type*} [Fintype ι] (bond : ι → SpreadBond d R)
    {E : Set (SpreadBond d R)} (hBond : ∀ i, bond i ∉ E)
    (test : ι → Set (SpreadWgt d R)) (hTest : ∀ i, MeasurableSet[labelInfo E] (test i))
    (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) {p : ℝ}
    (hProb : ∀ i, (spreadLaw d R).real (test i) ≤ p) :
    Real.exp (-2 * (t : ℝ) * p * (Fintype.card ι : ℝ)) ≤
      (spreadLaw d R).real {ω | ∀ i, ω ∈ test i → t < ω (bond i)} := by
  let μ := spreadLaw d R
  let tested (ω : SpreadWgt d R) := Finset.univ.filter fun i => ω ∈ test i
  let fiber (S : Finset ι) := {ω | tested ω = S}
  let w (S : Finset ι) := μ.real (fiber S)
  let closed (S : Finset ι) : Set (SpreadWgt d R) :=
    Set.pi (↑(S.image bond) : Set (SpreadBond d R)) (fun _ => Ioi t)
  have hMem (ω : SpreadWgt d R) (i : ι) : i ∈ tested ω ↔ ω ∈ test i := by
    simp [tested]
  have hFiber (S : Finset ι) : MeasurableSet[labelInfo E] (fiber S) := by
    have he : fiber S = ⋂ i, if i ∈ S then test i else (test i)ᶜ := by
      ext ω
      simp only [fiber, mem_ofPred_eq, Finset.ext_iff, hMem, mem_iInter]
      exact forall_congr' fun i => by by_cases hi : i ∈ S <;> simp [hi]
    rw [he]
    exact .iInter fun i => by split <;> first | exact hTest i | exact (hTest i).compl
  have hDis : Pairwise fun S T => Disjoint (fiber S) (fiber T) := by
    intro S T hne
    exact Set.disjoint_left.mpr fun ω (hS : tested ω = S) (hT : tested ω = T) =>
      hne (hS.symm.trans hT)
  have hNorm : (∑ S : Finset ι, w S) = 1 := by
    have hUnion : ⋃ S : Finset ι, fiber S = univ := by
      exact eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨tested ω, rfl⟩
    dsimp only [w]
    rw [← measureReal_iUnion_fintype hDis (fun S => labelInfo_le E _ (hFiber S)),
      hUnion, probReal_univ]
  have hTestMass (i : ι) : (∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), w S) =
      μ.real (test i) := by
    have hUnion : (⋃ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), fiber S) = test i := by
      ext ω
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, fiber, mem_ofPred_eq]
      exact ⟨fun ⟨S, hi, hS⟩ => (hMem ω i).mp (hS.symm ▸ hi),
        fun hi => ⟨tested ω, (hMem ω i).mpr hi, rfl⟩⟩
    dsimp only [w]
    rw [← measureReal_biUnion_finset (fun _ _ _ _ hne => hDis hne)
      (fun S _ => labelInfo_le E _ (hFiber S)), hUnion]
  have hCard (S : Finset ι) : (S.card : ℝ) = ∑ i : ι, if i ∈ S then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have hMean : (∑ S : Finset ι, w S * (S.card : ℝ)) ≤ p * (Fintype.card ι : ℝ) := by
    calc
      _ = ∑ i : ι, ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), w S := by
        simp_rw [hCard, Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_filter]
        exact Finset.sum_comm
      _ = ∑ i : ι, μ.real (test i) := Finset.sum_congr rfl fun i _ => hTestMass i
      _ ≤ ∑ _i : ι, p := Finset.sum_le_sum fun i _ => hProb i
      _ = _ := by simp [mul_comm]
  have hClosedMeas (S : Finset ι) : MeasurableSet (closed S) :=
    .pi (S.image bond).countable_toSet fun _ _ => measurableSet_Ioi
  have hMass (S : Finset ι) : μ.real (fiber S ∩ closed S) =
      w S * (1 - (t : ℝ)) ^ (S.image bond).card := by
    have hd : Disjoint E (↑(S.image bond) : Set (SpreadBond d R)) :=
      Set.disjoint_left.mpr fun e he hImage => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hImage
        exact hBond i he
    have hInfo : MeasurableSet[labelInfo (↑(S.image bond) : Set (SpreadBond d R))] (closed S) := by
      apply measurableSet_labelInfo (hClosedMeas S)
      intro ω η hEq h e he
      exact hEq he ▸ h e he
    rw [spreadLaw_real_inter hd (hFiber S) hInfo]
    congr 1
    change (Measure.infinitePi (fun _ : SpreadBond d R => (volume : Measure unitInterval))).real
      (Set.pi (↑(S.image bond) : Set (SpreadBond d R)) (fun _ => Ioi t)) = _
    rw [rectangle_real (fun _ : SpreadBond d R => (volume : Measure unitInterval)) (S.image bond)
      (fun _ => Ioi t) (fun _ _ => measurableSet_Ioi)]
    simp [Measure.real, unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2)]
  have hUnion : {ω : SpreadWgt d R | ∀ i, ω ∈ test i → t < ω (bond i)} =
      ⋃ S : Finset ι, fiber S ∩ closed S := by
    ext ω
    constructor
    · intro h
      refine mem_iUnion.mpr ⟨tested ω, rfl, fun e he => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      exact h i ((hMem ω i).mp hi)
    · intro h i hi
      obtain ⟨S, hS, hc⟩ := mem_iUnion.mp h
      exact hc (bond i) (Finset.mem_image.mpr ⟨i, (show tested ω = S from hS) ▸
        (hMem ω i).mpr hi, rfl⟩)
  have hDis' : Pairwise fun S T => Disjoint (fiber S ∩ closed S) (fiber T ∩ closed T) :=
    fun _ _ hne => (hDis hne).mono inter_subset_left inter_subset_left
  have hJensen := convexOn_exp.map_sum_le (t := Finset.univ) (w := w)
    (p := fun S => -2 * (t : ℝ) * (S.card : ℝ))
    (fun _ _ => measureReal_nonneg) hNorm (fun _ _ => mem_univ _)
  simp only [smul_eq_mul, mul_left_comm (_ : ℝ) (-2 * (t : ℝ)), ← Finset.mul_sum] at hJensen
  rw [hUnion, measureReal_iUnion_fintype hDis'
    (fun S => (labelInfo_le E _ (hFiber S)).inter (hClosedMeas S))]
  calc
    _ ≤ Real.exp (-2 * (t : ℝ) * (∑ S : Finset ι, w S * (S.card : ℝ))) := by
      apply Real.exp_le_exp.mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonpos_left hMean (by linarith only [t.property.1])
    _ ≤ ∑ S : Finset ι, w S * Real.exp (-2 * (t : ℝ) * (S.card : ℝ)) := hJensen
    _ ≤ ∑ S : Finset ι, μ.real (fiber S ∩ closed S) := by
      refine Finset.sum_le_sum fun S _ => ?_
      rw [hMass]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      calc
        _ ≤ Real.exp (-2 * (t : ℝ) * ((S.image bond).card : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr Finset.card_image_le)
            (by linarith only [t.property.1]))
        _ = Real.exp (-2 * (t : ℝ)) ^ (S.image bond).card := by
          rw [mul_comm, Real.exp_nat_mul]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_twice_le t.property.1 ht) _

private def captureLabel (U : Finset (Site d)) (inside threshold : SpreadWgt d R)
    (e : SpreadBond d R) (u : unitInterval) : unitInterval :=
  if e ∈ cubeBonds R (U : Set (Site d)) then inside e
  else if prefixFrontier e U then Icc.convexComb (threshold e) 1 u else u

private theorem measurable_captureLabel (U : Finset (Site d)) (inside threshold : SpreadWgt d R)
    (e : SpreadBond d R) : Measurable (captureLabel U inside threshold e) := by
  unfold captureLabel
  split
  · exact measurable_const
  · split
    · exact (Icc.continuous_convexComb _ _).measurable
    · exact measurable_id

private theorem captureContinuationLaw_map (U : Finset (Site d)) (inside threshold : SpreadWgt d R) :
    captureContinuationLaw R U inside threshold =
      (spreadLaw d R).map (fun ω e => captureLabel U inside threshold e (ω e)) := by
  unfold spreadLaw
  rw [Measure.infinitePi_map_pi _ (measurable_captureLabel U inside threshold)]
  unfold captureContinuationLaw
  dsimp only
  apply congrArg (fun f : SpreadBond d R → Measure unitInterval => Measure.infinitePi f)
  funext e
  unfold captureLabel cubeBonds
  simp only [mem_ofPred_eq, Finset.mem_coe]
  by_cases he : ∀ x ∈ e.val, x ∈ U
  · simp only [ite_eq_left he, Measure.map_const, measure_univ, one_smul]
  · by_cases hf : prefixFrontier e U
    · simp [he, hf]
    · simp only [ite_eq_right he, ite_eq_right hf]
      exact Measure.map_id.symm

private theorem captureLabel_exterior {U : Finset (Site d)} {inside threshold : SpreadWgt d R}
    {e : SpreadBond d R} (he : e ∈ cubeBonds R (U : Set (Site d))ᶜ) (u : unitInterval) :
    captureLabel U inside threshold e u = u := by
  have hInternal : e ∉ cubeBonds R (U : Set (Site d)) := by
    intro h
    obtain ⟨x, hx⟩ : ∃ x, x ∈ e.val := e.val.inductionOn fun x y => ⟨x, Sym2.mem_mk_left x y⟩
    exact he x hx (h x hx)
  have hFront : ¬ prefixFrontier e U := fun ⟨⟨x, hx, hxU⟩, _⟩ => he x hx hxU
  simp only [captureLabel, ite_eq_right hInternal, ite_eq_right hFront]

private theorem captureLabel_closed {U : Finset (Site d)} {inside threshold : SpreadWgt d R}
    {e : SpreadBond d R} (he : prefixFrontier e U)
    (hpc : (spreadPc d R : ℝ) < 1) (hs : spreadPc d R ≤ threshold e)
    {q : ℝ} {t u : unitInterval} (hq : q ≤ (spreadPc d R : ℝ) + (1 - (spreadPc d R : ℝ)) * t)
    (hu : t < u) : q < (captureLabel U inside threshold e u : ℝ) := by
  have hInternal : e ∉ cubeBonds R (U : Set (Site d)) := by
    obtain ⟨v, hv, hvU⟩ := he.2
    exact fun h => hvU (h v hv)
  simp only [captureLabel, ite_eq_right hInternal, ite_eq_left he]
  change q < (1 - (u : ℝ)) * (threshold e : ℝ) + (u : ℝ) * 1
  have hMul := mul_nonneg (sub_nonneg.mpr u.property.2)
    (sub_nonneg.mpr (show (spreadPc d R : ℝ) ≤ threshold e from hs))
  have hStrict := mul_pos (sub_pos.mpr hpc) (sub_pos.mpr (show (t : ℝ) < u from hu))
  nlinarith only [hMul, hStrict, hq]

private theorem hitEvent_transfer {D V : Set (Site d)} {q : ℝ} {z : Site d}
    {ω η : SpreadWgt d R} (hEq : Set.EqOn ω η (cubeBonds R D))
    (hHit : ω ∈ hitEvent R D V q z) : η ∈ hitEvent R D V q z := by
  obtain ⟨y, hy, hzD, hyD, hp⟩ := hHit
  refine ⟨y, hy, hzD, hyD, Relation.ReflTransGen.mono ?_ _ _ hp⟩
  rintro a b ⟨ha, hb, hAdj, hOpen⟩
  have he : (⟨s(a, b), hAdj⟩ : SpreadBond d R) ∈ cubeBonds R D := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ha
    · exact hb
  refine ⟨ha, hb, hAdj, ?_⟩
  rw [spreadWeight_eq_label η hAdj, ← hEq he, ← spreadWeight_eq_label ω hAdj]
  exact hOpen

private def targetBonds (R : ℕ) (K : Finset (Site d)) : Set (SpreadBond d R) :=
  {e | ∃ v ∈ e.val, v ∈ K}

private theorem targetCluster_info {U K : Finset (Site d)}
    (hK : (K : Set (Site d)) ⊆ (U : Set (Site d))ᶜ) (x : K) :
    MeasurableSet[labelInfo (targetBonds R K)]
      {ω : SpreadWgt d R | exteriorCriticalCluster ω (U : Set (Site d))ᶜ x = K} := by
  refine measurableSet_labelInfo (measurableSet_exteriorCluster_eq _ _ _) ?_
  intro ω η hEq hCluster
  refine criticalCluster_stable (hK x.property) hCluster fun a ha b _ => ?_
  refine and_congr_right fun hAdj => ?_
  have he : (⟨s(a, b), hAdj⟩ : SpreadBond d R) ∈ targetBonds R K :=
    ⟨a, Sym2.mem_mk_left _ _, ha⟩
  rw [spreadWeight_eq_label ω hAdj, spreadWeight_eq_label η hAdj, hEq he]

private theorem label_event_info {E : Set (SpreadBond d R)} {e : SpreadBond d R}
    (he : e ∈ E) {A : Set unitInterval} (hA : MeasurableSet A) :
    MeasurableSet[labelInfo E] {ω : SpreadWgt d R | ω e ∈ A} := by
  refine measurableSet_labelInfo ((measurable_pi_apply e) hA) ?_
  intro ω η hEq hω
  change η e ∈ A
  rw [← hEq he]
  exact hω

private abbrev CapturePort {ι : Type*} [Fintype ι] (R : ℕ) (P : ι → Finset (Site d))
    (Q : ι → Set (Site d)) (K : Finset (Site d)) :=
  Σ i : ι, Port R (P i) (remaining (Finset.univ.biUnion P) K ∩ Q i)

private def safeLabels {ι : Type*} [Fintype ι] (P : ι → Finset (Site d))
    (Q : ι → Set (Site d)) (K : Finset (Site d)) (q : ℝ) (t : unitInterval) :
    Set (SpreadWgt d R) :=
  {ω | ∀ a : CapturePort R P Q K, ω ∈ rimTest R (Finset.univ.biUnion P) K (Q a.1) q a.2.val.2 →
    t < ω (portBond a.2)}

private theorem safeLabels_info {ι : Type*} [Fintype ι] (P : ι → Finset (Site d))
    (Q : ι → Set (Site d)) (K : Finset (Site d)) (q : ℝ) (t : unitInterval)
    (hK : (K : Set (Site d)) ⊆ ((Finset.univ.biUnion P : Finset (Site d)) : Set (Site d))ᶜ) :
    MeasurableSet[labelInfo ((targetBonds R K)ᶜ)] (safeLabels P Q K q t) := by
  let U := Finset.univ.biUnion P
  let test (a : CapturePort R P Q K) := rimTest R U K (Q a.1) q a.2.val.2
  let closed (a : CapturePort R P Q K) := {ω : SpreadWgt d R | ω (portBond a.2) ∈ Ioi t}
  have hEq : safeLabels (R := R) P Q K q t = ⋂ a, (test a)ᶜ ∪ closed a := by
    ext ω
    simp only [safeLabels, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff,
      test, closed, U, mem_Ioi, imp_iff_not_or]
  rw [hEq]
  refine .iInter fun a => MeasurableSet.union ?_ ?_
  · apply MeasurableSet.compl
    refine labelInfo_mono (fun e (he : e ∈ cubeBonds R (remaining U K ∩ Q a.1)) => ?_) _
      (hitEvent_labelInfo _ _ _ _)
    exact fun ⟨v, hv, hvK⟩ => (he v hv).1.2 hvK
  · refine label_event_info ?_ measurableSet_Ioi
    rintro ⟨u, hu, huK⟩
    rcases Sym2.mem_iff.mp hu with h | h
    · exact hK (h ▸ huK) (Finset.mem_biUnion.mpr
        ⟨a.1, Finset.mem_univ _, (mem_ports.mp a.2.property).1⟩)
    · exact (mem_ports.mp a.2.property).2.1.1.2 (h ▸ huK)

/-- The prescribed cluster and both versions of the entrance event use
coordinates incident to the target. The sufficient rim-closure event uses
only its complementary coordinates. Lines 2801–2808 and 2851–2856. -/
private theorem capture_conditioned {ι : Type*} [Fintype ι]
    (P : ι → Finset (Site d)) (Q : ι → Set (Site d)) (B : ι → Finset (Site d))
    (hBoxes : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (hP : ∀ i, (P i : Set (Site d)) ⊆ Q i \ cubeRim R (Q i))
    (hB : ∀ i, Q i ⊆ B i) (K : Finset (Site d)) (x : K)
    (inside threshold : SpreadWgt d R) (q : ℝ) (t : unitInterval)
    (hpc : (spreadPc d R : ℝ) < 1)
    (hq : q ≤ (spreadPc d R : ℝ) + (1 - (spreadPc d R : ℝ)) * t)
    (H : Set (SpreadWgt d R)) (hH : MeasurableSet[labelInfo (targetBonds R K)] H)
    (hEntrance : ∀ ω ∈ H, ∀ i, ∃ e, bondAcross e (P i : Set (Site d)) K ∧ (ω e : ℝ) ≤ q)
    {bound : ℝ} (hBound : bound ≤ (spreadLaw d R).real (safeLabels P Q K q t)) :
    let U := Finset.univ.biUnion P
    (K : Set (Site d)) ⊆ (U : Set (Site d))ᶜ →
    (∀ e, prefixFrontier e U → spreadPc d R ≤ threshold e) →
    let law := captureContinuationLaw R U inside threshold
    let A := {ω : SpreadWgt d R | exteriorCriticalCluster ω (U : Set (Site d))ᶜ x = K} ∩ H
    bound * law.real A ≤
      law.real (A ∩ {ω | ∀ i, capturedByRim ω (P i) K (cubeRim R (Q i))}) := by
  dsimp only
  let U := Finset.univ.biUnion P
  intro hK hThreshold
  let M := targetBonds R K
  let f (ω : SpreadWgt d R) (e : SpreadBond d R) := captureLabel U inside threshold e (ω e)
  let A := {ω : SpreadWgt d R | exteriorCriticalCluster ω (U : Set (Site d))ᶜ x = K} ∩ H
  let cap := {ω : SpreadWgt d R | ∀ i, capturedByRim ω (P i) K (cubeRim R (Q i))}
  let safe := safeLabels (R := R) P Q K q t
  have hf : Measurable f := measurable_pi_iff.mpr fun e =>
    (measurable_captureLabel U inside threshold e).comp (measurable_pi_apply e)
  have hA : MeasurableSet[labelInfo M] A := (targetCluster_info hK x).inter hH
  have hCap : MeasurableSet cap := (Measurable.forall fun i =>
    measurable_capturedByRim (P i) K (cubeRim R (Q i))).setOf
  have hCoord (e : SpreadBond d R) (he : e ∈ M) :
      @Measurable _ _ (labelInfo M) _ (fun ω : SpreadWgt d R => ω e) :=
    Measurable.of_comap_le (le_iSup_of_le e (le_iSup_of_le he le_rfl))
  have hfM : @Measurable _ _ (labelInfo M) (labelInfo M) f := by
    apply Measurable.of_comap_le
    change (⨆ e ∈ M, MeasurableSpace.comap (fun ω : SpreadWgt d R => ω e) inferInstance).comap f ≤ _
    simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup₂_le fun e he => ((measurable_captureLabel U inside threshold e).comp
      (hCoord e he)).comap_le
  have hPre : MeasurableSet[labelInfo M] (f ⁻¹' A) := hfM hA
  have hSafe : MeasurableSet[labelInfo (Mᶜ)] safe := safeLabels_info P Q K q t hK
  have hSub : (f ⁻¹' A) ∩ safe ⊆ f ⁻¹' (A ∩ cap) := by
    rintro ω ⟨hω, hGood⟩
    refine ⟨hω, fun i => capture_of_rim_edges P Q K hBoxes hP (hB i) hK
      ?_ (hEntrance (f ω) hω.2 i)⟩
    intro a hHit
    have hLocal : Set.EqOn (f ω) ω (cubeBonds R (remaining U K ∩ Q i)) := fun e he =>
      captureLabel_exterior (fun v hv => (he v hv).1.1) (ω e)
    have ht := hGood ⟨i, a⟩ (hitEvent_transfer hLocal hHit)
    have ha := mem_ports.mp a.property
    have he : prefixFrontier (portBond a) U :=
      ⟨⟨a.val.1, Sym2.mem_mk_left _ _, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha.1⟩⟩,
        a.val.2, Sym2.mem_mk_right _ _, ha.2.1.1.1⟩
    exact captureLabel_closed he hpc (hThreshold _ he) hq ht
  change bound * (captureContinuationLaw R U inside threshold).real A ≤
    (captureContinuationLaw R U inside threshold).real (A ∩ cap)
  rw [captureContinuationLaw_map, map_measureReal_apply hf (labelInfo_le M _ hA),
    map_measureReal_apply hf ((labelInfo_le M _ hA).inter hCap)]
  calc
    _ ≤ (spreadLaw d R).real (f ⁻¹' A) * (spreadLaw d R).real safe := by
      rw [mul_comm bound]
      exact mul_le_mul_of_nonneg_left hBound measureReal_nonneg
    _ = (spreadLaw d R).real ((f ⁻¹' A) ∩ safe) :=
      (spreadLaw_real_inter disjoint_compl_right hPre hSafe).symm
    _ ≤ _ := measureReal_mono hSub

private theorem safeLabels_bound {ι : Type*} [Fintype ι] (P : ι → Finset (Site d))
    (Q : ι → Set (Site d)) (K : Finset (Site d)) (q : ℝ) (t : unitInterval)
    (ht : (t : ℝ) ≤ 1 / 2) {p : ℝ} (hp : 0 ≤ p)
    (hProb : ∀ a : CapturePort R P Q K, (spreadLaw d R).real
      (rimTest R (Finset.univ.biUnion P) K (Q a.1) q a.2.val.2) ≤ p) :
    Real.exp (-2 * (t : ℝ) * p * (↑((2 * R + 1) ^ d : ℕ) * ∑ i, ((P i).card : ℝ))) ≤
      (spreadLaw d R).real (safeLabels P Q K q t) := by
  let U := Finset.univ.biUnion P
  let E := cubeBonds R (remaining U K)
  let I := CapturePort R P Q K
  have hCount : Fintype.card I ≤ ∑ i, (P i).card * (2 * R + 1) ^ d := by
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ => (Fintype.card_coe _).trans_le (ports_card_le ..)
  have hCount' : (Fintype.card I : ℝ) ≤ ↑((2 * R + 1) ^ d : ℕ) * ∑ i, ((P i).card : ℝ) := by
    rw [mul_comm, Finset.sum_mul]
    exact_mod_cast hCount
  refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hCount'
    (by linarith only [mul_nonneg t.property.1 hp]))) ?_
  apply closed_contacts_bound (fun a : I => portBond a.2) (E := E) ?_
    (fun a => rimTest R U K (Q a.1) q a.2.val.2) ?_ t ht hProb
  · intro a he
    exact (he a.2.val.1 (Sym2.mem_mk_left _ _)).1
      (Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _, (mem_ports.mp a.2.property).1⟩)
  · intro a
    exact labelInfo_mono (fun e (he : e ∈ cubeBonds R (remaining U K ∩ Q a.1)) =>
      show e ∈ E from fun v hv => (he v hv).1) _ (hitEvent_labelInfo _ _ _ _)

/-- Choose an integer arm radius proportional to the cube radius and inside the
near-critical window for every admissible level. Lines 2810–2818 and 2831–2833. -/
private theorem capture_scales {ε A δ pc : ℝ} (hε : 0 < ε) (hA : 0 < A) (hδ : 0 < δ)
    (hpc : pc < 1) (R : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      let m := ⌊a * (ℓ : ℝ)⌋₊
      1 ≤ ℓ ∧ 1 ≤ m ∧ a * (ℓ : ℝ) / 2 ≤ (m : ℝ) ∧
      (m : ℝ) ≤ δ * (ℓ : ℝ) / 2 ∧ 4 * (R : ℝ) ≤ δ * (ℓ : ℝ) ∧
      (A / (ℓ : ℝ) ^ 2) * (m : ℝ) ^ 2 ≤ ε ∧ A / ((1 - pc) * (ℓ : ℝ) ^ 2) ≤ 1 / 2 := by
  let a := min (δ / 2) (Real.sqrt (ε / A))
  have ha : 0 < a := lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hε hA))
  let L := max (4 * (R : ℝ) / δ) (max (2 / a) (2 * A / (1 - pc)))
  refine ⟨a, ha, max 1 ⌈L⌉₊, le_max_left .., fun ℓ hℓ => ?_⟩
  let m := ⌊a * (ℓ : ℝ)⌋₊
  have hℓ₁ : 1 ≤ ℓ := (le_max_left ..).trans hℓ
  have hℓ₁' : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ₁
  have hℓp : 0 < (ℓ : ℝ) := zero_lt_one.trans_le hℓ₁'
  have hL : L ≤ (ℓ : ℝ) := (Nat.le_ceil L).trans (Nat.cast_le.mpr ((le_max_right ..).trans hℓ))
  have hδL : 4 * (R : ℝ) ≤ δ * (ℓ : ℝ) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_left ..).trans hL)
  have hTwo : 2 ≤ a * (ℓ : ℝ) := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp ((le_max_left ..).trans ((le_max_right ..).trans hL))
  have hmFloor : a * (ℓ : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmHalf : a * (ℓ : ℝ) / 2 ≤ (m : ℝ) := by linarith
  have hm₁ : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hmUp : (m : ℝ) ≤ a * (ℓ : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hℓ₁, hm₁, hmHalf, hmUp.trans ?_, hδL, ?_, ?_⟩
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) hℓp.le
  · calc
      _ ≤ (A / (ℓ : ℝ) ^ 2) * (a * (ℓ : ℝ)) ^ 2 := by gcongr
      _ = A * a ^ 2 := by field_simp
      _ ≤ A * (Real.sqrt (ε / A)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (min_le_right ..) 2) hA.le
      _ = ε := by rw [Real.sq_sqrt (by positivity)]; field_simp
  · have hDen := sub_pos.mpr hpc
    have hLarge : 2 * A / (1 - pc) ≤ (ℓ : ℝ) ^ 2 :=
      ((le_max_right ..).trans ((le_max_right ..).trans hL)).trans (by nlinarith)
    have h := (div_le_iff₀ hDen).mp hLarge
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private theorem competing_with_arm
    (near : ∀ d R : ℕ, MeanField d R → ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 0 < B ∧
      ∀ {h : ℝ}, 0 ≤ h → (spreadPc d R : ℝ) + h ≤ 1 →
        ∀ m : ℕ, 1 ≤ m → h * (m : ℝ) ^ 2 ≤ ε → ∀ z : Site d,
          (spreadLaw d R).real (armEvent R ((spreadPc d R : ℝ) + h) z m) ≤ B / (m : ℝ) ^ 2) :
    paperLemCompeting := by
  intro d R mf δ A hδ hA
  have hpc := spreadPc_lt_one_of_meanField mf
  let pc : ℝ := spreadPc d R
  have hDen : 0 < 1 - pc := sub_pos.mpr hpc
  obtain ⟨ε, hε, B, hB, hArm⟩ := near d R mf
  obtain ⟨a, ha, ℓ₀, hℓ₀, hScale⟩ := capture_scales hε hA hδ hpc R
  let G := 4 * B / a ^ 2
  let Δ := (↑((2 * R + 1) ^ d : ℕ) : ℝ)
  let C := 2 * (A / (1 - pc)) * G * Δ
  refine ⟨ℓ₀, hℓ₀, C, ?_, ?_⟩
  · have hΔ : 0 < Δ := by dsimp [Δ]; positivity
    dsimp only [C, G]
    positivity
  intro ℓ hℓ count _ _ o P Q hBoxes hPrefix U W inside threshold hThreshold K hK x q hq hqUpper
  obtain ⟨hℓ₁, hm₁, hmHalf, hmUp, hR, hSmall, hTheta⟩ := hScale ℓ hℓ
  let m := ⌊a * (ℓ : ℝ)⌋₊
  have hℓpos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ₁
  let t : unitInterval := ⟨A / ((1 - pc) * (ℓ : ℝ) ^ 2), by positivity, hTheta.trans (by norm_num)⟩
  have htq : q ≤ pc + (1 - pc) * t := by
    change q ≤ pc + (1 - pc) * (A / ((1 - pc) * (ℓ : ℝ) ^ 2))
    have hCancel : (1 - pc) * (A / ((1 - pc) * (ℓ : ℝ) ^ 2)) = A / (ℓ : ℝ) ^ 2 := by
      field_simp
    rw [hCancel]
    exact hqUpper
  have hTop : q ≤ 1 := htq.trans (by
    have h := mul_le_mul_of_nonneg_left t.property.2 hDen.le
    linarith only [h])
  have hPrefix' (i : Fin count) : (P i : Set (Site d)) ⊆ Q i \ cubeRim R (Q i) := by
    refine prefix_off_rim (hPrefix i) ?_
    have hRpos : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr mf.range_pos
    linarith only [hR, hRpos]
  have hTest (j : CapturePort R P Q K) :
      (spreadLaw d R).real (rimTest R U K (Q j.1) q j.2.val.2) ≤ G / (ℓ : ℝ) ^ 2 := by
    have hPort := mem_ports.mp j.2.property
    have hSub : rimTest R U K (Q j.1) q j.2.val.2 ⊆ armEvent R q j.2.val.2 m := by
      apply hitEvent_subset_arm
      intro z hz
      have hDist := rim_distance (hPrefix j.1) hPort.1 hPort.2.2 hz
      exact Nat.cast_le.mp (hmUp.trans (by linarith only [hDist, hR]))
    have hHSmall : (q - pc) * (m : ℝ) ^ 2 ≤ ε :=
      (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hqUpper) (sq_nonneg _)).trans hSmall
    calc
      _ ≤ (spreadLaw d R).real (armEvent R q j.2.val.2 m) := measureReal_mono hSub
      _ ≤ B / (m : ℝ) ^ 2 := by
        have hLevel : pc + (q - pc) = q := by ring
        have h := hArm (sub_nonneg.mpr hq.le) (hLevel.symm ▸ hTop) m hm₁ hHSmall j.2.val.2
        rwa [hLevel] at h
      _ ≤ B / (a * (ℓ : ℝ) / 2) ^ 2 := by
        gcongr
      _ = _ := by dsimp only [G]; field_simp; ring
  let bound := Real.exp (-C * (ℓ : ℝ) ^ (-4 : ℤ) * ∑ i, ((P i).card : ℝ))
  have hSafe : bound ≤ (spreadLaw d R).real (safeLabels P Q K q t) := by
    have hFactor : -C * (ℓ : ℝ) ^ (-4 : ℤ) = -2 * (t : ℝ) * (G / (ℓ : ℝ) ^ 2) * Δ := by
      dsimp only [C, t]
      rw [zpow_neg, zpow_ofNat]
      field_simp
    have hEq : bound = Real.exp (-2 * (t : ℝ) * (G / (ℓ : ℝ) ^ 2) *
        (Δ * ∑ i, ((P i).card : ℝ))) := by
      dsimp only [bound]
      rw [hFactor, mul_assoc]
    rw [hEq]
    exact safeLabels_bound P Q K q t hTheta (by dsimp [G]; positivity) hTest
  have hLower (H : Set (SpreadWgt d R)) (hH : MeasurableSet[labelInfo (targetBonds R K)] H)
      (hEntrance : ∀ ω ∈ H, ∀ i, ∃ e, bondAcross e (P i : Set (Site d)) K ∧ (ω e : ℝ) ≤ q) :=
    capture_conditioned P Q (fun i => finiteBox (o i) ℓ) hBoxes hPrefix'
      (fun i => (coe_finiteBox (o i) ℓ).symm.subset) K x inside threshold q t hpc htq
      H hH hEntrance hSafe hK (fun e he => (hThreshold e he).1)
  let openLabel (e : SpreadBond d R) : Set (SpreadWgt d R) := {ω | (ω e : ℝ) ≤ q}
  have hLabel (e : SpreadBond d R) (he : e ∈ targetBonds R K) :
      MeasurableSet[labelInfo (targetBonds R K)] (openLabel e) :=
    label_event_info he (continuous_subtype_val.measurable measurableSet_Iic)
  constructor
  · intro e hAcross
    have hMeas : MeasurableSet[labelInfo (targetBonds R K)] (⋂ i, openLabel (e i)) :=
      .iInter fun i => hLabel (e i) (hAcross i).2
    have hEq : {ω : SpreadWgt d R | ∀ i, (ω (e i) : ℝ) ≤ q} = ⋂ i, openLabel (e i) := by
      ext ω
      simp [openLabel]
    exact hLower _ (hEq.symm ▸ hMeas) (fun ω hω i => ⟨e i, hAcross i, hω i⟩)
  · have hEq : {ω : SpreadWgt d R | ∀ i, ∃ e, bondAcross e (P i : Set (Site d)) K ∧
        (ω e : ℝ) ≤ q} = ⋂ i, ⋃ e ∈ {e | bondAcross e (P i : Set (Site d)) K}, openLabel e := by
      ext ω
      simp [openLabel]
    have hMeas : MeasurableSet[labelInfo (targetBonds R K)]
        (⋂ i, ⋃ e ∈ {e | bondAcross e (P i : Set (Site d)) K}, openLabel e) :=
      .iInter fun i => .biUnion (Set.to_countable _) fun e he => hLabel e he.2
    exact hLower _ (hEq.symm ▸ hMeas) (fun _ hω => hω)

/-- The critical one-arm upper bound, in the distance convention of line 1802.
This is the critical case of the literature estimate used at lines 471–478. -/
def CriticalArmUpper (d R : ℕ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    (spreadLaw d R).real {ω | ∃ y ∈ spreadCluster ω (spreadPc d R : ℝ) z, m ≤ rad (y - z)} ≤
      B / (m : ℝ) ^ 2

/-- The arm recurrence of lines 1813–1824 uses the critical arm upper bound
and the mean-field two-point bound. Its last-exit estimate is proved in
`ProofLocalTests`. -/
private theorem near_arm_of_critical (mf : MeanField d R) (critical : CriticalArmUpper d R) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {h : ℝ}, 0 ≤ h → (spreadPc d R : ℝ) + h ≤ 1 →
        ∀ m : ℕ, 1 ≤ m → h * (m : ℝ) ^ 2 ≤ ε → ∀ z : Site d,
          (spreadLaw d R).real (armEvent R ((spreadPc d R : ℝ) + h) z m) ≤ C / (m : ℝ) ^ 2 := by
  obtain ⟨B, hB, hCritical⟩ := critical
  obtain ⟨J, hJ, hMass⟩ := critical_exit_mass mf
  have hpc := spreadPc_lt_one_of_meanField mf
  let pc : ℝ := spreadPc d R
  have hDen : 0 < 1 - pc := sub_pos.mpr hpc
  let N : ℕ := 8 * (R + 1)
  let C := (N : ℝ) ^ 2 + 18 * B
  let ε := (1 - pc) / (32 * J)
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
    let p := pc + h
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
    have hHalf : 1 ≤ m / 2 := by omega
    have hHalfPos : 0 < ((m / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hHalf
    have hsSmall : h * (s : ℝ) ^ 2 ≤ ε :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs'.le (Nat.cast_le.mpr hsm.le) 2) hh).trans hSmall
    have hSuffix (u : Site d) (hu : u ∈ U) (v : Site d) (hv : v ∈ Q.filter (spreadAdj R u)) :
        (spreadLaw d R).real (hitEvent R Q W p v) ≤ C / (s : ℝ) ^ 2 := by
      have hu' : rad (u - z) ≤ m / 2 := (mem_finiteBox ..).mp hu
      have hv' : rad (v - u) ≤ R := by
        rw [rad_sub_rev]
        exact rad_le_of_spreadAdj (Finset.mem_filter.mp hv).2
      refine (measureReal_mono (hitEvent_subset_arm fun y hy => ?_)).trans (ih s hsm hs hsSmall v)
      have hDist : rad (v - z) ≤ rad (v - u) + rad (u - z) := by exact_mod_cast rad_triangle v u z
      have hArm : rad (y - z) ≤ rad (y - v) + rad (v - z) := by exact_mod_cast rad_triangle y v z
      change m ≤ rad (y - z) at hy
      dsimp [s]
      omega
    have hW : W ⊆ (U : Set (Site d))ᶜ := by
      intro y hy hyU
      have hy' : rad (y - z) ≤ m / 2 := (mem_finiteBox ..).mp hyU
      change m ≤ rad (y - z) at hy
      omega
    have hExit : (spreadLaw d R).real (hitEvent R Q (U : Set (Site d))ᶜ pc z) ≤
        B / ((m / 2 : ℕ) : ℝ) ^ 2 := by
      have hSub : hitEvent R Q (U : Set (Site d))ᶜ pc z ⊆ armEvent R pc z (m / 2) := by
        apply hitEvent_subset_arm
        intro y hy
        exact le_of_lt (lt_of_not_ge (fun h => hy ((mem_finiteBox ..).mpr h)))
      exact (measureReal_mono hSub).trans (hCritical _ hHalf z)
    have hMass' := hMass Q U z z (m / 2) hHalf (by rfl) (center_mem_box z _)
    have hStep := hit_sprinkling Q U W ((mem_finiteBox ..).mpr (center_mem_box z _)) hW hh hTop hpc
      (show 0 ≤ C / (s : ℝ) ^ 2 by dsimp [C]; positivity) hSuffix
    have hCompareHalf : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 3 * (m / 2) by omega)
    have hFirst : B / ((m / 2 : ℕ) : ℝ) ^ 2 ≤ (C / (m : ℝ) ^ 2) / 2 := by
      refine (div_sq_le_of_le_mul hB.le hm' hHalfPos hCompareHalf).trans ?_
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (by dsimp only [C]; nlinarith only [sq_nonneg (N : ℝ)])
        (sq_nonneg _)
    have hFactor : 32 * J * (h * (m : ℝ) ^ 2) / (1 - pc) ≤ 1 := by
      have h := (le_div_iff₀ (by positivity : 0 < 32 * J)).mp hSmall
      exact (div_le_one hDen).mpr (by simpa only [mul_comm (32 * J)] using h)
    have hSecond : (h / (1 - pc)) * (J * ((m / 2 : ℕ) : ℝ) ^ 2) * (C / (s : ℝ) ^ 2) ≤
        (C / (m : ℝ) ^ 2) / 2 := by
      have hRadius : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.div_le_self m 2)
      calc
        _ ≤ (h / (1 - pc)) * (J * (m : ℝ) ^ 2) * ((4 : ℝ) ^ 2 * C / (m : ℝ) ^ 2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hHalfPos.le hRadius 2) hJ.le) (div_nonneg hh hDen.le)
          · exact div_sq_le_of_le_mul (by dsimp [C]; positivity) hm' hs' hms
          · dsimp [C]; positivity
          · positivity
        _ = (32 * J * (h * (m : ℝ) ^ 2) / (1 - pc)) * ((C / (m : ℝ) ^ 2) / 2) := by ring
        _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hFactor (show 0 ≤ (C / (m : ℝ) ^ 2) / 2 by dsimp [C]; positivity)
    calc
      _ ≤ (spreadLaw d R).real (hitEvent R Q W p z) := by
        rw [coe_finiteBox]
        exact measureReal_mono (armEvent_subset_hitEvent p z m)
      _ ≤ _ := hStep
      _ ≤ B / ((m / 2 : ℕ) : ℝ) ^ 2 +
          (h / (1 - pc)) * (J * ((m / 2 : ℕ) : ℝ) ^ 2) * (C / (s : ℝ) ^ 2) :=
        add_le_add hExit (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMass' (div_nonneg hh hDen.le)) (by dsimp [C]; positivity))
      _ ≤ C / (m : ℝ) ^ 2 := (add_le_add hFirst hSecond).trans_eq (by ring)

/-- Result 32 with the critical one-arm upper bound as its percolation input. -/
theorem competing_of_critical_arm
    (critical : ∀ d R : ℕ, MeanField d R → CriticalArmUpper d R) : paperLemCompeting :=
  competing_with_arm fun d R mf => near_arm_of_critical mf (critical d R mf)

/-- Result 32 from the percolation estimates of result 7. The near-critical arm
bound is used in the rim tests, as in lines 2810–2818. -/
theorem competing_of_percolationInputs (inputs : paperLemPercolationInputs) : paperLemCompeting :=
  competing_with_arm fun _ _ mf => near_arm inputs mf (spreadPc_lt_one_of_meanField mf)

end MSF.Highdim

end
