import MSF.Highdim.ProofClusterTests
import MSF.Highdim.ProofLocal
import MSF.Highdim.BK

/-! Local density of vertices connected to the target, Lemma 18 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox coe_finiteBox card_finiteBox)
open scoped BigOperators Classical

private theorem probability_le_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : Set Ω} {f : Ω → ℝ} {a : ℝ}
    (ha : 0 < a) (hE : ∀ ω ∈ E, a ≤ f ω) (hf : Integrable f μ) (h₀ : ∀ ω, 0 ≤ f ω) :
    μ.real E ≤ (∫ ω, f ω ∂μ) / a := by
  refine (measureReal_mono hE).trans ((le_div_iff₀ ha).mpr ?_)
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h₀) hf _

open private cubeTwoPointBounds twoPointIn from MSF.Highdim.StatementsA
open private cubeRim localTargetTest localTargetTestCount localTestBounds
  localTestRadius pathInSet targetDensityBounds weakExitLaw_isProbabilityMeasure
  from MSF.Highdim.StatementsB
open private nearbyBonds bond_mem_nearby eventCount integral_filter_card
  from MSF.Highdim.ProofClusterTests
open private kernel_two_eq_inv_pow rad_triangle from MSF.Highdim.ProofDyadicDensity
open private kernel_sub_comm from MSF.Highdim.ProofPropUpper
open private spreadLaw_probability from MSF.Highdim.ProofForestLower
open private connection connection_probability from MSF.Highdim.ProofExploration
open private incidentEdge weakMarginal weakMarginal_probability weakWeight_incident from MSF.Highdim.ProofPropPoint
open private count_layer shellCount shellRadius from MSF.Highdim.Vocabulary

attribute [local instance] spreadLaw_probability weakExitLaw_isProbabilityMeasure weakMarginal_probability

section FiniteBonds

variable {ι V : Type*}

section

variable [Fintype ι]

private def openBonds (σ : ι → Bool) : Finset ι := Finset.univ.filter fun i => σ i = true

@[simp] private theorem mem_openBonds {σ : ι → Bool} {i : ι} :
    i ∈ openBonds σ ↔ σ i = true := by simp [openBonds]

private def bondConfig (F : Finset ι) : ι → Bool := fun i => decide (i ∈ F)

@[simp] private theorem openBonds_config (F : Finset ι) : openBonds (bondConfig F) = F := by
  ext i
  simp [bondConfig]

private theorem config_le {F : Finset ι} {σ : ι → Bool} (h : F ⊆ openBonds σ) :
    bondConfig F ≤ σ := by
  intro i
  by_cases hi : i ∈ F
  · simp [bondConfig, hi, mem_openBonds.mp (h hi)]
  · simp [bondConfig, hi]

private theorem openBonds_mono {σ τ : ι → Bool} (h : σ ≤ τ) : openBonds σ ⊆ openBonds τ := by
  intro i hi
  have h' := h i
  rw [mem_openBonds.mp hi] at h'
  exact mem_openBonds.mpr (top_le_iff.mp h')

end

private def hasBonds (ends : ι → Sym2 V) (F : Finset ι) (u v : V) : Prop :=
  ∃ i ∈ F, ends i = s(u, v)

private abbrev joins (ends : ι → Sym2 V) (F : Finset ι) :=
  Relation.ReflTransGen (hasBonds ends F)

private theorem joins_mono {ends : ι → Sym2 V} {F G : Finset ι} (h : F ⊆ G) {u v : V} :
    joins ends F u v → joins ends G u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨i, hi, he⟩ => ⟨i, h hi, he⟩) u v

private theorem joins_symm {ends : ι → Sym2 V} {F : Finset ι} {u v : V}
    (h : joins ends F u v) : joins ends F v u := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨i, hi, he⟩ := he
    exact (Relation.ReflTransGen.single (show hasBonds ends F _ _ from
      ⟨i, hi, he.trans Sym2.eq_swap⟩)).trans ih

private def componentBonds (ends : ι → Sym2 V) (F : Finset ι) (z : V) : Finset ι :=
  F.filter fun i => ∃ u ∈ ends i, joins ends F z u

private theorem componentBonds_subset (ends : ι → Sym2 V) (F : Finset ι) (z : V) :
    componentBonds ends F z ⊆ F := Finset.filter_subset _ _

private theorem joins_componentBonds {ends : ι → Sym2 V} {F : Finset ι} {z y : V}
    (h : joins ends F z y) : joins ends (componentBonds ends F z) z y := by
  induction h with
  | refl => exact .refl
  | @tail u v hPath he ih =>
    obtain ⟨i, hi, he⟩ := he
    exact ih.tail ⟨i, Finset.mem_filter.mpr ⟨hi, u, he ▸ Sym2.mem_mk_left u v, hPath⟩, he⟩

private theorem componentBonds_disjoint {ends : ι → Sym2 V} {F : Finset ι} {u v : V}
    (h : ¬ joins ends F u v) : Disjoint (componentBonds ends F u) (componentBonds ends F v) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi, a, ha, hua⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, b, hb, hvb⟩ := Finset.mem_filter.mp hj
  obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp ha
  rw [hc, Sym2.mem_iff] at hb
  have hab : joins ends F a b := by
    rcases hb with rfl | rfl
    · exact .refl
    · exact .single ⟨i, hi, hc⟩
  exact h (hua.trans (hab.trans (joins_symm hvb)))

private theorem joins_erase_split {ends : ι → Sym2 V} {F : Finset ι} {i : ι} {u v y : V}
    (he : ends i = s(u, v)) (h : joins ends F u y) :
    joins ends (F.erase i) u y ∨ joins ends (F.erase i) v y := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail a b _ hf ih =>
    obtain ⟨f, hf, hab⟩ := hf
    by_cases hfi : f = i
    · subst f
      rcases Sym2.eq_iff.mp (he.symm.trans hab) with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inr .refl
      · exact Or.inl .refl
    · exact ih.imp (fun h => h.tail ⟨f, Finset.mem_erase.mpr ⟨hfi, hf⟩, hab⟩)
        (fun h => h.tail ⟨f, Finset.mem_erase.mpr ⟨hfi, hf⟩, hab⟩)

/-- Split a finite connection to two or more marks at a branch point. The three
sets of bonds certify the incoming connection and the two groups of marks. -/
private theorem split_marked_connection (ends : ι → Sym2 V) (F : Finset ι) (z : V)
    (S : Finset V) (hS : 2 ≤ S.card) (h : ∀ y ∈ S, joins ends F z y) :
    ∃ (w : V) (A : Finset V) (I J K : Finset ι),
      A ⊆ S ∧ A.Nonempty ∧ (S \ A).Nonempty ∧ I ⊆ F ∧ J ⊆ F ∧ K ⊆ F ∧
      Disjoint I (J ∪ K) ∧ Disjoint J K ∧ joins ends I z w ∧
      (∀ y ∈ A, joins ends J w y) ∧ (∀ y ∈ S \ A, joins ends K w y) := by
  classical
  induction F using Finset.strongInduction generalizing z with
  | H F ih =>
    by_cases hz : z ∈ S
    · refine ⟨z, {z}, ∅, ∅, F, Finset.singleton_subset_iff.mpr hz, by simp, ?_,
        Finset.empty_subset _, Finset.empty_subset _, Subset.rfl, by simp, by simp, .refl, ?_, ?_⟩
      · rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hz)]
        simpa using (show 0 < S.card - 1 by omega)
      · intro y hy
        rw [Finset.mem_singleton.mp hy]
      · exact fun y hy => h y (Finset.mem_sdiff.mp hy).1
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hza : z ≠ a := fun he => hz (he ▸ ha)
    obtain ⟨v, ⟨i, hi, he⟩, _⟩ := (Relation.ReflTransGen.cases_head (h a ha)).resolve_left hza
    let G := F.erase i
    have hGF : G ⊆ F := Finset.erase_subset _ _
    have hGlt : G ⊂ F := Finset.erase_ssubset hi
    by_cases hAll : ∀ y ∈ S, joins ends G z y
    · obtain ⟨w, A, I, J, K, hA, hAne, hKne, hI, hJ, hK, hIJ, hJK, hzw, hWA, hWB⟩ :=
        ih G hGlt z hAll
      exact ⟨w, A, I, J, K, hA, hAne, hKne, hI.trans hGF, hJ.trans hGF, hK.trans hGF,
        hIJ, hJK, hzw, hWA, hWB⟩
    have hzv : ¬ joins ends G z v := by
      intro hv
      apply hAll
      intro y hy
      exact (joins_erase_split he (h y hy)).elim id fun h' => hv.trans h'
    let A := S.filter fun y => joins ends G z y
    have hA : A ⊆ S := Finset.filter_subset _ _
    have hBne : (S \ A).Nonempty := by
      push Not at hAll
      obtain ⟨y, hy, hny⟩ := hAll
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hy, fun hyA => hny (Finset.mem_filter.mp hyA).2⟩⟩
    have hB y (hy : y ∈ S \ A) : joins ends G v y := by
      obtain ⟨hyS, hyA⟩ := Finset.mem_sdiff.mp hy
      exact (joins_erase_split he (h y hyS)).resolve_left fun hy' =>
        hyA (Finset.mem_filter.mpr ⟨hyS, hy'⟩)
    by_cases hAne : A.Nonempty
    · let J := componentBonds ends G z
      let K := componentBonds ends G v
      have hJ := componentBonds_subset ends G z
      have hK := componentBonds_subset ends G v
      refine ⟨z, A, ∅, J, insert i K, hA, hAne, hBne, Finset.empty_subset _, hJ.trans hGF,
        Finset.insert_subset hi (hK.trans hGF), by simp, ?_, .refl,
        fun y hy => joins_componentBonds (Finset.mem_filter.mp hy).2, fun y hy => ?_⟩
      · exact Finset.disjoint_insert_right.mpr
          ⟨fun hji => Finset.notMem_erase i F (hJ hji), componentBonds_disjoint hzv⟩
      · exact (Relation.ReflTransGen.single (show hasBonds ends (insert i K) z v from
          ⟨i, Finset.mem_insert_self i K, he⟩)).trans
          (joins_mono (Finset.subset_insert _ _) (joins_componentBonds (hB y hy)))
    · obtain ⟨w, P, I, J, K, hP, hPne, hQne, hI, hJ, hK, hIJ, hJK, hvw, hWP, hWQ⟩ :=
        ih G hGlt v fun y hy => hB y (Finset.mem_sdiff.mpr ⟨hy, fun hya => hAne ⟨y, hya⟩⟩)
      refine ⟨w, P, insert i I, J, K, hP, hPne, hQne, Finset.insert_subset hi (hI.trans hGF),
        hJ.trans hGF, hK.trans hGF, ?_, hJK, ?_, hWP, hWQ⟩
      · refine Finset.disjoint_insert_left.mpr ⟨?_, hIJ⟩
        intro h'
        exact Finset.notMem_erase i F ((Finset.union_subset hJ hK) h')
      · exact (Relation.ReflTransGen.single (show hasBonds ends (insert i I) z v from
          ⟨i, Finset.mem_insert_self i I, he⟩)).trans
          (joins_mono (Finset.subset_insert _ _) hvw)

variable [Fintype ι]

private def disjointOpen (A B : Set (ι → Bool)) : Set (ι → Bool) :=
  {σ | ∃ I J : Finset ι, I ⊆ openBonds σ ∧ J ⊆ openBonds σ ∧ Disjoint I J ∧
    bondConfig I ∈ A ∧ bondConfig J ∈ B}

private theorem disjointOpen_upper (A B : Set (ι → Bool)) : IsUpperSet (disjointOpen A B) := by
  rintro σ τ hστ ⟨I, J, hI, hJ, hIJ, hA, hB⟩
  exact ⟨I, J, hI.trans (openBonds_mono hστ), hJ.trans (openBonds_mono hστ), hIJ, hA, hB⟩

private theorem disjointOpen_le (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    {A B : Set (ι → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (Measure.pi ν).real (disjointOpen A B) ≤ (Measure.pi ν).real A * (Measure.pi ν).real B := by
  have hSub : disjointOpen A B ⊆ LatticeProb.disjointOccSet A B := by
    rintro σ ⟨I, J, hI, hJ, hIJ, hi, hj⟩
    refine ⟨I, J, Finset.disjoint_coe.mpr hIJ, ?_, ?_⟩
    · exact fun τ ht => hA (config_le fun i h => mem_openBonds.mpr ((ht i h).trans
        (mem_openBonds.mp (hI h)))) hi
    · exact fun τ ht => hB (config_le fun i h => mem_openBonds.mpr ((ht i h).trans
        (mem_openBonds.mp (hJ h)))) hj
  exact (measureReal_mono hSub).trans (by
    simpa only [Measure.real, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
        (LatticeProb.measure_pi_disjointOccSet_le ν hA hB))

omit [Fintype ι] in
private def insideBonds (ends : ι → Sym2 V) (Q : Finset V) (F : Finset ι) : Finset ι :=
  F.filter fun i => ∀ v ∈ ends i, v ∈ Q

omit [Fintype ι] in
private theorem insideBonds_mono (ends : ι → Sym2 V) (Q : Finset V) {F G : Finset ι} (h : F ⊆ G) :
    insideBonds ends Q F ⊆ insideBonds ends Q G := Finset.filter_subset_filter _ h

omit [Fintype ι] in
private theorem insideBonds_eq_of_subset {ends : ι → Sym2 V} {Q : Finset V} {F I : Finset ι}
    (hI : I ⊆ insideBonds ends Q F) : insideBonds ends Q I = I := by
  exact Finset.filter_eq_self.mpr fun i hi => (Finset.mem_filter.mp (hI hi)).2

omit [Fintype ι] in
private theorem joins_inside_endpoint {ends : ι → Sym2 V} {Q : Finset V} {F : Finset ι} {z y : V}
    (hz : z ∈ Q) (h : joins ends (insideBonds ends Q F) z y) : y ∈ Q := by
  induction h with
  | refl => exact hz
  | @tail u v _ he _ =>
    obtain ⟨i, hi, hiuv⟩ := he
    exact (Finset.mem_filter.mp hi).2 v (hiuv ▸ Sym2.mem_mk_right u v)

private def configConnection (ends : ι → Sym2 V) (Q : Finset V) (z y : V) : Set (ι → Bool) :=
  {σ | z ∈ Q ∧ y ∈ Q ∧ joins ends (insideBonds ends Q (openBonds σ)) z y}

private theorem configConnection_upper (ends : ι → Sym2 V) (Q : Finset V) (z y : V) :
    IsUpperSet (configConnection ends Q z y) := by
  rintro σ τ h ⟨hz, hy, hzy⟩
  exact ⟨hz, hy, joins_mono (insideBonds_mono ends Q (openBonds_mono h)) hzy⟩

private def markedConnection (ends : ι → Sym2 V) (Q : Finset V) (z : V) (S : Finset V) :
    Set (ι → Bool) := {σ | ∀ y ∈ S, σ ∈ configConnection ends Q z y}

private theorem markedConnection_upper (ends : ι → Sym2 V) (Q : Finset V) (z : V) (S : Finset V) :
    IsUpperSet (markedConnection ends Q z S) :=
  fun _ _ h hS y hy => configConnection_upper ends Q z y h (hS y hy)

private theorem markedConnection_singleton (ends : ι → Sym2 V) (Q : Finset V) (z y : V) :
    markedConnection ends Q z {y} = configConnection ends Q z y := by
  ext σ
  simp [markedConnection]

private def marksUpTo (B : Finset V) (n : ℕ) : Finset (Finset V) :=
  B.powerset.filter fun S => 0 < S.card ∧ S.card ≤ n

private theorem mem_marksUpTo {B S : Finset V} {n : ℕ} :
    S ∈ marksUpTo B n ↔ S ⊆ B ∧ 0 < S.card ∧ S.card ≤ n := by simp [marksUpTo]

private def markSplits (P : Finset (Finset V × Finset V)) (S : Finset V) :
    Finset (Finset V × Finset V) := P.filter fun ab => ab.1 ∪ ab.2 = S ∧ Disjoint ab.1 ab.2

private theorem markedConnection_branch (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (ends : ι → Sym2 V) (Q B : Finset V) (z : V) (hz : z ∈ Q)
    {S : Finset V} {n : ℕ} (hSB : S ⊆ B) (hS : 2 ≤ S.card) (hSn : S.card ≤ n + 1) :
    let μ := Measure.pi ν
    let P := (marksUpTo B n).product (marksUpTo B n)
    μ.real (markedConnection ends Q z S) ≤ ∑ w ∈ Q, ∑ ab ∈ markSplits P S,
      μ.real (configConnection ends Q z w) *
        (μ.real (markedConnection ends Q w ab.1) * μ.real (markedConnection ends Q w ab.2)) := by
  intro μ P
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  let E (w : V) (ab : Finset V × Finset V) := disjointOpen (configConnection ends Q z w)
    (disjointOpen (markedConnection ends Q w ab.1) (markedConnection ends Q w ab.2))
  have hCover : markedConnection ends Q z S ⊆ ⋃ w ∈ Q, ⋃ ab ∈ markSplits P S, E w ab := by
    intro σ hσ
    let F := insideBonds ends Q (openBonds σ)
    obtain ⟨w, A, I, J, K, hA, hAne, hBne, hI, hJ, hK, hIJ, hJK, hzw, hwA, hwB⟩ :=
      split_marked_connection ends F z S hS fun y hy => (hσ y hy).2.2
    have hw := joins_inside_endpoint hz (joins_mono hI hzw)
    have hAcard := Finset.card_pos.mpr hAne
    have hBcard := Finset.card_pos.mpr hBne
    have hCards := Finset.card_sdiff_add_card_eq_card hA
    have hP : (A, S \ A) ∈ P := Finset.mem_product.mpr
      ⟨mem_marksUpTo.mpr ⟨hA.trans hSB, hAcard, by change A.card ≤ n; omega⟩,
       mem_marksUpTo.mpr ⟨Finset.sdiff_subset.trans hSB, hBcard,
         by change (S \ A).card ≤ n; omega⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨w, hw, Set.mem_iUnion₂.mpr ⟨(A, S \ A), ?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hP, Finset.union_sdiff_of_subset hA, Finset.disjoint_sdiff⟩
    · have hF : F ⊆ openBonds σ := Finset.filter_subset _ _
      refine ⟨I, J ∪ K, hI.trans hF, (Finset.union_subset hJ hK).trans hF, hIJ, ?_, ?_⟩
      · exact ⟨hz, hw, by rwa [openBonds_config, insideBonds_eq_of_subset hI]⟩
      · refine ⟨J, K, ?_, ?_, hJK, ?_, ?_⟩
        · simpa only [openBonds_config] using Finset.subset_union_left
        · simpa only [openBonds_config] using Finset.subset_union_right
        · exact fun y hy => ⟨hw, (hσ y (hA hy)).2.1,
            by rw [openBonds_config, insideBonds_eq_of_subset hJ]; exact hwA y hy⟩
        · exact fun y hy => ⟨hw, (hσ y (Finset.sdiff_subset hy)).2.1,
            by rw [openBonds_config, insideBonds_eq_of_subset hK]; exact hwB y hy⟩
  refine (measureReal_mono hCover (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine Finset.sum_le_sum fun w _ => (measureReal_biUnion_finset_le _ _).trans ?_
  refine Finset.sum_le_sum fun ab _ => (disjointOpen_le ν (configConnection_upper ends Q z w)
    (disjointOpen_upper _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (disjointOpen_le ν (markedConnection_upper ends Q w ab.1)
    (markedConnection_upper ends Q w ab.2)) measureReal_nonneg

private def markedSum (μ : Measure (ι → Bool)) (ends : ι → Sym2 V) (Q B : Finset V)
    (t : ℝ) (n : ℕ) (z : V) : ℝ :=
  ∑ S ∈ marksUpTo B n, t ^ S.card * μ.real (markedConnection ends Q z S)

/-- The finite generating polynomial obeys the binary tree recursion after
grouping the split terms by their two disjoint sets of marked vertices. -/
private theorem markedSum_succ_le (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (ends : ι → Sym2 V) (Q B : Finset V) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (z : V) (hz : z ∈ Q) :
    let μ := Measure.pi ν
    markedSum μ ends Q B t (n + 1) z ≤
      t * (∑ y ∈ B, μ.real (configConnection ends Q z y)) +
        ∑ w ∈ Q, μ.real (configConnection ends Q z w) * markedSum μ ends Q B t n w ^ 2 := by
  intro μ
  let M := marksUpTo B (n + 1)
  let P := (marksUpTo B n).product (marksUpTo B n)
  let H := M.filter fun S => S.card ≠ 1
  let f (w : V) (S : Finset V) := t ^ S.card * μ.real (markedConnection ends Q w S)
  let g (w : V) := μ.real (configConnection ends Q z w)
  have hSingle : M.filter (fun S => S.card = 1) = B.powersetCard 1 := by
    ext S
    simp only [M, Finset.mem_filter, mem_marksUpTo, Finset.mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hSB, hS⟩
      exact ⟨⟨hSB, by omega, by omega⟩, hS⟩
  have hSumSingle : ∑ S ∈ M.filter (fun S => S.card = 1), f z S =
      t * ∑ y ∈ B, g y := by
    rw [hSingle, Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by simp [f, g, markedConnection_singleton]
  have hLarge : ∑ S ∈ H, f z S ≤ ∑ S ∈ H, ∑ w ∈ Q, ∑ ab ∈ markSplits P S,
      g w * (f w ab.1 * f w ab.2) := by
    refine Finset.sum_le_sum fun S hS => ?_
    have hMem := Finset.mem_filter.mp hS
    obtain ⟨hSB, hS₀, hSn⟩ := mem_marksUpTo.mp hMem.1
    apply (mul_le_mul_of_nonneg_left (markedConnection_branch ν ends Q B z hz hSB
      (by have := hMem.2; omega) hSn) (pow_nonneg ht _)).trans_eq
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun ab hab => ?_
    obtain ⟨hUnion, hDis⟩ := (Finset.mem_filter.mp hab).2
    have hCard : S.card = ab.1.card + ab.2.card := hUnion ▸ Finset.card_union_of_disjoint hDis
    dsimp only [f, g]
    rw [hCard, pow_add]
    ring
  have hReorder : ∑ S ∈ H, ∑ w ∈ Q, ∑ ab ∈ markSplits P S,
      g w * (f w ab.1 * f w ab.2) ≤ ∑ w ∈ Q, g w * (markedSum μ ends Q B t n w) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [markSplits, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ ab ∈ P, g w * (f w ab.1 * f w ab.2) := by
        refine Finset.sum_le_sum fun ab _ => ?_
        by_cases hd : Disjoint ab.1 ab.2
        · simp only [hd, and_true, Finset.sum_ite_eq]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg measureReal_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht _) measureReal_nonneg)
              (mul_nonneg (pow_nonneg ht _) measureReal_nonneg))
        · simp only [hd, and_false, ite_false, Finset.sum_const_zero]
          exact mul_nonneg measureReal_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht _) measureReal_nonneg)
            (mul_nonneg (pow_nonneg ht _) measureReal_nonneg))
      _ = _ := by
        rw [← Finset.mul_sum, show P = marksUpTo B n ×ˢ marksUpTo B n from rfl,
          Finset.sum_product, sq, markedSum, Finset.sum_mul]
        simp only [Finset.mul_sum, f]
  change ∑ S ∈ M, f z S ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not M (fun S => S.card = 1), hSumSingle]
  exact add_le_add_right (hLarge.trans hReorder) _

private def clusterSize (ends : ι → Sym2 V) (Q B : Finset V) (z : V) (σ : ι → Bool) : ℕ :=
  (B.filter fun y => σ ∈ configConnection ends Q z y).card

private theorem clusterSize_integral (μ : Measure (ι → Bool)) [IsProbabilityMeasure μ]
    (ends : ι → Sym2 V) (Q B : Finset V) (z : V) (t : ℝ) :
    (∫ σ, (1 + t) ^ clusterSize ends Q B z σ ∂μ) = 1 + markedSum μ ends Q B t B.card z := by
  let E := markedConnection ends Q z
  let f (S : Finset V) (σ : ι → Bool) := (E S).indicator (fun _ => t ^ S.card) σ
  have hExp (σ : ι → Bool) : (1 + t) ^ clusterSize ends Q B z σ = ∑ S ∈ B.powerset, f S σ := by
    let F := B.filter fun y => σ ∈ configConnection ends Q z y
    have hF : F.powerset = B.powerset.filter fun S => σ ∈ E S := by
      ext S
      simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      change (∀ y ∈ S, y ∈ B ∧ σ ∈ configConnection ends Q z y) ↔ _
      exact ⟨fun h => ⟨fun y hy => (h y hy).1, fun y hy => (h y hy).2⟩,
        fun ⟨hB, hE⟩ y hy => ⟨hB hy, hE y hy⟩⟩
    change (1 + t) ^ F.card = _
    calc
      _ = ∑ S ∈ F.powerset, t ^ S.card := by
        simpa only [Finset.prod_const] using Finset.prod_one_add (f := fun _ => t) F
      _ = _ := by rw [hF, Finset.sum_filter]; rfl
  have hInt (S : Finset V) : Integrable (f S) μ :=
    (integrable_const _).indicator ((E S).to_countable.measurableSet)
  rw [integral_congr_ae (ae_of_all _ hExp), integral_finsetSum _ (fun S _ => hInt S)]
  simp_rw [f, integral_indicator_const ((_) : ℝ) (Set.to_countable _).measurableSet, smul_eq_mul, mul_comm]
  have hErase : B.powerset.erase ∅ = marksUpTo B B.card := by
    ext S
    simp only [Finset.mem_erase, Finset.mem_powerset, mem_marksUpTo, Finset.card_pos, Finset.nonempty_iff_ne_empty]
    exact ⟨fun ⟨hne, h⟩ => ⟨h, hne, Finset.card_le_card h⟩, fun ⟨h, hne, _⟩ => ⟨hne, h⟩⟩
  have hEmpty : E ∅ = Set.univ := by ext σ; simp [E, markedConnection]
  calc
    _ = (∑ S ∈ B.powerset.erase ∅, t ^ S.card * μ.real (E S)) +
        t ^ (∅ : Finset V).card * μ.real (E ∅) :=
      (Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (Finset.empty_subset B))).symm
    _ = _ := by rw [hErase, hEmpty]; simp [markedSum, E, add_comm]

/-- The two weighted row bounds control the entire cluster generating function
by induction in its degree, uniformly in the size of the enclosing graph. -/
private theorem clusterSize_tail (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (ends : ι → Sym2 V) (Q B : Finset V) (ψ : V → ℝ) (Z : ℝ) (hZ : 1 ≤ Z)
    (hψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1)
    (hLeaf : ∀ z ∈ Q, (∑ y ∈ B, (Measure.pi ν).real (configConnection ends Q z y)) ≤ Z * ψ z)
    (hBranch : ∀ z ∈ Q, (∑ w ∈ Q, (Measure.pi ν).real (configConnection ends Q z w) * ψ w ^ 2) ≤ Z * ψ z)
    (z : V) (hz : z ∈ Q) (s : ℝ) :
    (Measure.pi ν).real {σ | 16 * Z ^ 2 * s < (clusterSize ends Q B z σ : ℝ)} ≤
      2 * Real.exp (-2 * s) := by
  let μ := Measure.pi ν
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  let t := (4 * Z ^ 2)⁻¹
  let a := (2 * Z)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    apply (inv_le_one₀ (by positivity)).mpr
    linarith [one_le_pow₀ (n := 2) hZ]
  have ha₁ : a ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by linarith)
  have hAlgebra : t * Z + a ^ 2 * Z = a := by
    dsimp [t, a]
    field_simp
    ring
  have hBound (n : ℕ) (z : V) (hz : z ∈ Q) : markedSum μ ends Q B t n z ≤ a * ψ z := by
    induction n generalizing z with
    | zero =>
      have hEmpty : marksUpTo B 0 = ∅ := by
        ext S
        simp only [mem_marksUpTo, Finset.notMem_empty, iff_false]
        exact fun h => (Nat.not_lt_zero _ (lt_of_lt_of_le h.2.1 h.2.2))
      rw [markedSum, hEmpty, Finset.sum_empty]
      exact mul_nonneg ha.le (hψ z).1
    | succ n ih =>
      refine (markedSum_succ_le ν ends Q B ht.le n z hz).trans ?_
      have hNonneg (w : V) : 0 ≤ markedSum μ ends Q B t n w :=
        Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg ht.le _) measureReal_nonneg
      have hSum : (∑ w ∈ Q, μ.real (configConnection ends Q z w) * markedSum μ ends Q B t n w ^ 2) ≤
          a ^ 2 * (Z * ψ z) := by
        calc
          _ ≤ ∑ w ∈ Q, a ^ 2 * (μ.real (configConnection ends Q z w) * ψ w ^ 2) := by
            refine Finset.sum_le_sum fun w hw => ?_
            simpa only [mul_pow, mul_left_comm] using mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hNonneg w) (ih w hw) 2) (measureReal_nonneg (μ := μ))
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hBranch z hz) (sq_nonneg a)
      calc
        _ ≤ t * (Z * ψ z) + a ^ 2 * (Z * ψ z) := add_le_add
          (mul_le_mul_of_nonneg_left (hLeaf z hz) ht.le) hSum
        _ = (t * Z + a ^ 2 * Z) * ψ z := by ring
        _ = a * ψ z := by rw [hAlgebra]
  have hMean : (∫ σ, (1 + t) ^ clusterSize ends Q B z σ ∂μ) ≤ 2 := by
    rw [clusterSize_integral]
    have hOne : a * ψ z ≤ 1 := (mul_le_mul_of_nonneg_right ha₁ (hψ z).1).trans (by simpa using (hψ z).2)
    linarith [hBound B.card z hz]
  have htlog : t / 2 ≤ Real.log (1 + t) := by
    refine le_trans ((le_div_iff₀ (by positivity : 0 < t + 2)).mpr ?_) (Real.le_log_one_add_of_nonneg ht.le)
    nlinarith [mul_le_mul_of_nonneg_left ht₁ ht.le]
  have hEvent (σ : ι → Bool) (hLarge : 16 * Z ^ 2 * s < (clusterSize ends Q B z σ : ℝ)) :
      Real.exp (2 * s) ≤ (1 + t) ^ clusterSize ends Q B z σ := by
    have hFactor : t / 2 * (16 * Z ^ 2 * s) = 2 * s := by dsimp [t]; field_simp; ring
    rw [← Real.exp_log (show 0 < 1 + t by positivity), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [← hFactor, mul_comm (clusterSize ends Q B z σ : ℝ)]
    exact (mul_le_mul_of_nonneg_left hLarge.le (by positivity)).trans
      (mul_le_mul_of_nonneg_right htlog (by positivity))
  calc
    _ ≤ (∫ σ, (1 + t) ^ clusterSize ends Q B z σ ∂μ) / Real.exp (2 * s) :=
      probability_le_integral (Real.exp_pos _) hEvent Integrable.of_finite (fun _ => by positivity)
    _ ≤ 2 * Real.exp (-2 * s) := by
      rw [show -2 * s = -(2 * s) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hMean (Real.exp_nonneg _)

private def consWord : V × List V ↪ List V :=
  ⟨fun p => p.1 :: p.2, fun _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

private def words (B : Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (B.product (words B n)).map consWord

private theorem words_card (B : Finset V) (n : ℕ) : (words B n).card = B.card ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih => rw [words, Finset.card_map, Finset.product_eq_sprod, Finset.card_product, ih, pow_succ']

private def representative (rel : V → V → Prop) (S : Finset V) (xs : List V) : Prop :=
  (∀ x ∈ xs, x ∈ S) ∧ xs.Pairwise fun x y => ¬ rel x y

private theorem representative_cons (rel : V → V → Prop) (S : Finset V) (x : V) (xs : List V) :
    representative rel S (x :: xs) ↔ x ∈ S ∧ representative rel (S.filter (fun y => ¬ rel x y)) xs := by
  simp only [representative, List.mem_cons, List.pairwise_cons, Finset.mem_filter]
  constructor
  · rintro ⟨hS, hRel, hXs⟩
    exact ⟨hS x (Or.inl rfl), fun y hy => ⟨hS y (Or.inr hy), hRel y hy⟩, hXs⟩
  · rintro ⟨hx, hS, hXs⟩
    exact ⟨fun y hy => hy.elim (· ▸ hx) (fun h => (hS y h).1), fun y hy => (hS y hy).2, hXs⟩

private def representativeCount (rel : V → V → Prop) (B S : Finset V) (n : ℕ) : ℕ :=
  ((words B n).filter (representative rel S)).card

private theorem representativeCount_succ (rel : V → V → Prop) {B S : Finset V} (hS : S ⊆ B) (n : ℕ) :
    representativeCount rel B S (n + 1) =
      ∑ z ∈ S, representativeCount rel B (S.filter fun w => ¬ rel z w) n := by
  calc
    _ = ∑ xs ∈ words B (n + 1), if representative rel S xs then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id, representativeCount]
    _ = ∑ z ∈ B, ∑ xs ∈ words B n, if z ∈ S ∧ representative rel (S.filter fun w => ¬ rel z w) xs
          then 1 else 0 := by
      rw [words, Finset.sum_map, Finset.product_eq_sprod, Finset.sum_product]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun xs _ => ?_
      change (if representative rel S (z :: xs) then (1 : ℕ) else 0) = _
      rw [representative_cons]
      split_ifs <;> rfl
    _ = ∑ z ∈ B, if z ∈ S then representativeCount rel B (S.filter fun w => ¬ rel z w) n else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ S <;> simp [hz, representativeCount, Finset.sum_boole]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

/-- At each choice of a representative, at most one cluster's vertices are
removed. This avoids overcounting a successful cluster in the test tail. -/
private theorem representativeCount_lower (rel : V → V → Prop) (B : Finset V) {a m : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (n : ℕ) (S : Finset V) (hSB : S ⊆ B)
    (hMass : ∀ z ∈ S, ((S.filter fun w => rel z w).card : ℝ) ≤ m)
    (hSize : a + (n : ℝ) * m ≤ S.card) : a ^ n ≤ (representativeCount rel B S n : ℝ) := by
  induction n generalizing S with
  | zero =>
    have hNil : representative rel S [] := by simp [representative]
    rw [representativeCount, words, Finset.filter_singleton, ite_eq_left hNil, Finset.card_singleton, pow_zero, Nat.cast_one]
  | succ n ih =>
    have hFirst : a ≤ (S.card : ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) hSize
    rw [representativeCount_succ rel hSB, Nat.cast_sum, pow_succ']
    calc
      _ ≤ (S.card : ℝ) * a ^ n := mul_le_mul_of_nonneg_right hFirst (pow_nonneg ha _)
      _ = ∑ _z ∈ S, a ^ n := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z hz => ?_
        let S' := S.filter fun w => ¬ rel z w
        have hSub : S' ⊆ S := Finset.filter_subset _ _
        apply ih S' (hSub.trans hSB)
        · intro y hy
          apply le_trans _ (hMass y (hSub hy))
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSub)
        · have hCard := congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_filter_add_card_filter_not (s := S) (rel z))
          push_cast at hCard hSize
          exact le_of_sub_nonneg (by linarith [hMass z hz])

private def jointOpen (E : V → Set (ι → Bool)) : List V → Set (ι → Bool)
  | [] => Set.univ
  | z :: zs => disjointOpen (E z) (jointOpen E zs)

private theorem jointOpen_upper (E : V → Set (ι → Bool)) (zs : List V) : IsUpperSet (jointOpen E zs) := by
  cases zs with
  | nil => exact fun _ _ _ _ => Set.mem_univ _
  | cons z zs => exact disjointOpen_upper _ _

private theorem jointOpen_from_witnesses (E : V → Set (ι → Bool)) (zs : List V)
    (W : V → Finset ι) (hDis : zs.Pairwise fun z w => Disjoint (W z) (W w))
    (σ : ι → Bool) (hOpen : ∀ z ∈ zs, W z ⊆ openBonds σ) (hE : ∀ z ∈ zs, bondConfig (W z) ∈ E z) :
    σ ∈ jointOpen E zs := by
  induction zs generalizing σ with
  | nil => exact Set.mem_univ _
  | cons z zs ih =>
    obtain ⟨hDisZ, hDisRest⟩ := List.pairwise_cons.mp hDis
    let J := zs.toFinset.biUnion W
    have hOpenJ : J ⊆ openBonds σ := by
      intro i hi
      obtain ⟨w, hw, hiW⟩ := Finset.mem_biUnion.mp hi
      exact hOpen w (List.mem_cons_of_mem _ (List.mem_toFinset.mp hw)) hiW
    have hDisJ : Disjoint (W z) J := by
      apply Finset.disjoint_left.mpr
      intro i hiz hiJ
      obtain ⟨w, hw, hiW⟩ := Finset.mem_biUnion.mp hiJ
      exact Finset.disjoint_left.mp (hDisZ w (List.mem_toFinset.mp hw)) hiz hiW
    refine ⟨W z, J, hOpen z (by simp), hOpenJ, hDisJ, hE z (by simp), ?_⟩
    apply ih hDisRest (bondConfig J)
    · intro w hw i hi
      rw [openBonds_config]
      exact Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw, hi⟩
    · exact fun w hw => hE w (List.mem_cons_of_mem _ hw)

private theorem jointOpen_probability (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (E : V → Set (ι → Bool)) (hUpper : ∀ z, IsUpperSet (E z)) (B : Finset V)
    {b : ℝ} (hb : 0 ≤ b) (hProb : ∀ z ∈ B, (Measure.pi ν).real (E z) ≤ b)
    (n : ℕ) (zs : List V) (hzs : zs ∈ words B n) : (Measure.pi ν).real (jointOpen E zs) ≤ b ^ n := by
  induction n generalizing zs with
  | zero =>
    have hNil : zs = [] := Finset.mem_singleton.mp hzs
    rw [hNil, jointOpen, pow_zero, probReal_univ]
  | succ n ih =>
    obtain ⟨⟨z, ys⟩, hMem, rfl⟩ := Finset.mem_map.mp hzs
    obtain ⟨hz, hys⟩ := Finset.mem_product.mp hMem
    exact (disjointOpen_le ν (hUpper z) (jointOpen_upper E ys)).trans
      (by simpa only [pow_succ'] using mul_le_mul (hProb z hz) (ih ys hys) measureReal_nonneg hb)

private theorem successfulCount_tail (ν : ι → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (B : Finset V) (E : V → Set (ι → Bool)) (hUpper : ∀ z, IsUpperSet (E z))
    (rel : (ι → Bool) → V → V → Prop) (G : Set (ι → Bool))
    (m b M : ℝ) (hm : 0 ≤ m) (hb : 0 < b) (hM : 0 < M) (hCard : (B.card : ℝ) ≤ M)
    (hProb : ∀ z ∈ B, (Measure.pi ν).real (E z) ≤ b)
    (hMass : ∀ σ ∈ G, ∀ z ∈ B, ((B.filter fun w => rel σ z w).card : ℝ) ≤ m)
    (W : (ι → Bool) → V → Finset ι)
    (hWitness : ∀ σ z, σ ∈ E z → W σ z ⊆ openBonds σ ∧ bondConfig (W σ z) ∈ E z)
    (hDis : ∀ σ u v, σ ∈ E u → σ ∈ E v → ¬rel σ u v → Disjoint (W σ u) (W σ v))
    (n : ℕ) :
    (Measure.pi ν).real {σ | σ ∈ G ∧ (n : ℝ) * m + Real.exp 1 * (M * b) <
      ((B.filter fun z => σ ∈ E z).card : ℝ)} ≤ Real.exp (-(n : ℝ)) := by
  let μ := Measure.pi ν
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  let a := Real.exp 1 * (M * b)
  have ha : 0 < a := by dsimp [a]; positivity
  let N (σ : ι → Bool) := eventCount (words B n) (jointOpen E) σ
  have hMean : (∫ σ, (N σ : ℝ) ∂μ) ≤ (M * b) ^ n := by
    rw [integral_filter_card _ _ (fun _ _ => (Set.to_countable _).measurableSet)]
    calc
      _ ≤ ∑ _ ∈ words B n, b ^ n := Finset.sum_le_sum fun zs hzs =>
        jointOpen_probability ν E hUpper B hb.le hProb n zs hzs
      _ = (B.card : ℝ) ^ n * b ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, words_card, Nat.cast_pow]
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hLarge (σ : ι → Bool) (hσ : σ ∈ G ∧ (n : ℝ) * m + a <
      ((B.filter fun z => σ ∈ E z).card : ℝ)) : a ^ n ≤ (N σ : ℝ) := by
    let S := B.filter fun z => σ ∈ E z
    have hSB : S ⊆ B := Finset.filter_subset _ _
    have hCount : a ^ n ≤ (representativeCount (rel σ) B S n : ℝ) := by
      apply representativeCount_lower (rel σ) B ha.le hm n S hSB
      · intro z hz
        apply le_trans _ (hMass σ hσ.1 z (hSB hz))
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSB)
      · exact (add_comm a _).le.trans hσ.2.le
    apply hCount.trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro zs hzs
    obtain ⟨hWord, hRep⟩ := Finset.mem_filter.mp hzs
    have hPass z (hz : z ∈ zs) : σ ∈ E z := (Finset.mem_filter.mp (hRep.1 z hz)).2
    refine Finset.mem_filter.mpr ⟨hWord, jointOpen_from_witnesses E zs (W σ) ?_ σ
      (fun z hz => (hWitness σ z (hPass z hz)).1) (fun z hz => (hWitness σ z (hPass z hz)).2)⟩
    exact hRep.2.imp_of_mem fun hz hw huv => hDis σ _ _ (hPass _ hz) (hPass _ hw) huv
  calc
    _ ≤ (∫ σ, (N σ : ℝ) ∂μ) / a ^ n :=
      probability_le_integral (pow_pos ha _) hLarge Integrable.of_finite (fun _ => by positivity)
    _ ≤ (M * b) ^ n / a ^ n := div_le_div_of_nonneg_right hMean (by positivity)
    _ = _ := by
      dsimp [a]
      rw [← div_pow, show M * b / (Real.exp 1 * (M * b)) = (Real.exp 1)⁻¹ by field_simp,
        ← Real.exp_neg, ← Real.exp_nat_mul]
      simp

end FiniteBonds

variable {d R : ℕ} {D : Finset (Site d)}

local instance targetDensityIncidentFintype : Fintype (IncidentBond R D) :=
  Fintype.ofInjective (fun e => (⟨e.val.val, by
    obtain ⟨x, hx, hD⟩ := e.property
    exact bond_mem_nearby hx hD⟩ : ↥(nearbyBonds R D))) (by
    intro e f h
    exact Subtype.ext (Subtype.ext (congrArg (fun s : ↥(nearbyBonds R D) => s.val) h)))

private abbrev incidentEnds (i : IncidentBond R D) : Sym2 (Site d) := i.val.val

private def openLabel (p : ℝ) (u : unitInterval) : Bool := decide ((u : ℝ) ≤ p)

private theorem measurable_openLabel (p : ℝ) : Measurable (openLabel p) := by
  apply measurable_to_bool
  rw [show openLabel p ⁻¹' {true} = {u : unitInterval | (u : ℝ) ≤ p} by ext u; simp [openLabel]]
  exact measurableSet_le (by fun_prop : Measurable (Subtype.val : unitInterval → ℝ)) (measurable_const (a := p))

private def thresholdConfig (p : ℝ) (ω : WeakExitWgt R D) : IncidentBond R D → Bool :=
  fun i => openLabel p (ω i)

private def configMarginal (p : ℝ) (i : IncidentBond R D) : Measure Bool :=
  (weakMarginal i).map (openLabel p)

private instance configMarginal_probability (p : ℝ) (i : IncidentBond R D) :
    IsProbabilityMeasure (configMarginal p i) := by unfold configMarginal; infer_instance

private theorem thresholdConfig_measurable (p : ℝ) :
    Measurable (thresholdConfig (R := R) (D := D) p) :=
  Measurable.of_eval fun i => (measurable_openLabel p).comp (measurable_pi_apply i)

private theorem thresholdConfig_probability (p : ℝ) (E : Set (IncidentBond R D → Bool)) :
    (weakExitLaw R D).real (thresholdConfig p ⁻¹' E) = (Measure.pi (configMarginal p)).real E := by
  rw [← map_measureReal_apply (thresholdConfig_measurable p) E.to_countable.measurableSet]
  congr 1
  change (Measure.infinitePi weakMarginal).map (fun ω i => openLabel p (ω i)) = _
  rw [Measure.infinitePi_map_pi weakMarginal (fun _ => measurable_openLabel p), Measure.infinitePi_eq_pi]
  rfl

private theorem hasBonds_thresholdConfig_iff (ω : WeakExitWgt R D) (p : ℝ) {u v : Site d}
    (hu : u ∈ D) :
    hasBonds incidentEnds (openBonds (thresholdConfig p ω)) u v ↔ spreadOpened (weakExitExtend ω) p u v := by
  constructor
  · rintro ⟨i, hi, hiuv⟩
    have hAdj : spreadAdj R u v := by
      have h := i.val.property
      change incidentEnds i ∈ (spreadGraph d R).edgeSet at h
      simpa only [hiuv, SimpleGraph.mem_edgeSet, spreadGraph] using h
    have hWeight : (ω i : ℝ) ≤ p := by simpa [thresholdConfig, openLabel] using mem_openBonds.mp hi
    exact ⟨hAdj, by rwa [weakWeight_incident ω hu hAdj, show incidentEdge hu hAdj = i
      from Subtype.ext (Subtype.ext hiuv.symm)]⟩
  · intro h
    let i : IncidentBond R D := ⟨⟨s(u, v), h.1⟩, u, Sym2.mem_mk_left u v, hu⟩
    refine ⟨i, mem_openBonds.mpr ?_, rfl⟩
    have hWeight : (ω i : ℝ) ≤ p := (weakWeight_incident ω hu h.1) ▸ h.2
    simpa [thresholdConfig, openLabel] using hWeight

private theorem configConnection_thresholdConfig (ω : WeakExitWgt R D) (p : ℝ)
    {Q : Finset (Site d)} (hQD : Q ⊆ D) (z y : Site d) :
    thresholdConfig p ω ∈ configConnection incidentEnds Q z y ↔ ω ∈ connection (Q : Set (Site d)) p z y := by
  have hEdge (u v : Site d) : hasBonds incidentEnds (insideBonds incidentEnds Q (openBonds (thresholdConfig p ω))) u v ↔
      u ∈ Q ∧ v ∈ Q ∧ spreadOpened (weakExitExtend ω) p u v := by
    constructor
    · rintro ⟨i, hi, hiuv⟩
      obtain ⟨hi, hiQ⟩ := Finset.mem_filter.mp hi
      have hu : u ∈ Q := hiQ u (hiuv ▸ Sym2.mem_mk_left u v)
      exact ⟨hu, hiQ v (hiuv ▸ Sym2.mem_mk_right u v),
        (hasBonds_thresholdConfig_iff ω p (hQD hu)).mp ⟨i, hi, hiuv⟩⟩
    · rintro ⟨hu, hv, he⟩
      obtain ⟨i, hi, hiuv⟩ := (hasBonds_thresholdConfig_iff ω p (hQD hu)).mpr he
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, fun w hw => ?_⟩, hiuv⟩
      rw [hiuv, Sym2.mem_iff] at hw
      exact hw.elim (· ▸ hu) (· ▸ hv)
  exact ⟨fun ⟨hz, hy, hPath⟩ => ⟨hz, hy, Relation.ReflTransGen.mono (fun u v => (hEdge u v).mp) z y hPath⟩,
    fun ⟨hz, hy, hPath⟩ => ⟨hz, hy, Relation.ReflTransGen.mono (fun u v => (hEdge u v).mpr) z y hPath⟩⟩

private theorem configConnection_probability (p : ℝ) {Q : Finset (Site d)} (hQD : Q ⊆ D) (z y : Site d) :
    (Measure.pi (configMarginal (R := R) (D := D) p)).real (configConnection incidentEnds Q z y) =
      twoPointIn R (Q : Set (Site d)) p z y := by
  rw [← thresholdConfig_probability, ← connection_probability (fun _ hw => hQD hw)]
  congr 1
  exact Set.ext fun ω => configConnection_thresholdConfig ω p hQD z y

private def configTargetTest (Q : Finset (Site d)) (x : Site d) (L : ℕ) (z : Site d) :
    Set (IncidentBond R D → Bool) := {σ | ∃ y, σ ∈ configConnection incidentEnds Q z y ∧
      (y ∈ cubeRim R (box x L) ∨ ∃ w ∉ D, hasBonds incidentEnds (openBonds σ) y w)}

private theorem configTargetTest_upper (Q : Finset (Site d)) (x : Site d) (L : ℕ) (z : Site d) :
    IsUpperSet (configTargetTest (R := R) (D := D) Q x L z) := by
  rintro σ τ h ⟨y, hy, hyT⟩
  refine ⟨y, configConnection_upper _ _ _ _ h hy, hyT.imp id ?_⟩
  rintro ⟨w, hw, i, hi, he⟩
  exact ⟨w, hw, i, openBonds_mono h hi, he⟩

private theorem configTargetTest_thresholdConfig (ω : WeakExitWgt R D) (h : ℝ) (x : Site d)
    (L : ℕ) (z : Site d) : thresholdConfig ((spreadPc d R : ℝ) + h) ω ∈
      configTargetTest (D ∩ finiteBox x L) x L z ↔ localTargetTest ω h x L z := by
  let Q := D ∩ finiteBox x L
  have hQD : Q ⊆ D := Finset.inter_subset_left
  have hQ : (Q : Set (Site d)) = (D : Set (Site d)) ∩ box x L := by
    simp only [Q, Finset.coe_inter, coe_finiteBox]
  let p : ℝ := (spreadPc d R : ℝ) + h
  have hConn (y : Site d) : thresholdConfig p ω ∈ configConnection incidentEnds Q z y ↔
      pathInSet ((D : Set (Site d)) ∩ box x L) (spreadOpened (weakExitExtend ω) p) z y := by
    rw [configConnection_thresholdConfig ω p hQD, connection, hQ]
    rfl
  constructor
  · rintro ⟨y, hy, hHit⟩
    refine ⟨y, (hConn y).mp hy, hHit.imp id ?_⟩
    rintro ⟨w, hw, hBonds⟩
    exact ⟨w, hw, (hasBonds_thresholdConfig_iff ω p (hQD hy.2.1)).mp hBonds⟩
  · rintro ⟨y, hy, hHit⟩
    refine ⟨y, (hConn y).mpr hy, hHit.imp id ?_⟩
    rintro ⟨w, hw, hOpen⟩
    exact ⟨w, hw, (hasBonds_thresholdConfig_iff ω p hy.2.1.1).mpr hOpen⟩

private def testWitness (Q : Finset (Site d)) (σ : IncidentBond R D → Bool) (z : Site d) :
    Finset (IncidentBond R D) := (openBonds σ).filter fun i =>
  ∃ y ∈ incidentEnds i, joins incidentEnds (insideBonds incidentEnds Q (openBonds σ)) z y

private theorem testWitness_passes (Q : Finset (Site d)) (x : Site d) (L : ℕ)
    (σ : IncidentBond R D → Bool) (z : Site d) (h : σ ∈ configTargetTest Q x L z) :
    testWitness Q σ z ⊆ openBonds σ ∧ bondConfig (testWitness Q σ z) ∈ configTargetTest Q x L z := by
  obtain ⟨y, ⟨hz, hy, hPath⟩, hHit⟩ := h
  let F := insideBonds incidentEnds Q (openBonds σ)
  let W := testWitness Q σ z
  have hS : componentBonds incidentEnds F z ⊆ insideBonds incidentEnds Q W := by
    intro i hi
    obtain ⟨hiF, hComp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hiOpen, hiInside⟩ := Finset.mem_filter.mp hiF
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hiOpen, hComp⟩, hiInside⟩
  refine ⟨Finset.filter_subset _ _, y, ⟨hz, hy, ?_⟩, hHit.imp id ?_⟩
  · rw [openBonds_config]
    exact joins_mono hS (joins_componentBonds hPath)
  · rintro ⟨w, hw, i, hi, he⟩
    refine ⟨w, hw, i, ?_, he⟩
    rw [openBonds_config]
    exact Finset.mem_filter.mpr ⟨hi, y, he ▸ Sym2.mem_mk_left y w, hPath⟩

/-- Even when two local tests leave through the same exterior vertex, a bond
certifying them both would connect their two interior clusters. -/
private theorem testWitness_disjoint {Q : Finset (Site d)} {σ : IncidentBond R D → Bool}
    {z w : Site d} (hz : z ∈ Q) (hw : w ∈ Q) (h : σ ∉ configConnection incidentEnds Q z w) :
    Disjoint (testWitness Q σ z) (testWitness Q σ w) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi, u, hu, hzu⟩ := Finset.mem_filter.mp hi
  obtain ⟨_, v, hv, hwv⟩ := Finset.mem_filter.mp hj
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hu
  rw [ha, Sym2.mem_iff] at hv
  apply h
  refine ⟨hz, hw, hzu.trans (?_ : joins incidentEnds (insideBonds incidentEnds Q (openBonds σ)) u v) |>.trans
    (joins_symm hwv)⟩
  rcases hv with rfl | rfl
  · exact .refl
  · refine .single ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩, ha⟩
    intro y hy
    rw [ha, Sym2.mem_iff] at hy
    rcases hy with rfl | rfl
    · exact joins_inside_endpoint hz hzu
    · exact joins_inside_endpoint hw hwv

private theorem configTargetTestCount_eq (ω : WeakExitWgt R D) (h : ℝ) (x : Site d) (r L : ℕ) :
    ((D ∩ finiteBox x r).filter fun z => thresholdConfig ((spreadPc d R : ℝ) + h) ω ∈
      configTargetTest (D ∩ finiteBox x L) x L z).card = localTargetTestCount ω h x r L := by
  rw [← Set.ncard_coe_finset, localTargetTestCount]
  congr 1
  ext z
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_inter, mem_finiteBox,
    configTargetTest_thresholdConfig, Set.mem_ofPred_eq]
  tauto

private theorem basin_subset_localTargetTest (ω : WeakExitWgt R D) (h : ℝ) (x : Site d)
    {r L : ℕ} (hrL : r ≤ L) :
    C_b ω h ∩ box x r ⊆ {z ∈ box x r | z ∈ D ∧ localTargetTest ω h x L z} := by
  intro z hz
  have hzD : z ∈ D := hz.1.2
  refine ⟨hz.2, hzD, ?_⟩
  let T := (D : Set (Site d)) ∩ box x L
  let edge := spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + h)
  have hzT : z ∈ T := ⟨hzD, (show rad (z - x) ≤ r from hz.2).trans hrL⟩
  have hExit := hz.1.1
  rcases hExit with hOut | ⟨_, y, hy, hPath⟩
  · exact (hOut hzD).elim
  have hTrace {w : Site d} (hp : Relation.ReflTransGen (fun u v => u ∈ D ∧ edge u v) z w) :
      pathInSet T edge z w ∨ localTargetTest ω h x L z := by
    induction hp with
    | refl => exact Or.inl ⟨hzT, hzT, .refl⟩
    | @tail u v _ huv ih =>
      rcases ih with hu | hTest
      · by_cases hv : v ∈ T
        · exact Or.inl ⟨hzT, hv, hu.2.2.tail ⟨hu.2.1, hv, huv.2⟩⟩
        · refine Or.inr ⟨u, hu, ?_⟩
          by_cases hvD : v ∈ D
          · exact Or.inl ⟨hu.2.1.2, v, fun hvB => hv ⟨hvD, hvB⟩, huv.2.1⟩
          · exact Or.inr ⟨v, hvD, huv.2⟩
      · exact Or.inr hTest
  exact (hTrace hPath).resolve_left fun h' => hy h'.2.1.1

private theorem localTargetTest_mono (ω : WeakExitWgt R D) {h h' : ℝ} (hle : h ≤ h')
    {x z : Site d} {L : ℕ} (hTest : localTargetTest ω h x L z) : localTargetTest ω h' x L z := by
  obtain ⟨y, ⟨hz, hy, hPath⟩, hHit⟩ := hTest
  have hOpen {u v : Site d} (he : spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + h) u v) :
      spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + h') u v :=
    ⟨he.1, he.2.trans (add_le_add_right hle _)⟩
  exact ⟨y, ⟨hz, hy, Relation.ReflTransGen.mono (fun _ _ he => ⟨he.1, he.2.1, hOpen he.2.2⟩)
    z y hPath⟩, hHit.imp id (fun ⟨w, hw, he⟩ => ⟨w, hw, hOpen he⟩)⟩

/-- Decreasing the radius constant by `a` is equivalent to applying the
original tests at level `a² * h` and using monotonicity in the level. -/
private theorem localTestBounds_rescale {h₀ c a : ℝ} (ha : 1 ≤ a)
    (hTests : localTestBounds d R h₀ c) : localTestBounds d R (h₀ / a ^ 2) (c / a) := by
  obtain ⟨C, hC, hTests⟩ := hTests
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have ha₂ : 1 ≤ a ^ 2 := one_le_pow₀ ha
  refine ⟨C * a ^ 2, by positivity, fun h hh hh₀ => ?_⟩
  let h' := a ^ 2 * h
  have hle : h ≤ h' := le_mul_of_one_le_left hh.le ha₂
  have hh' : 0 < h' := hh.trans_le hle
  have h'₀ : h' ≤ h₀ := by
    dsimp [h']
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos ha₀)).mp hh₀
  have hScale : (c / a) / Real.sqrt h = c / Real.sqrt h' := by
    rw [show Real.sqrt h' = a * Real.sqrt h by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha₀.le]]
    rw [div_div]
  obtain ⟨hArm, hTest⟩ := hTests h' hh' h'₀
  constructor
  · intro m hm hRadius
    rw [hScale] at hRadius
    refine (measureReal_mono (s₂ := {ω | ∃ y ∈ spreadCluster ω ((spreadPc d R : ℝ) + h') 0,
        m ≤ rad y}) ?_).trans ((hArm m hm hRadius).trans ?_)
    · rintro ω ⟨y, hy, hmy⟩
      exact ⟨y, Relation.ReflTransGen.mono (fun _ _ he =>
        ⟨he.1, he.2.trans (add_le_add_right hle _)⟩) _ _ hy, hmy⟩
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le ha₂) (by positivity)
  · intro D x r hr hrL z hz hzD
    change 4 * r ≤ ⌊(c / a) / Real.sqrt h⌋₊ at hrL
    rw [hScale] at hrL
    have hL : localTestRadius (c / a) h = localTestRadius c h' := by
      unfold localTestRadius
      rw [hScale]
    rw [hL]
    exact (measureReal_mono fun ω hw => localTargetTest_mono ω hle hw).trans
      ((hTest D x r hr hrL z hz hzD).trans (by dsimp [h']; ring_nf; rfl))

section KernelEstimates

private def profile (r : ℕ) (z : Site d) : ℝ := ((r : ℝ) / (r + (rad z : ℝ))) ^ (d - 2)

private theorem profile_bounds {r : ℕ} (hr : 1 ≤ r) (z : Site d) :
    0 < profile r z ∧ profile r z ≤ 1 := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrad : 0 ≤ (rad z : ℝ) := by positivity
  have hden : 0 < (r : ℝ) + rad z := by positivity
  exact ⟨by unfold profile; positivity, pow_le_one₀ (by positivity)
    ((div_le_one hden).mpr (by linarith))⟩

private theorem profile_sum_sq (hd : 6 < d) {r : ℕ} (hr : 1 ≤ r) (S : Finset (Site d)) :
    (∑ w ∈ S, profile r w ^ 2) ≤ 2 * shellCount d * (r : ℝ) ^ d := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hC : 0 ≤ shellCount d := by unfold shellCount; positivity
  let N := S.sup rad + 1
  let u (n : ℕ) : ℝ := (r : ℝ) + n
  have hu (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  have hu₁ (n : ℕ) : (1 : ℝ) ≤ u n := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hLayer (n : ℕ) : (∑ w ∈ S with rad w = n, profile r w ^ 2) ≤
      shellCount d * (r : ℝ) ^ (d + 1) * (u n ^ 2)⁻¹ := by
    let F := S.filter (fun w => rad w = n)
    have hCard : (F.card : ℝ) ≤ shellCount d * ((n : ℝ) + 1) ^ (d - 1) := by
      have hEq : F = S.filter (fun w => shellRadius w = n + 1) := by ext w; simp [F, shellRadius]
      rw [hEq]
      simpa only [Nat.cast_add, Nat.cast_one] using count_layer (by omega : 1 ≤ d) S (n + 1) (by omega)
    have hBase : 0 ≤ (r : ℝ) / u n := by positivity
    have hUnit : (r : ℝ) / u n ≤ 1 := (div_le_one (hu n)).2 (by dsimp [u]; exact le_add_of_nonneg_right (by positivity))
    have hPow := pow_le_pow_of_le_one hBase hUnit (show d + 1 ≤ (d - 2) * 2 by omega)
    calc
      _ = (F.card : ℝ) * ((r : ℝ) / u n) ^ ((d - 2) * 2) := by
        change ∑ w ∈ F, profile r w ^ 2 = _
        calc
          _ = ∑ _w ∈ F, ((r : ℝ) / u n) ^ ((d - 2) * 2) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            rw [profile, (Finset.mem_filter.mp hw).2, pow_mul]
          _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (shellCount d * ((n : ℝ) + 1) ^ (d - 1)) * ((r : ℝ) / u n) ^ (d + 1) :=
        mul_le_mul hCard hPow (pow_nonneg hBase _) (by positivity)
      _ ≤ (shellCount d * u n ^ (d - 1)) * ((r : ℝ) / u n) ^ (d + 1) := by
        gcongr
        dsimp [u]
        linarith
      _ = _ := by
        rw [div_pow, show d + 1 = (d - 1) + 2 by omega, pow_add (u n)]
        field_simp [(hu n).ne']
  have hTelescopes : (∑ n ∈ Finset.range N, (u n ^ 2)⁻¹) ≤ 2 / (r : ℝ) := by
    have hStep (n : ℕ) : (u n ^ 2)⁻¹ ≤ 2 * ((u n)⁻¹ - (u (n + 1))⁻¹) := by
      rw [show u (n + 1) = u n + 1 by simp [u, Nat.cast_add, add_assoc]]
      have hEq : (u n)⁻¹ - (u n + 1)⁻¹ = 1 / (u n * (u n + 1)) := by
        field_simp [(hu n).ne', show (u n + 1) ≠ 0 by positivity]
        ring
      rw [hEq, ← mul_div_assoc, mul_one, ← one_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (hu n).le (sub_nonneg.mpr (hu₁ n))]
    calc
      _ ≤ ∑ n ∈ Finset.range N, 2 * ((u n)⁻¹ - (u (n + 1))⁻¹) := Finset.sum_le_sum fun n _ => hStep n
      _ = 2 * ((u 0)⁻¹ - (u N)⁻¹) := by
        rw [← Finset.mul_sum]
        rw [Finset.sum_range_sub' (fun n => (u n)⁻¹)]
      _ ≤ 2 / (r : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [u] using (sub_le_self (u 0)⁻¹ (by positivity : 0 ≤ (u N)⁻¹)))
          (by norm_num)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range N)
    (fun w hw => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := rad) hw)))]
  calc
    _ ≤ ∑ n ∈ Finset.range N, shellCount d * (r : ℝ) ^ (d + 1) * (u n ^ 2)⁻¹ :=
      Finset.sum_le_sum fun n _ => hLayer n
    _ ≤ (shellCount d * (r : ℝ) ^ (d + 1)) * (2 / (r : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hTelescopes (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

private theorem profile_convolution (hd : 6 < d) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (r : ℕ), 1 ≤ r → ∀ (S : Finset (Site d)) (x z : Site d),
      (∑ w ∈ S, k 2 (z - w) * profile r (w - x) ^ 2) ≤ K * (r : ℝ) ^ 2 * profile r (z - x) := by
  let q := d - 2
  let A : ℝ := 2 ^ q
  let C := shellCount d
  have hC : 0 ≤ C := by dsimp [C, shellCount]; positivity
  refine ⟨2 * A * C + A ^ 2 * C, by positivity, fun r hr S x z => ?_⟩
  let M := r + rad (z - x)
  let ψ := profile r (z - x)
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hM : (0 : ℝ) < M := by dsimp [M]; push_cast; positivity
  have hψ : 0 < ψ := (profile_bounds hr _).1
  have hψEq : ψ = ((r : ℝ) / M) ^ q := by simp [ψ, profile, M, q]
  let far (w : Site d) := (M : ℝ) ≤ 2 * (1 + (rad (z - w) : ℝ))
  have hFar (w : Site d) (hw : far w) : k 2 (z - w) ≤ (A / (r : ℝ) ^ q) * ψ := by
    rw [kernel_two_eq_inv_pow (by omega : 2 ≤ d), ← one_div]
    calc
      _ ≤ (2 / (M : ℝ)) ^ q := pow_le_pow_left₀ (by positivity)
        ((div_le_div_iff₀ (by positivity) hM).mpr (by dsimp [far] at hw; linarith)) _
      _ = _ := by rw [hψEq, div_pow, div_pow]; dsimp [A]; field_simp
  have hProfile (w : Site d) (hw : ¬ far w) : profile r (w - x) ≤ A * ψ := by
    have h := rad_triangle z w x
    simp only [far, M, Nat.cast_add, not_le] at hw
    rw [profile, hψEq]
    dsimp [A]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ (d - 2)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) hM).mpr
    have hNear : (M : ℝ) ≤ 2 * ((r : ℝ) + rad (w - x)) := by dsimp [M]; push_cast; linarith
    nlinarith [mul_le_mul_of_nonneg_left hNear hr₀.le]
  have hFarSum : (∑ w ∈ S.filter far, k 2 (z - w) * profile r (w - x) ^ 2) ≤
      (2 * A * C) * (r : ℝ) ^ 2 * ψ := by
    let F := S.filter far
    have hMass : (∑ w ∈ F, profile r (w - x) ^ 2) ≤ 2 * C * (r : ℝ) ^ d := by
      simpa only [Finset.sum_image (fun _ _ _ _ h => sub_left_injective h)] using
        profile_sum_sq hd hr (F.image (· - x))
    calc
      _ ≤ ∑ w ∈ F, ((A / (r : ℝ) ^ q) * ψ) * profile r (w - x) ^ 2 :=
        Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right (hFar w (Finset.mem_filter.mp hw).2) (by positivity)
      _ ≤ ((A / (r : ℝ) ^ q) * ψ) * (2 * C * (r : ℝ) ^ d) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hMass (by positivity)
      _ = _ := by
        have hEq : (r : ℝ) ^ d = (r : ℝ) ^ q * (r : ℝ) ^ 2 := by rw [← pow_add]; congr 1; dsimp [q]; omega
        rw [hEq]; field_simp
  have hNearSum : (∑ w ∈ S.filter (fun w => ¬ far w), k 2 (z - w) * profile r (w - x) ^ 2) ≤
      (A ^ 2 * C) * (r : ℝ) ^ 2 * ψ := by
    let G := S.filter (fun w => ¬ far w)
    have hMass : (∑ w ∈ G, k 2 (z - w)) ≤ C * (M : ℝ) ^ 2 := by
      exact WP2.lattice_kernel_row_mass (by omega) z G M (fun w hw => by
        have h := lt_of_not_ge (Finset.mem_filter.mp hw).2
        exact_mod_cast (show (rad (z - w) : ℝ) < M by linarith))
    have hAbsorb : (M : ℝ) ^ 2 * ψ ≤ (r : ℝ) ^ 2 := by
      have hUnit : (r : ℝ) / M ≤ 1 := (div_le_one hM).mpr (by
        dsimp [M]; push_cast; exact le_add_of_nonneg_right (by positivity))
      rw [hψEq]
      calc
        _ ≤ (M : ℝ) ^ 2 * ((r : ℝ) / M) ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) hUnit (by dsimp [q]; omega)) (by positivity)
        _ = _ := by rw [div_pow]; field_simp
    calc
      _ ≤ ∑ w ∈ G, k 2 (z - w) * (A * ψ) ^ 2 := Finset.sum_le_sum fun w hw =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (profile_bounds hr _).1.le
          (hProfile w (Finset.mem_filter.mp hw).2) _) (by unfold k; positivity)
      _ ≤ (C * (M : ℝ) ^ 2) * (A * ψ) ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hMass (sq_nonneg _)
      _ = (A ^ 2 * C * ψ) * ((M : ℝ) ^ 2 * ψ) := by ring
      _ ≤ _ := by calc
        _ ≤ (A ^ 2 * C * ψ) * (r : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hAbsorb (by positivity)
        _ = _ := by ring
  rw [← Finset.sum_filter_add_sum_filter_not S far]
  exact (add_le_add hFarSum hNearSum).trans_eq (by ring)

end KernelEstimates

private theorem profile_on_box (x y : Site d) {r : ℕ} (hr : 1 ≤ r) (hy : y ∈ box x r) :
    1 ≤ (2 : ℝ) ^ (d - 2) * profile r (y - x) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hy' : (rad (y - x) : ℝ) ≤ r := Nat.cast_le.mpr hy
  rw [profile, ← mul_pow, ← one_pow (d - 2)]
  apply pow_le_pow_left₀ (by norm_num) _ _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  linarith

private theorem targetDensity_of_local (hd : 6 < d) {h₀ c_arm c_cube : ℝ}
    (hc : 0 < c_arm) (hcube : c_arm ^ 2 ≤ c_cube) (hTests : localTestBounds d R h₀ c_arm)
    (hLocal : cubeTwoPointBounds d R c_cube) : targetDensityBounds d R h₀ c_arm := by
  obtain ⟨Ctest, hCtest, hTest⟩ := hTests
  obtain ⟨Ctwo, hCtwo, hTwo⟩ := hLocal
  obtain ⟨K, hK, hKconv⟩ := profile_convolution hd
  let A : ℝ := 2 ^ (d - 2)
  let H := 1 + Ctwo * K * (A ^ 2 + 1)
  let V : ℝ := 3 ^ d
  let C := 1 + 2 * V + 32 * H ^ 2 + Real.exp 1 * V * Ctest
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h s hh hh₀ hs r hr L hL D x
  dsimp only
  let Q := D ∩ finiteBox x L
  let B := D ∩ finiteBox x r
  let p : ℝ := (spreadPc d R : ℝ) + h
  let ν := configMarginal (R := R) (D := D) p
  let μ := Measure.pi ν
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi ν))
  let E (z : Site d) := configTargetTest (R := R) (D := D) Q x L z
  let ψ (z : Site d) := profile r (z - x)
  let Z := H * (r : ℝ) ^ 2
  let m := 16 * Z ^ 2 * s
  let b := Ctest * h
  let M := V * (r : ℝ) ^ d
  let n := ⌈s⌉₊
  have hr₀ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hr₀)
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  have hQD : Q ⊆ D := Finset.inter_subset_left
  have hBQ : B ⊆ Q := by
    intro z hz
    obtain ⟨hzD, hzB⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨hzD, (mem_finiteBox ..).mpr
      ((mem_finiteBox ..).mp hzB |>.trans (by omega : r ≤ L))⟩
  have hBox : ∀ z ∈ Q, z ∈ box x L := fun z hz => (mem_finiteBox ..).mp (Finset.mem_inter.mp hz).2
  have hCard : (B.card : ℝ) ≤ M := by
    calc
      _ ≤ ((finiteBox x r).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      _ = (2 * (r : ℝ) + 1) ^ d := by rw [card_finiteBox]; push_cast; rfl
      _ ≤ M := by dsimp [M, V]; rw [← mul_pow]; gcongr; linarith
  have hRadius : h * (L : ℝ) ^ 2 ≤ c_cube := by
    have hFloor : (L : ℝ) ≤ c_arm / Real.sqrt h := Nat.floor_le (by positivity)
    have hBound := (le_div_iff₀ (Real.sqrt_pos.2 hh)).mp hFloor
    have hSquare := pow_le_pow_left₀ (by positivity) hBound 2
    rw [mul_pow, Real.sq_sqrt hh.le, mul_comm] at hSquare
    exact hSquare.trans hcube
  have hPair (z y : Site d) (hz : z ∈ Q) (hy : y ∈ Q) :
      μ.real (configConnection incidentEnds Q z y) ≤ Ctwo * k 2 (z - y) := by
    rw [show μ = Measure.pi (configMarginal p) from rfl, configConnection_probability p hQD z y,
      kernel_sub_comm]
    have hEll : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hSub : (Q : Set (Site d)) ⊆ box x ⌊(L : ℝ)⌋₊ := fun z hz => by simpa using hBox z hz
    exact (hTwo x L h hEll (by positivity) hRadius Q hSub z hz y hy).1
  have hRows (S : Finset (Site d)) (hSQ : S ⊆ Q) (z : Site d) (hz : z ∈ Q) :
      (∑ w ∈ S, μ.real (configConnection incidentEnds Q z w) * ψ w ^ 2) ≤
        Ctwo * K * (r : ℝ) ^ 2 * ψ z := by
    calc
      _ ≤ ∑ w ∈ S, Ctwo * (k 2 (z - w) * ψ w ^ 2) := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hPair z w hz (hSQ hw)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hKconv r hr S x z) hCtwo.le).trans_eq (by dsimp [ψ]; ring)
  have hBranch (z : Site d) (hz : z ∈ Q) :
      (∑ w ∈ Q, μ.real (configConnection incidentEnds Q z w) * ψ w ^ 2) ≤ Z * ψ z := by
    refine (hRows Q Subset.rfl z hz).trans ?_
    have hCoef : Ctwo * K ≤ H := by
      dsimp only [H]
      nlinarith only [mul_nonneg (mul_nonneg hCtwo.le hK) (sq_nonneg A)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (sq_nonneg _))
      (profile_bounds hr _).1.le
  have hLeaf (z : Site d) (hz : z ∈ Q) :
      (∑ w ∈ B, μ.real (configConnection incidentEnds Q z w)) ≤ Z * ψ z := by
    calc
      _ ≤ ∑ w ∈ B, A ^ 2 * (μ.real (configConnection incidentEnds Q z w) * ψ w ^ 2) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have h := profile_on_box x w hr ((mem_finiteBox ..).mp (Finset.mem_inter.mp hw).2)
        have hOne : 1 ≤ (A * ψ w) ^ 2 := one_le_pow₀ h
        calc
          _ ≤ μ.real (configConnection incidentEnds Q z w) * (A * ψ w) ^ 2 :=
            le_mul_of_one_le_right measureReal_nonneg hOne
          _ = _ := by ring
      _ ≤ A ^ 2 * (Ctwo * K * (r : ℝ) ^ 2 * ψ z) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hRows B hBQ z hz) (sq_nonneg _)
      _ ≤ _ := by
        rw [show A ^ 2 * (Ctwo * K * (r : ℝ) ^ 2 * ψ z) = (Ctwo * K * A ^ 2) * (r : ℝ) ^ 2 * ψ z by ring]
        have hCoef : Ctwo * K * A ^ 2 ≤ H := by
          dsimp only [H]
          nlinarith only [mul_nonneg hCtwo.le hK]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (sq_nonneg _))
          (profile_bounds hr _).1.le
  let G : Set (IncidentBond R D → Bool) := {σ | ∀ z ∈ B, (clusterSize incidentEnds Q B z σ : ℝ) ≤ m}
  have hBad : μ.real Gᶜ ≤ (2 * M) * Real.exp (-2 * s) := by
    have hCover : Gᶜ ⊆ ⋃ z ∈ B, {σ | m < (clusterSize incidentEnds Q B z σ : ℝ)} := by
      intro σ hσ
      change ¬ (∀ z ∈ B, (clusterSize incidentEnds Q B z σ : ℝ) ≤ m) at hσ
      push Not at hσ
      obtain ⟨z, hz, hLarge⟩ := hσ
      exact Set.mem_iUnion₂.mpr ⟨z, hz, hLarge⟩
    refine (measureReal_mono hCover (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    calc
      _ ≤ ∑ _ ∈ B, 2 * Real.exp (-2 * s) := Finset.sum_le_sum fun z hz =>
        clusterSize_tail ν incidentEnds Q B ψ Z hZ (fun w => ⟨(profile_bounds hr _).1.le,
          (profile_bounds hr _).2⟩) hLeaf hBranch z (hBQ hz) s
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm (B.card : ℝ), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (by norm_num)) (Real.exp_nonneg _)
  have hPass (z : Site d) (hz : z ∈ B) : μ.real (E z) ≤ b := by
    obtain ⟨hzD, hzB⟩ := Finset.mem_inter.mp hz
    have hEq : thresholdConfig p ⁻¹' E z = {ω | localTargetTest ω h x L z} :=
      Set.ext fun ω => configTargetTest_thresholdConfig ω h x L z
    rw [show μ = Measure.pi (configMarginal p) from rfl, ← thresholdConfig_probability, hEq]
    exact (hTest h hh hh₀).2 D x r hr hL z ((mem_finiteBox ..).mp hzB) hzD
  let rel (σ : IncidentBond R D → Bool) (z w : Site d) := σ ∈ configConnection incidentEnds Q z w
  have hGood : μ.real {σ | σ ∈ G ∧ (n : ℝ) * m + Real.exp 1 * (M * b) <
      ((B.filter fun z => σ ∈ E z).card : ℝ)} ≤ Real.exp (-(n : ℝ)) :=
    successfulCount_tail ν B E (configTargetTest_upper Q x L) rel G m b M (by dsimp [m]; positivity)
      (by dsimp [b]; positivity) (by dsimp [M, V]; positivity) hCard hPass
      (fun σ hσ z hz => hσ z hz) (testWitness Q) (testWitness_passes Q x L)
      (fun σ z w hz hw h => by
        obtain ⟨_, hz, _⟩ := hz
        obtain ⟨_, hw, _⟩ := hw
        exact testWitness_disjoint hz.1 hw.1 h) n
  let threshold := C * (s ^ (2 : ℕ) * (r : ℝ) ^ (4 : ℕ) + h * (r : ℝ) ^ d)
  let tail := C * (r : ℝ) ^ d * Real.exp (-s)
  have hn : s ≤ (n : ℝ) := Nat.le_ceil s
  have hn₂ : (n : ℝ) ≤ 2 * s := (Nat.ceil_lt_add_one hs₀).le.trans (by linarith)
  have hThreshold : (n : ℝ) * m + Real.exp 1 * (M * b) ≤ threshold := by
    have hFirst : (n : ℝ) * m ≤ (32 * H ^ 2) * (s ^ 2 * (r : ℝ) ^ 4) := by
      refine (mul_le_mul_of_nonneg_right hn₂ (by dsimp [m]; positivity)).trans_eq ?_
      dsimp only [m, Z]
      ring
    have hSecond : Real.exp 1 * (M * b) = (Real.exp 1 * V * Ctest) * (h * (r : ℝ) ^ d) := by
      dsimp only [M, b]
      ring
    rw [hSecond]
    refine (add_le_add_left hFirst _).trans ?_
    dsimp only [threshold]
    rw [mul_add]
    apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ (by positivity)
    · dsimp only [C]
      linarith [show 0 ≤ V by dsimp [V]; positivity, show 0 ≤ Real.exp 1 * V * Ctest by positivity]
    · dsimp only [C]
      linarith [show 0 ≤ V by dsimp [V]; positivity, sq_nonneg H]
  have hCover : {σ | threshold < ((B.filter fun z => σ ∈ E z).card : ℝ)} ⊆
      Gᶜ ∪ {σ | σ ∈ G ∧ (n : ℝ) * m + Real.exp 1 * (M * b) <
        ((B.filter fun z => σ ∈ E z).card : ℝ)} := by
    intro σ hσ
    by_cases hg : σ ∈ G
    · exact Or.inr ⟨hg, hThreshold.trans_lt hσ⟩
    · exact Or.inl hg
  have hExp₁ : Real.exp (-(n : ℝ)) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have hExp₂ : Real.exp (-2 * s) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have hTail : (2 * M) * Real.exp (-2 * s) + Real.exp (-(n : ℝ)) ≤ tail := by
    have hRpow : (1 : ℝ) ≤ (r : ℝ) ^ d := one_le_pow₀ hr₀
    calc
      _ ≤ (2 * M) * Real.exp (-s) + (r : ℝ) ^ d * Real.exp (-s) := add_le_add
        (mul_le_mul_of_nonneg_left hExp₂ (by positivity))
        (hExp₁.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hRpow))
      _ = (1 + 2 * V) * (r : ℝ) ^ d * Real.exp (-s) := by dsimp only [M]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp only [C]; linarith [sq_nonneg H, show 0 ≤ Real.exp 1 * V * Ctest by positivity])
        (by positivity)) (Real.exp_nonneg _)
  have hTestTail : (weakExitLaw R D).real {ω | threshold < (localTargetTestCount ω h x r L : ℝ)} ≤ tail := by
    have hEq : {ω | threshold < (localTargetTestCount ω h x r L : ℝ)} =
        thresholdConfig p ⁻¹' {σ | threshold < ((B.filter fun z => σ ∈ E z).card : ℝ)} := by
      ext ω
      change (threshold < (localTargetTestCount ω h x r L : ℝ)) ↔
        threshold < ((B.filter fun z => thresholdConfig p ω ∈ E z).card : ℝ)
      rw [configTargetTestCount_eq]
    rw [hEq, thresholdConfig_probability]
    exact (measureReal_mono hCover (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
      ((add_le_add hBad hGood).trans hTail))
  refine ⟨hTestTail, (measureReal_mono ?_).trans hTestTail⟩
  intro ω hω
  change threshold < ((C_b ω h ∩ box x r).ncard : ℝ) at hω
  change threshold < (localTargetTestCount ω h x r L : ℝ)
  exact hω.trans_le (Nat.cast_le.mpr (Set.ncard_le_ncard
    (basin_subset_localTargetTest ω h x (by omega : r ≤ L))
    ((finiteBox x r).finite_toSet.subset fun _ hz => (mem_finiteBox ..).mpr hz.1)))

/-- Lemma 18. The cutoff in Lemma 17 is reduced to fit the cube two-point
bound supplied by Lemma 8, with Lemma 17's bounds carried to the new cutoff. -/
theorem targetDensity_proved (percolationInputs : paperLemPercolationInputs)
    (localTests : paperLemLocalTests) : paperLemTargetDensity := by
  intro d R mf b_max hb_max
  obtain ⟨h₀, hh₀, hh₀max, c, hc, hTests⟩ := localTests d R mf b_max hb_max
  obtain ⟨c_cube, hc_cube, hCube⟩ := local_proved percolationInputs d R mf
  let a := 1 + c / Real.sqrt c_cube
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hRange : (c / a) ^ 2 ≤ c_cube := by
    have hLe : c / a ≤ Real.sqrt c_cube := by
      apply (div_le_iff₀ ha₀).mpr
      dsimp only [a]
      rw [mul_add, mul_one, mul_div_cancel₀ _ (Real.sqrt_pos.2 hc_cube).ne']
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    exact (pow_le_pow_left₀ (by positivity) hLe 2).trans_eq (Real.sq_sqrt hc_cube.le)
  have hTests' := localTestBounds_rescale ha hTests
  refine ⟨h₀ / a ^ 2, by positivity, ?_, c / a, by positivity, hTests',
    targetDensity_of_local mf.dim_gt_six (by positivity) hRange hTests' hCube⟩
  exact (div_le_self hh₀.le (one_le_pow₀ ha)).trans hh₀max

end MSF.Highdim
