import MSF10.OdeBlock
import MSF.Highdim.BK

/-! The deleted-edge lower bound on the susceptibility derivative. -/

noncomputable section

namespace MSF10

open Filter Function MeasureTheory ProbabilityTheory Set
open MSF.Highdim
open WP2 (Site)
open scoped Classical ENNReal Topology

open private spreadLaw_probability spreadWeight_eq_label measurable_reachable
  labelInfo measurableSet_labelInfo spreadLaw_real_inter
  markEvent markEvent_real from MSF.Highdim.ProofForestLower
open private spreadAdj_translate from MSF.Highdim.ProofPropUpper
open private chi_one_le unitSteps mem_unitSteps card_unitSteps tau_param_mono from MSF10.Subcritical
open private volumeOpen deletedBondSet closedPivotalEvent pivotalContribution reach_add_bond
  connection connectionEvent connection_eq_tau cluster_finite_ae deletedTau_le_tau
  volumeConfig volumeConfig_prob finiteConnection_upper finiteConnection_preimage
  bond_has_endpoints matrix_cube_eq_chain chainTerm pullLabels pullLabels_preserving
  opened_pullLabels coordinatePerm coordinatePerm_adj constant_on_neighbours adj_sub
  eOne_adj increment_le_of_hasDerivAt infraredBound_mono
  from MSF10.OdeBlock

attribute [local instance] spreadLaw_probability

local notation "Sites" => Site dd
local notation "Bond" => SpreadBond dd 1
local notation "Label" => SpreadWgt dd 1
local notation "P" => spreadLaw dd 1

private abbrev Reaches (S : Set Bond) (p : ℝ) (ω : Label) :=
  Relation.ReflTransGen (volumeOpen S none ω p)

private def connectionOn (S : Set Bond) (p : ℝ) (a b : Sites) : Set Label :=
  {ω | Reaches S p ω a b}

private theorem mem_volumeOpen {S : Set Bond} {p : ℝ} {ω : Label} {a b : Sites} :
    volumeOpen S none ω p a b ↔
      ∃ i ∈ S, i.val = s(a, b) ∧ (ω i : ℝ) ≤ p := by
  simp [volumeOpen]

private theorem volumeOpen_iff {S : Set Bond} {p : ℝ} {ω : Label} {a b : Sites} :
    volumeOpen S none ω p a b ↔
      spreadOpened ω p a b ∧ ∃ i ∈ S, i.val = s(a, b) := by
  rw [mem_volumeOpen]
  constructor
  · rintro ⟨i, hi, he, ho⟩
    have hab : spreadAdj 1 a b := by
      have h := i.property
      rwa [he] at h
    refine ⟨⟨hab, ?_⟩, i, hi, he⟩
    rw [spreadWeight_eq_label ω hab, ← (Subtype.ext he : i = ⟨s(a, b), hab⟩)]
    exact ho
  · rintro ⟨⟨hab, ho⟩, i, hi, he⟩
    refine ⟨i, hi, he, ?_⟩
    rwa [spreadWeight_eq_label ω hab, ← (Subtype.ext he : i = ⟨s(a, b), hab⟩)] at ho

private theorem volumeOpen_symm {S : Set Bond} {i : Option Bond} {p : ℝ} {ω : Label}
    {a b : Sites} (h : volumeOpen S i ω p a b) : volumeOpen S i ω p b a := by
  obtain ⟨j, hj, he, ho⟩ := h
  exact ⟨j, hj, he.trans Sym2.eq_swap, ho⟩

private theorem volumeOpen_mono {S T : Set Bond} {p : ℝ} {ω : Label} {a b : Sites}
    (hST : S ⊆ T) (h : volumeOpen S none ω p a b) : volumeOpen T none ω p a b := by
  obtain ⟨i, hi, he, ho⟩ := h
  exact ⟨i, hST hi, he, ho⟩

private theorem reaches_symm {S : Set Bond} {p : ℝ} {ω : Label} {a b : Sites}
    (h : Reaches S p ω a b) : Reaches S p ω b a := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.head (volumeOpen_symm he)

private theorem reaches_mono {S T : Set Bond} {p : ℝ} {ω : Label} {a b : Sites}
    (hST : S ⊆ T) (h : Reaches S p ω a b) : Reaches T p ω a b :=
  h.mono (fun _ _ => volumeOpen_mono hST) a b

private theorem connectionOn_measurable (S : Set Bond) (p : ℝ) (a b : Sites) :
    MeasurableSet (connectionOn S p a b) := by
  apply (measurable_reachable ?_ a b).setOf
  intro x y
  simp_rw [mem_volumeOpen]
  exact .exists fun i => measurable_const.and
    (measurable_const.and ((measurable_subtype_coe.comp (measurable_pi_apply i)).le'
      measurable_const))

private theorem reaches_of_eqOn {S : Set Bond} {p : ℝ} {ω η : Label}
    (heq : EqOn ω η S) {a b : Sites} (h : Reaches S p ω a b) : Reaches S p η a b := by
  apply h.mono _ a b
  rintro x y ⟨i, hi, he, ho⟩
  exact ⟨i, hi, he, by rwa [← heq hi]⟩

private theorem connectionOn_info (S : Set Bond) (p : ℝ) (a b : Sites) :
    MeasurableSet[labelInfo S] (connectionOn S p a b) :=
  measurableSet_labelInfo (connectionOn_measurable S p a b) fun _ _ heq h =>
    reaches_of_eqOn heq h

private theorem volumeOpen_deleted {p : ℝ} {ω : Label} {u v x y : Sites} :
    volumeOpen (deletedBondSet u v) none ω p x y ↔
      spreadOpened ω p x y ∧ s(x, y) ≠ s(u, v) := by
  rw [volumeOpen_iff]
  refine ⟨fun ⟨h, i, hi, he⟩ => ⟨h, he ▸ hi⟩, fun ⟨h, hd⟩ => ?_⟩
  exact ⟨h, ⟨s(x, y), h.1⟩, hd, rfl⟩

private theorem volumeOpen_univ {p : ℝ} {ω : Label} {x y : Sites} :
    volumeOpen (univ : Set Bond) none ω p x y ↔ spreadOpened ω p x y := by
  rw [volumeOpen_iff]
  exact ⟨And.left, fun h => ⟨h, ⟨s(x, y), h.1⟩, mem_univ _, rfl⟩⟩

private theorem deletedTau_eq (p : ℝ) (u v a b : Sites) :
    deletedTau p u v a b = (P).real (connectionOn (deletedBondSet u v) p a b) := by
  unfold deletedTau
  apply congrArg (P).real
  ext ω
  change Relation.ReflTransGen (fun x y => spreadOpened ω p x y ∧
    s(x, y) ≠ s(u, v)) a b ↔ Reaches (deletedBondSet u v) p ω a b
  exact ⟨fun h => h.mono (fun _ _ => volumeOpen_deleted.mpr) a b,
    fun h => h.mono (fun _ _ => volumeOpen_deleted.mp) a b⟩

private theorem deletedTau_symm (p : ℝ) (u v a b : Sites) :
    deletedTau p u v a b = deletedTau p u v b a := by
  simp only [deletedTau_eq]
  congr 1
  exact Set.ext fun _ => ⟨reaches_symm, reaches_symm⟩

private theorem deletedBondSet_swap (u v : Sites) : deletedBondSet v u = deletedBondSet u v := by
  unfold deletedBondSet
  rw [Sym2.eq_swap (a := v) (b := u)]

/-- The cluster of `u` in the configuration with the bond `{u,v}` deleted. -/
def deletedCluster (p : ℝ) (u v : Sites) (ω : Label) : Set Sites :=
  {b | Reaches (deletedBondSet u v) p ω u b}

private def exteriorBonds (A : Set Sites) : Set Bond :=
  {i | ∀ z ∈ i.val, z ∉ A}

private def complementConnection (p : ℝ) (u v : Sites) (A : Set Sites) (a b : Sites) :
    Set Label :=
  {ω | a ∉ A ∧ b ∉ A ∧ Reaches (deletedBondSet u v ∩ exteriorBonds A) p ω a b}

/-- The deleted two-point function on the subgraph induced by the complement of `A`. -/
def deletedComplementTau (p : ℝ) (u v : Sites) (A : Set Sites) (a b : Sites) : ℝ :=
  (P).real (complementConnection p u v A a b)

/-- In the deleted configuration, `a` reaches the tail `u` and the head `v` reaches
`b` in the complement of the exposed cluster. -/
def orientedPivotalEvent (p : ℝ) (u v a b : Sites) : Set Label :=
  {ω | a ∈ deletedCluster p u v ω ∧ ω ∈ complementConnection p u v (deletedCluster p u v ω) v b}

private theorem complementConnection_subset (p : ℝ) (u v : Sites) (A : Set Sites) (a b : Sites) :
    complementConnection p u v A a b ⊆ connectionOn (deletedBondSet u v) p a b :=
  fun _ h => reaches_mono inter_subset_left h.2.2

private theorem complementConnection_measurable (p : ℝ) (u v : Sites) (A : Set Sites)
    (a b : Sites) : MeasurableSet (complementConnection p u v A a b) :=
  (measurable_const.and (measurable_const.and
    (measurableSet_setOfPred.mp (connectionOn_measurable (deletedBondSet u v ∩ exteriorBonds A)
      p a b)))).setOf

private theorem complementConnection_info (p : ℝ) (u v : Sites) (A : Set Sites) (a b : Sites) :
    MeasurableSet[labelInfo (exteriorBonds A)] (complementConnection p u v A a b) :=
  measurableSet_labelInfo (complementConnection_measurable p u v A a b)
    fun _ _ heq h => ⟨h.1, h.2.1, reaches_of_eqOn (heq.mono inter_subset_right) h.2.2⟩

private theorem reaches_outside_cluster {p : ℝ} {u v a b : Sites} {ω : Label}
    (ha : a ∉ deletedCluster p u v ω) (h : Reaches (deletedBondSet u v) p ω a b) :
    Reaches (deletedBondSet u v ∩ exteriorBonds (deletedCluster p u v ω)) p ω a b := by
  induction h with
  | refl => exact .refl
  | @tail x y hx hy ih =>
    obtain ⟨i, hi, he, ho⟩ := hy
    have hxy : volumeOpen (deletedBondSet u v) none ω p x y := ⟨i, hi, he, ho⟩
    refine ih.tail ⟨i, ⟨hi, ?_⟩, he, ho⟩
    intro z hz hzu
    rw [he, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact ha (hzu.trans (reaches_symm hx))
    · exact ha (hzu.trans (reaches_symm (hx.tail hxy)))

private theorem mem_orientedPivotalEvent {p : ℝ} {u v a b : Sites} {ω : Label} :
    ω ∈ orientedPivotalEvent p u v a b ↔
      ω ∈ connectionOn (deletedBondSet u v) p u a ∧
      ω ∉ connectionOn (deletedBondSet u v) p u b ∧
      ω ∈ connectionOn (deletedBondSet u v) p v b := by
  refine ⟨fun h => ⟨h.1, h.2.2.1, reaches_mono inter_subset_left h.2.2.2⟩, ?_⟩
  intro ⟨ha, hb, hvb⟩
  have hv : v ∉ deletedCluster p u v ω := fun h => hb (h.trans hvb)
  exact ⟨ha, hv, hb, reaches_outside_cluster hv hvb⟩

private theorem orientedPivotalEvent_eq (p : ℝ) (u v a b : Sites) :
    orientedPivotalEvent p u v a b =
      connectionOn (deletedBondSet u v) p u a ∩
        ((connectionOn (deletedBondSet u v) p u b)ᶜ ∩ connectionOn (deletedBondSet u v) p v b) :=
  Set.ext fun _ => mem_orientedPivotalEvent

private theorem orientedPivotalEvent_info (p : ℝ) (u v a b : Sites) :
    MeasurableSet[labelInfo (deletedBondSet u v)] (orientedPivotalEvent p u v a b) := by
  rw [orientedPivotalEvent_eq]
  exact (connectionOn_info _ _ _ _).inter
    ((connectionOn_info _ _ _ _).compl.inter (connectionOn_info _ _ _ _))

private theorem orientedPivotalEvent_measurable (p : ℝ) (u v a b : Sites) :
    MeasurableSet (orientedPivotalEvent p u v a b) := by
  rw [orientedPivotalEvent_eq]
  exact (connectionOn_measurable _ _ _ _).inter
    ((connectionOn_measurable _ _ _ _).compl.inter (connectionOn_measurable _ _ _ _))

private def clusterSlice (p : ℝ) (u v : Sites) (A : Finset Sites) : Set Label :=
  {ω | deletedCluster p u v ω = (A : Set Sites)}

private theorem clusterSlice_measurable (p : ℝ) (u v : Sites) (A : Finset Sites) :
    MeasurableSet (clusterSlice p u v A) := by
  have h : clusterSlice p u v A = ⋂ z : Sites,
      if z ∈ A then connectionOn (deletedBondSet u v) p u z
        else (connectionOn (deletedBondSet u v) p u z)ᶜ := by
    ext ω
    simp only [clusterSlice, mem_ofPred_eq, Set.ext_iff, mem_iInter, Finset.mem_coe]
    apply forall_congr'
    intro z
    by_cases hz : z ∈ A <;> simp [hz, deletedCluster, connectionOn]
  rw [h]
  exact MeasurableSet.iInter fun z => by split <;>
    first | exact connectionOn_measurable _ _ _ _ | exact (connectionOn_measurable _ _ _ _).compl

private theorem clusterSlice_info (p : ℝ) (u v : Sites) (A : Finset Sites) :
    MeasurableSet[labelInfo (exteriorBonds (A : Set Sites))ᶜ] (clusterSlice p u v A) := by
  refine measurableSet_labelInfo (clusterSlice_measurable p u v A) ?_
  intro ω η heq hA
  change deletedCluster p u v ω = (A : Set Sites) at hA
  change deletedCluster p u v η = _
  have hstep {x y} (hx : x ∈ deletedCluster p u v ω) :
      volumeOpen (deletedBondSet u v) none ω p x y ↔
        volumeOpen (deletedBondSet u v) none η p x y := by
    have hb (i : Bond) (hi : i.val = s(x, y)) : ω i = η i := by
      apply heq
      intro hi'
      exact hi' x (by rw [hi]; simp) (hA ▸ hx)
    simp only [mem_volumeOpen]
    exact exists_congr fun i => and_congr_right fun _ =>
      and_congr_right fun hi => by rw [hb i hi]
  rw [← hA]
  ext z
  constructor
  · intro h
    change Reaches (deletedBondSet u v) p ω u z
    change Reaches (deletedBondSet u v) p η u z at h
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail ((hstep ih).mpr he)
  · intro h
    change Reaches (deletedBondSet u v) p η u z
    change Reaches (deletedBondSet u v) p ω u z at h
    induction h with
    | refl => exact .refl
    | tail hx he ih => exact ih.tail ((hstep hx).mp he)

private theorem hasSum_clusterSlices {p : ℝ} (hτ : Summable (tau p)) (u v : Sites)
    {E : Set Label} (hE : MeasurableSet E) :
    HasSum (fun A : Finset Sites => (P).real (clusterSlice p u v A ∩ E)) ((P).real E) := by
  have hae : (⋃ A : Finset Sites, clusterSlice p u v A ∩ E) =ᵐ[P] E := by
    filter_upwards [cluster_finite_ae hτ] with ω hω
    have hf : (deletedCluster p u v ω).Finite :=
      (hω u).subset fun _ h => h.mono (fun _ _ h' => (volumeOpen_iff.mp h').1) u _
    apply propext
    refine ⟨fun h => (mem_iUnion.mp h).choose_spec.2, fun h => ?_⟩
    exact mem_iUnion.mpr ⟨hf.toFinset, hf.coe_toFinset.symm, h⟩
  have hd : Pairwise (Disjoint on fun A : Finset Sites => clusterSlice p u v A ∩ E) := by
    intro A B hAB
    exact Set.disjoint_left.mpr fun ω hA hB =>
      hAB (Finset.coe_injective (hA.1.symm.trans hB.1))
  have hs : (∑' A : Finset Sites, (P) (clusterSlice p u v A ∩ E)) = (P) E := by
    rw [← measure_iUnion hd (fun A => (clusterSlice_measurable p u v A).inter hE),
      measure_congr hae]
  have hf : (∑' A : Finset Sites, (P) (clusterSlice p u v A ∩ E)) ≠ ⊤ :=
    hs.trans_ne (measure_ne_top (P) E)
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hs] at h
  exact h

private def sourceSlice (p : ℝ) (u v a : Sites) (A : Finset Sites) : Set Label :=
  clusterSlice p u v A ∩ connectionOn (deletedBondSet u v) p u a

private theorem mem_sourceSlice {p : ℝ} {u v a : Sites} {A : Finset Sites} {ω : Label} :
    ω ∈ sourceSlice p u v a A ↔ deletedCluster p u v ω = (A : Set Sites) ∧ a ∈ A := by
  change (deletedCluster p u v ω = ↑A ∧ a ∈ deletedCluster p u v ω) ↔ _
  exact and_congr_right fun h => by rw [h]; rfl

private theorem sourceSlice_info (p : ℝ) (u v a : Sites) (A : Finset Sites) :
    MeasurableSet[labelInfo (exteriorBonds (A : Set Sites))ᶜ] (sourceSlice p u v a A) := by
  have h : sourceSlice p u v a A = if a ∈ A then clusterSlice p u v A else ∅ := by
    ext ω
    rw [mem_sourceSlice]
    by_cases ha : a ∈ A <;> simp [ha, clusterSlice]
  rw [h]
  split
  · exact clusterSlice_info p u v A
  · exact @MeasurableSet.empty Label (labelInfo (exteriorBonds (A : Set Sites))ᶜ)

private theorem sourceSlice_hasSum {p : ℝ} (hτ : Summable (tau p)) (u v a : Sites) :
    HasSum (fun A => (P).real (sourceSlice p u v a A)) (deletedTau p u v a u) := by
  rw [deletedTau_symm p u v a u, deletedTau_eq]
  exact hasSum_clusterSlices hτ u v (connectionOn_measurable _ _ _ _)

private theorem complementary_factor (p : ℝ) (u v a b : Sites) (A : Finset Sites) :
    (P).real (clusterSlice p u v A ∩ orientedPivotalEvent p u v a b) =
      (P).real (sourceSlice p u v a A) * deletedComplementTau p u v ↑A v b := by
  have h : clusterSlice p u v A ∩ orientedPivotalEvent p u v a b =
      sourceSlice p u v a A ∩ complementConnection p u v ↑A v b := by
    ext ω
    constructor
    · rintro ⟨hA, ha, hb⟩
      exact ⟨⟨hA, ha⟩, (show deletedCluster p u v ω = ↑A from hA) ▸ hb⟩
    · rintro ⟨⟨hA, ha⟩, hb⟩
      exact ⟨hA, ha, (show deletedCluster p u v ω = ↑A from hA).symm ▸ hb⟩
  rw [h]
  exact spreadLaw_real_inter disjoint_compl_left (sourceSlice_info p u v a A)
    (complementConnection_info p u v ↑A v b)

/-- The mean loss of connectivity from the head of the oriented bond when the exposed
cluster is removed, with the source in the exposed cluster. The sum is over finite
cluster values, which exhaust the law at finite susceptibility. -/
def deletedClusterPivotalError (p : ℝ) (u v a b : Sites) : ℝ :=
  ∑' A : Finset Sites, (P).real (sourceSlice p u v a A) *
    (deletedTau p u v v b - deletedComplementTau p u v ↑A v b)

private theorem complement_loss_nonneg (p : ℝ) (u v a b : Sites) (A : Set Sites) :
    0 ≤ deletedTau p u v a b - deletedComplementTau p u v A a b := by
  rw [deletedTau_eq, deletedComplementTau, sub_nonneg]
  exact measureReal_mono (complementConnection_subset p u v A a b)

/-- [PROVED] Conditioning on the exposed cluster gives the exterior two-point probability.
Equivalently, the oriented pivotal probability is the unrestricted endpoint product
minus the mean loss from removing that cluster. -/
theorem deletedCluster_oriented_pivotal_identity {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc)
    (u v a b : Sites) :
    (P).real (orientedPivotalEvent p u v a b) =
        (∑' A : Finset Sites, (P).real {ω | deletedCluster p u v ω = ↑A ∧ a ∈ A} *
          deletedComplementTau p u v ↑A v b) ∧
      (P).real (orientedPivotalEvent p u v a b) =
        deletedTau p u v a u * deletedTau p u v v b - deletedClusterPivotalError p u v a b := by
  have hτ := subcritical_tau_summable hp
  have hsum := hasSum_clusterSlices hτ u v (orientedPivotalEvent_measurable p u v a b)
  simp_rw [complementary_factor] at hsum
  have hmain := (sourceSlice_hasSum hτ u v a).mul_right (deletedTau p u v v b)
  have herror := hmain.sub hsum
  simp_rw [← mul_sub] at herror
  have hS (A : Finset Sites) : {ω | deletedCluster p u v ω = ↑A ∧ a ∈ A} = sourceSlice p u v a A :=
    Set.ext fun _ => mem_sourceSlice.symm
  simp_rw [hS]
  exact ⟨hsum.tsum_eq.symm, by rw [deletedClusterPivotalError, herror.tsum_eq]; ring⟩

private def openBondEvent (p : ℝ) (i : Bond) : Set Label := {ω | (ω i : ℝ) ≤ p}

private theorem openBond_measurable (p : ℝ) (i : Bond) :
    MeasurableSet (openBondEvent p i) :=
  ((measurable_subtype_coe.comp (measurable_pi_apply i)).le' measurable_const).setOf

private theorem openBond_info (p : ℝ) (i : Bond) :
    MeasurableSet[labelInfo ({i} : Set Bond)] (openBondEvent p i) :=
  measurableSet_labelInfo (openBond_measurable p i) fun _ η heq h => by
    change (η i : ℝ) ≤ p
    rwa [← heq (mem_singleton i)]

private theorem openBond_real {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (i : Bond) :
    (P).real (openBondEvent p i) = p := by
  have h : openBondEvent p i = markEvent ({i} : Finset Bond) (⟨p, hp⟩ : unitInterval) := by
    ext ω
    simp [openBondEvent, markEvent]
    rfl
  rw [h, markEvent_real]
  simp

private theorem singleton_disjoint_deleted {u v : Sites} (huv : spreadAdj 1 u v) :
    Disjoint ({(⟨s(u, v), huv⟩ : Bond)} : Set Bond) (deletedBondSet u v) := by
  exact Set.disjoint_left.mpr fun _ hi hd => hd (congrArg Subtype.val (mem_singleton_iff.mp hi))

private theorem volumeOpen_split {u v : Sites} (huv : spreadAdj 1 u v) (p : ℝ) (ω : Label)
    {force : Option Bond} (hf : force = none ∨ force = some ⟨s(u, v), huv⟩) (x y : Sites) :
    volumeOpen univ force ω p x y ↔
      volumeOpen (deletedBondSet u v) none ω p x y ∨
        (s(x, y) = s(u, v) ∧ ((ω ⟨s(u, v), huv⟩ : ℝ) ≤ p ∨ some ⟨s(u, v), huv⟩ = force)) := by
  constructor
  · rintro ⟨i, _, he, ho⟩
    by_cases hxy : s(x, y) = s(u, v)
    · have hi : i = ⟨s(u, v), huv⟩ := Subtype.ext (he.trans hxy)
      exact Or.inr ⟨hxy, hi ▸ ho⟩
    · left
      refine ⟨i, fun hi => hxy (he.symm.trans hi), he, ho.imp_right ?_⟩
      intro hi
      rcases hf with rfl | rfl
      · exact (Option.some_ne_none _ hi).elim
      · exact (hxy (he.symm.trans (congrArg Subtype.val (Option.some.inj hi)))).elim
  · rintro (⟨i, _, he, ho⟩ | ⟨he, ho⟩)
    · exact ⟨i, mem_univ _, he, Or.inl (ho.resolve_right (Option.some_ne_none _))⟩
    · exact ⟨⟨s(u, v), huv⟩, mem_univ _, he.symm, ho⟩

private theorem volumeOpen_forced_iff {u v : Sites} (huv : spreadAdj 1 u v) (p : ℝ) (ω : Label)
    (x y : Sites) :
    volumeOpen univ (some ⟨s(u, v), huv⟩) ω p x y ↔
      volumeOpen (deletedBondSet u v) none ω p x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [volumeOpen_split huv p ω (Or.inr rfl)]
  simp only [or_true, and_true, Sym2.eq_iff]

private theorem closedPivotalEvent_eq_orientations {u v : Sites} (huv : spreadAdj 1 u v)
    (p : ℝ) (a b : Sites) :
    closedPivotalEvent univ ⟨s(u, v), huv⟩ a b p =
      (openBondEvent p ⟨s(u, v), huv⟩)ᶜ ∩
        (orientedPivotalEvent p u v a b ∪ orientedPivotalEvent p v u a b) := by
  ext ω
  let R := Reaches (deletedBondSet u v) p ω
  let i : Bond := ⟨s(u, v), huv⟩
  have hforced : Relation.ReflTransGen (volumeOpen univ (some i) ω p) a b ↔
      R a b ∨ (R a u ∧ R v b) ∨ (R a v ∧ R u b) := by
    refine ⟨fun h => reach_add_bond
      (h.mono (fun x y => (volumeOpen_forced_iff huv p ω x y).mp) a b), ?_⟩
    have lift {x y} (h : R x y) : Relation.ReflTransGen (volumeOpen univ (some i) ω p) x y :=
      h.mono (fun x y h' => (volumeOpen_forced_iff huv p ω x y).mpr (Or.inl h')) x y
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact lift h
    · exact (lift h₁).trans ((lift h₂).head
        ((volumeOpen_forced_iff huv p ω u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact (lift h₁).trans ((lift h₂).head
        ((volumeOpen_forced_iff huv p ω v u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hclosed (hc : ω ∉ openBondEvent p i) :
      Reaches univ p ω a b ↔ R a b := by
    have hstep (x y : Sites) :
        volumeOpen univ none ω p x y ↔ volumeOpen (deletedBondSet u v) none ω p x y := by
      rw [volumeOpen_split huv p ω (Or.inl rfl)]
      exact or_iff_left fun h => h.2.elim hc (Option.some_ne_none _)
    exact ⟨fun h => h.mono (fun x y => (hstep x y).mp) a b,
      fun h => h.mono (fun x y => (hstep x y).mpr) a b⟩
  have hchoice : (ω ∈ orientedPivotalEvent p u v a b ∪ orientedPivotalEvent p v u a b) ↔
      (R u a ∧ ¬ R u b ∧ R v b) ∨ (R v a ∧ ¬ R v b ∧ R u b) := by
    simp only [mem_union, mem_orientedPivotalEvent, deletedBondSet_swap, connectionOn, R, mem_ofPred_eq]
  change (¬ Reaches univ p ω a b ∧ Relation.ReflTransGen (volumeOpen univ (some i) ω p) a b) ↔
      (ω ∉ openBondEvent p i ∧
        ω ∈ orientedPivotalEvent p u v a b ∪ orientedPivotalEvent p v u a b)
  rw [hchoice]
  constructor
  · intro ⟨hn, hf⟩
    have hc : ω ∉ openBondEvent p i := by
      intro hi
      apply hn
      refine hf.mono (fun x y h => ?_) a b
      rcases (volumeOpen_split huv p ω (Or.inr rfl) x y).mp h with h | ⟨he, _⟩
      · exact (volumeOpen_split huv p ω (Or.inl rfl) x y).mpr (Or.inl h)
      · exact ⟨i, mem_univ _, he.symm, Or.inl hi⟩
    have hn' := fun h => hn ((hclosed hc).mpr h)
    refine ⟨hc, ?_⟩
    rcases hforced.mp hf with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (hn' h).elim
    · exact Or.inl ⟨reaches_symm h₁, fun h => hn' (h₁.trans h), h₂⟩
    · exact Or.inr ⟨reaches_symm h₁, fun h => hn' (h₁.trans h), h₂⟩
  · rintro ⟨hc, h | h⟩
    · exact ⟨fun hb => h.2.1 (h.1.trans ((hclosed hc).mp hb)),
        hforced.mpr (Or.inr (Or.inl ⟨reaches_symm h.1, h.2.2⟩))⟩
    · exact ⟨fun hb => h.2.1 (h.1.trans ((hclosed hc).mp hb)),
        hforced.mpr (Or.inr (Or.inr ⟨reaches_symm h.1, h.2.2⟩))⟩

private theorem pivotalContribution_eq_orientations {u v : Sites} (huv : spreadAdj 1 u v)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (a b : Sites) :
    pivotalContribution univ ⟨s(u, v), huv⟩ a b p =
      (P).real (orientedPivotalEvent p u v a b) + (P).real (orientedPivotalEvent p v u a b) := by
  have h₁ := orientedPivotalEvent_info p u v a b
  have h₂ := orientedPivotalEvent_info p v u a b
  rw [deletedBondSet_swap] at h₂
  have hd : Disjoint (orientedPivotalEvent p u v a b) (orientedPivotalEvent p v u a b) := by
    refine Set.disjoint_left.mpr fun ω h h' => ?_
    have h' := mem_orientedPivotalEvent.mp h'
    rw [deletedBondSet_swap] at h'
    exact (mem_orientedPivotalEvent.mp h).2.1 h'.2.2
  rw [pivotalContribution, closedPivotalEvent_eq_orientations huv,
    spreadLaw_real_inter (singleton_disjoint_deleted huv)
      ((openBond_info p _).compl) (h₁.union h₂),
    measureReal_compl (openBond_measurable _ _), probReal_univ, openBond_real ⟨hp.1.le, hp.2.le⟩,
    measureReal_union hd (orientedPivotalEvent_measurable p v u a b)]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hp.2.ne')

section DisjointConnections

private def volumeGraph (S : Set Bond) (p : ℝ) (ω : Label) : SimpleGraph Sites where
  Adj := volumeOpen S none ω p
  symm := ⟨fun _ _ => volumeOpen_symm⟩
  loopless := ⟨fun _ h => (spreadGraph dd 1).ne_of_adj (volumeOpen_iff.mp h).1.1 rfl⟩

private theorem reachable_volumeGraph (S : Set Bond) (p : ℝ) (ω : Label) (a b : Sites) :
    (volumeGraph S p ω).Reachable a b ↔ Reaches S p ω a b :=
  SimpleGraph.reachable_iff_reflTransGen a b

private theorem walk_connectionWitness {S : Set Bond} {p : ℝ} {ω : Label} {a b : Sites}
    (w : (volumeGraph S p ω).Walk a b) :
    ∃ K : Finset Bond, (↑K : Set Bond) ⊆ S ∧ Reaches (↑K : Set Bond) p ω a b ∧
      ∀ i ∈ K, i.val ∈ w.edges := by
  induction w with
  | nil => exact ⟨∅, by simp, .refl, by simp⟩
  | @cons a b c e w ih =>
    obtain ⟨i, hi, he, ho⟩ := (show volumeOpen S none ω p a b from e)
    obtain ⟨K, hKS, hK, hKw⟩ := ih
    refine ⟨insert i K, ?_, ?_, ?_⟩
    · simpa only [Finset.coe_insert, Set.insert_subset_iff] using ⟨hi, hKS⟩
    · have hK' := reaches_mono (Finset.coe_subset.mpr (Finset.subset_insert i K)) hK
      exact hK'.head ⟨i, Finset.mem_insert_self _ _, he, ho⟩
    · intro j hj
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl he
      · exact Or.inr (hKw j hj)

-- Each arm is certified by finitely many bonds. Subsequent arms use the bonds
-- outside that witness set.
private def armsOn (S : Set Bond) (p : ℝ) (ω : Label) : List (Sites × Sites) → Prop
  | [] => True
  | (a, b) :: rest =>
      ∃ K : Finset Bond, (↑K : Set Bond) ⊆ S ∧ Reaches (↑K : Set Bond) p ω a b ∧
        armsOn (S \ (↑K : Set Bond)) p ω rest

private theorem armsOn_mono {S T : Set Bond} {p : ℝ} {ω : Label} {arms : List (Sites × Sites)}
    (hST : S ⊆ T) (h : armsOn S p ω arms) : armsOn T p ω arms := by
  induction arms generalizing S T with
  | nil => trivial
  | cons ab rest ih =>
    obtain ⟨K, hK, hconn, hr⟩ := h
    exact ⟨K, hK.trans hST, hconn, ih (sdiff_subset_sdiff_left hST) hr⟩

private theorem armsOn_finite {S : Set Bond} {p : ℝ} {ω : Label} {arms : List (Sites × Sites)}
    (h : armsOn S p ω arms) : ∃ F : Finset Bond, armsOn ((F : Set Bond) ∩ S) p ω arms := by
  induction arms generalizing S with
  | nil => exact ⟨∅, trivial⟩
  | cons ab rest ih =>
    obtain ⟨K, hK, hconn, hr⟩ := h
    obtain ⟨F, hF⟩ := ih hr
    refine ⟨K ∪ F, K, ?_, hconn, armsOn_mono ?_ hF⟩
    · exact fun i hi => ⟨Finset.mem_union_left _ hi, hK hi⟩
    · exact fun i hi => ⟨⟨Finset.mem_union_right _ hi.1, hi.2.1⟩, hi.2.2⟩

private def finiteArms (F : Finset Bond) : List (Sites × Sites) → Set (F → Bool)
  | [] => univ
  | (a, b) :: rest => LatticeProb.disjointOcc (finiteConnectionEvent F a b) (finiteArms F rest)

private theorem finiteArms_upper (F : Finset Bond) (arms : List (Sites × Sites)) :
    IsUpperSet (finiteArms F arms) := by
  induction arms with
  | nil => exact isUpperSet_univ
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    change IsUpperSet (LatticeProb.disjointOcc (finiteConnectionEvent F a b) (finiteArms F rest))
    rw [LatticeProb.disjointOcc_eq_wit (finiteConnection_upper F a b) ih]
    intro σ η hle
    rintro ⟨K, L, hd, hK, hL, h₁, h₂⟩
    have htrue (i : F) (hi : σ i = true) : η i = true := by
      have h := hle i
      rw [hi] at h
      cases ht : η i
      · rw [ht] at h
        exact ((by decide : ¬ true ≤ false) h).elim
      · rfl
    exact ⟨K, L, hd, fun i hi => htrue i (hK i hi), fun i hi => htrue i (hL i hi), h₁, h₂⟩

private theorem armsOn_mem_finiteArms {F : Finset Bond} {S : Set Bond} {p : ℝ} {ω : Label}
    {σ : F → Bool} {arms : List (Sites × Sites)}
    (hSF : S ⊆ (↑F : Set Bond)) (hσ : ∀ i : F, i.val ∈ S → (ω i.val : ℝ) ≤ p → σ i = true)
    (h : armsOn S p ω arms) : σ ∈ finiteArms F arms := by
  induction arms generalizing S σ with
  | nil => exact mem_univ _
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨K, hK, hconn, hr⟩ := h
    let active (B : Set Bond) := (Finset.univ : Finset F).filter fun i =>
      i.val ∈ B ∧ (ω i.val : ℝ) ≤ p
    have hactive (B : Set Bond) (i : F) : i ∈ active B ↔ i.val ∈ B ∧ (ω i.val : ℝ) ≤ p := by
      simp [active]
    change σ ∈ LatticeProb.disjointOcc (finiteConnectionEvent F a b) (finiteArms F rest)
    rw [LatticeProb.disjointOcc_eq_wit (finiteConnection_upper F a b) (finiteArms_upper F rest)]
    refine ⟨active ↑K, active (S \ ↑K), ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun i hi hj =>
        ((hactive _ i).mp hj).1.2 ((hactive _ i).mp hi).1
    · exact fun i hi => hσ i (hK ((hactive _ i).mp hi).1) ((hactive _ i).mp hi).2
    · exact fun i hi => hσ i ((hactive _ i).mp hi).1.1 ((hactive _ i).mp hi).2
    · apply hconn.mono _ a b
      intro x y he
      obtain ⟨i, hi, he, ho⟩ := mem_volumeOpen.mp he
      exact ⟨⟨i, hSF (hK hi)⟩, he, decide_eq_true ((hactive _ _).mpr ⟨hi, ho⟩)⟩
    · exact ih (sdiff_subset.trans hSF) (fun i hi ho =>
        decide_eq_true ((hactive _ i).mpr ⟨hi, ho⟩)) hr

private theorem connectionOn_finset (F : Finset Bond) (p : ℝ) (a b : Sites) :
    connectionOn (↑F : Set Bond) p a b = volumeConfig F p ⁻¹' finiteConnectionEvent F a b := by
  rw [finiteConnection_preimage]
  ext ω
  change Reaches (↑F : Set Bond) p ω a b ↔ Relation.ReflTransGen _ a b
  exact ⟨fun h => h.mono (fun _ _ => volumeOpen_iff.mp) a b,
    fun h => h.mono (fun _ _ => volumeOpen_iff.mpr) a b⟩

private theorem finiteArms_prob_le {F : Finset Bond} {u v : Sites}
    (hF : (↑F : Set Bond) ⊆ deletedBondSet u v) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (arms : List (Sites × Sites)) :
    (P).real (volumeConfig F p ⁻¹' finiteArms F arms) ≤
      (arms.map fun ab => deletedTau p u v ab.1 ab.2).prod := by
  induction arms with
  | nil => simp [finiteArms, probReal_univ]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [finiteArms, List.map_cons, List.prod_cons]
    have hBK :
        (P).real (volumeConfig F p ⁻¹'
            LatticeProb.disjointOcc (finiteConnectionEvent F a b) (finiteArms F rest)) ≤
          (P).real (volumeConfig F p ⁻¹' finiteConnectionEvent F a b) *
            (P).real (volumeConfig F p ⁻¹' finiteArms F rest) := by
      simp only [volumeConfig_prob F hp]
      exact LatticeProb.prob_disjointOcc_le (fun _ => hp.1) (fun _ => hp.2)
        (finiteConnection_upper F a b) (finiteArms_upper F rest)
    refine hBK.trans (mul_le_mul ?_ ih measureReal_nonneg measureReal_nonneg)
    rw [← connectionOn_finset, deletedTau_eq]
    exact measureReal_mono (fun _ h => reaches_mono hF h)

private theorem armsOn_prob_le (u v : Sites) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (arms : List (Sites × Sites)) :
    (P).real {ω | armsOn (deletedBondSet u v) p ω arms} ≤
      (arms.map fun ab => deletedTau p u v ab.1 ab.2).prod := by
  let E (F : Finset Bond) : Set Label := {ω | armsOn ((↑F : Set Bond) ∩ deletedBondSet u v) p ω arms}
  have hmono : Monotone E := fun F G hFG _ h =>
    armsOn_mono (inter_subset_inter_left _ (Finset.coe_subset.mpr hFG)) h
  have hU : (⋃ F, E F) = {ω | armsOn (deletedBondSet u v) p ω arms} :=
    Set.ext fun _ => ⟨fun h => by
      obtain ⟨_, hf⟩ := mem_iUnion.mp h
      exact armsOn_mono inter_subset_right hf, fun h => mem_iUnion.mpr (armsOn_finite h)⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hU] at hlim
  refine le_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim)
    (Eventually.of_forall fun F => ?_)
  let H := F.filter fun i => i ∈ deletedBondSet u v
  have hH : (↑H : Set Bond) = (↑F : Set Bond) ∩ deletedBondSet u v := by
    ext i
    simp [H]
  have hHD : (↑H : Set Bond) ⊆ deletedBondSet u v := hH.trans_subset inter_subset_right
  refine (measureReal_mono (s₂ := volumeConfig H p ⁻¹' finiteArms H arms) ?_).trans
    (finiteArms_prob_le hHD hp arms)
  intro ω hω
  change armsOn ((↑F : Set Bond) ∩ deletedBondSet u v) p ω arms at hω
  rw [← hH] at hω
  exact armsOn_mem_finiteArms (S := (↑H : Set Bond)) Subset.rfl (fun _ _ ho => decide_eq_true ho)
    hω

private theorem walk_avoids {S : Set Bond} {p : ℝ} {ω : Label} {A : Set Sites} {a b : Sites}
    (w : (volumeGraph S p ω).Walk a b) (h : ∀ z ∈ w.support, z ∉ A) :
    Reaches (S ∩ exteriorBonds A) p ω a b := by
  let G := volumeGraph (S ∩ exteriorBonds A) p ω
  refine (reachable_volumeGraph _ _ _ _ _).mp ⟨w.transfer G ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hxy : volumeOpen S none ω p x y := w.edges_subset_edgeSet he
    obtain ⟨i, hi, hends, hopen⟩ := hxy
    change volumeOpen (S ∩ exteriorBonds A) none ω p x y
    refine ⟨i, ⟨hi, ?_⟩, hends, hopen⟩
    intro z hz
    exact h z (SimpleGraph.Walk.mem_support_of_mem_edges he (hends ▸ hz))

private theorem lostConnection_subset (p : ℝ) (u v a b : Sites) (A : Finset Sites) :
    connectionOn (deletedBondSet u v) p a b \ complementConnection p u v ↑A a b ⊆
      ⋃ y : A, {ω | armsOn (deletedBondSet u v) p ω [(a, y), (y, b)]} := by
  intro ω h
  obtain ⟨w, hw⟩ := ((reachable_volumeGraph _ _ _ _ _).mpr h.1).exists_isPath
  have hit : ∃ y ∈ w.support, y ∈ A := by
    by_contra! havoid
    exact h.2 ⟨havoid a w.start_mem_support, havoid b w.end_mem_support, walk_avoids w havoid⟩
  obtain ⟨y, hy, hyA⟩ := hit
  obtain ⟨K, hKS, hK, hKw⟩ := walk_connectionWitness (w.takeUntil y hy)
  obtain ⟨L, hLS, hL, hLw⟩ := walk_connectionWitness (w.dropUntil y hy)
  have hL' : (↑L : Set Bond) ⊆ deletedBondSet u v \ ↑K := by
    intro i hi
    exact ⟨hLS hi, fun hik => List.disjoint_left.mp (hw.isTrail.disjoint_edges_takeUntil_dropUntil hy)
      (hKw i hik) (hLw i hi)⟩
  exact mem_iUnion.mpr ⟨⟨y, hyA⟩, K, hKS, hK, L, hL', hL, trivial⟩

private theorem walk_first_hit {V : Type*} {G : SimpleGraph V} {a b : V} (A : Set V)
    (w : G.Walk a b) :
    b ∈ A → ∃ z ∈ A, ∃ r : G.Walk a z, ∀ e ∈ r.edges, ∃ x ∈ e, x ∉ A := by
  induction w with
  | nil => exact fun hb => ⟨_, hb, .nil, by simp⟩
  | @cons a b c e w ih =>
    intro hc
    by_cases ha : a ∈ A
    · exact ⟨a, ha, .nil, by simp⟩
    obtain ⟨z, hz, r, hr⟩ := ih hc
    refine ⟨z, hz, .cons e r, ?_⟩
    intro i hmem
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hi
    · exact ⟨a, by simp, ha⟩
    · exact hr i hi

private theorem three_connections_subset (S : Set Bond) (p : ℝ) (u a y : Sites) :
    connectionOn S p u a ∩ connectionOn S p u y ⊆
      ⋃ z : Sites, {ω | armsOn S p ω [(z, a), (z, u), (z, y)]} := by
  intro ω h
  obtain ⟨w, hw⟩ := ((reachable_volumeGraph S p ω a u).mpr (reaches_symm h.1)).exists_isPath
  obtain ⟨q⟩ := (reachable_volumeGraph S p ω y u).mpr (reaches_symm h.2)
  obtain ⟨z, hz, r, hr⟩ := walk_first_hit {t | t ∈ w.support} q w.end_mem_support
  obtain ⟨K, hKS, hK, hKw⟩ := walk_connectionWitness (w.takeUntil z hz)
  obtain ⟨L, hLS, hL, hLw⟩ := walk_connectionWitness (w.dropUntil z hz)
  obtain ⟨M, hMS, hM, hMw⟩ := walk_connectionWitness r
  have hL' : (↑L : Set Bond) ⊆ S \ ↑K := by
    intro i hi
    exact ⟨hLS hi, fun hik => List.disjoint_left.mp (hw.isTrail.disjoint_edges_takeUntil_dropUntil hz)
      (hKw i hik) (hLw i hi)⟩
  have hno (i : Bond) (hi : i ∈ M) (hew : i.val ∈ w.edges) : False := by
    obtain ⟨x, hx, hx'⟩ := hr _ (hMw i hi)
    exact hx' (SimpleGraph.Walk.mem_support_of_mem_edges hew hx)
  have hM' : (↑M : Set Bond) ⊆ (S \ ↑K) \ ↑L := by
    intro i hi
    exact ⟨⟨hMS hi, fun hik => hno i hi (w.edges_takeUntil_subset_edges hz (hKw i hik))⟩,
      fun hil => hno i hi (w.edges_dropUntil_subset_edges hz (hLw i hil))⟩
  exact mem_iUnion.mpr ⟨z, K, hKS, reaches_symm hK, L, hL', hL, M, hM', reaches_symm hM, trivial⟩

end DisjointConnections

section TriangleError

private theorem deletedTau_le_one (p : ℝ) (u v a b : Sites) : deletedTau p u v a b ≤ 1 := by
  rw [deletedTau_eq, ← probReal_univ (μ := P)]
  exact measureReal_mono (subset_univ _)

private theorem summable_tau_shift {p : ℝ} (hτ : Summable (tau p)) (a : Sites) :
    Summable (fun z => tau p (z - a)) :=
  hτ.comp_injective (i := fun x => x - a) fun _ _ h => sub_left_inj.mp h

private theorem summable_tau_sub {p : ℝ} (hτ : Summable (tau p)) (b : Sites) :
    Summable (fun z => tau p (b - z)) :=
  hτ.comp_injective (i := fun x => b - x) fun _ _ h => sub_right_inj.mp h

private theorem connection_loss_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (u v a b : Sites)
    (A : Finset Sites) :
    deletedTau p u v a b - deletedComplementTau p u v ↑A a b ≤
      ∑ y ∈ A, deletedTau p u v a y * deletedTau p u v y b := by
  let E (y : A) := {ω : Label | armsOn (deletedBondSet u v) p ω [(a, y), (y, b)]}
  rw [deletedTau_eq, deletedComplementTau, ← measureReal_sdiff
    (complementConnection_subset p u v ↑A a b) (complementConnection_measurable p u v ↑A a b)]
  calc
    _ ≤ (P).real (⋃ y, E y) := measureReal_mono (lostConnection_subset p u v a b A)
    _ ≤ ∑ y : A, (P).real (E y) := measureReal_iUnion_fintype_le E
    _ ≤ _ := by
      rw [← Finset.sum_coe_sort A]
      apply Finset.sum_le_sum
      intro y _
      simpa only [E, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
        armsOn_prob_le u v hp [(a, y), (y, b)]

private theorem measureReal_iUnion_le_of_summable {ι : Type*} [Countable ι]
    {E : ι → Set Label} {b : ι → ℝ} (hs : Summable b) (hb : ∀ i, (P).real (E i) ≤ b i) :
    (P).real (⋃ i, E i) ≤ ∑' i, b i := by
  have h₀ (i : ι) : 0 ≤ b i := measureReal_nonneg.trans (hb i)
  have hb' (i : ι) : (P) (E i) ≤ ENNReal.ofReal (b i) := by
    have h := ENNReal.ofReal_le_ofReal (hb i)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
  have h := (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum hb')
  rw [← ENNReal.ofReal_tsum_of_nonneg h₀ hs] at h
  simpa only [measureReal_def, ENNReal.toReal_ofReal (tsum_nonneg h₀)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

private theorem deleted_three_point_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hτ : Summable (tau p))
    (u v a y : Sites) :
    (P).real (connectionOn (deletedBondSet u v) p u a ∩ connectionOn (deletedBondSet u v) p u y) ≤
      ∑' z, tau p (z - a) * deletedTau p u v z u * deletedTau p u v z y := by
  let B (z : Sites) := tau p (z - a) * deletedTau p u v z u * deletedTau p u v z y
  have hB : Summable B := by
    refine .of_nonneg_of_le (fun z => mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
      measureReal_nonneg) (fun z => ?_) (summable_tau_shift hτ a)
    change tau p (z - a) * deletedTau p u v z u * deletedTau p u v z y ≤ tau p (z - a)
    calc
      _ ≤ tau p (z - a) * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left (deletedTau_le_one _ _ _ _ _) measureReal_nonneg)
        (deletedTau_le_one _ _ _ _ _) measureReal_nonneg
        (mul_nonneg measureReal_nonneg zero_le_one)
      _ = _ := by simp
  refine (measureReal_mono (three_connections_subset (deletedBondSet u v) p u a y)).trans ?_
  refine measureReal_iUnion_le_of_summable hB (fun z => ?_)
  have h := armsOn_prob_le u v hp [(z, a), (z, u), (z, y)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
    measureReal_nonneg)
  rw [deletedTau_symm p u v z a]
  exact deletedTau_le_tau p u v a z

private theorem hasSum_weighted_cluster {p : ℝ} (hτ : Summable (tau p)) (u v a : Sites)
    {g : Sites → ℝ} (hg : Summable g) (hg₀ : ∀ y, 0 ≤ g y) :
    let M (y : Sites) := (P).real
      (connectionOn (deletedBondSet u v) p u a ∩ connectionOn (deletedBondSet u v) p u y) * g y
    Summable M ∧ HasSum (fun A : Finset Sites => (P).real (sourceSlice p u v a A) * ∑ y ∈ A, g y)
      (∑' y, M y) := by
  dsimp only
  let F (z : Finset Sites × Sites) := if z.2 ∈ z.1 then
    (P).real (sourceSlice p u v a z.1) * g z.2 else 0
  have h₀ (z) : 0 ≤ F z := by
    unfold F
    split
    · exact mul_nonneg measureReal_nonneg (hg₀ _)
    · exact le_rfl
  have hF : Summable F := .of_nonneg_of_le h₀ (fun z => by
    unfold F
    split
    · exact le_rfl
    · exact mul_nonneg measureReal_nonneg (hg₀ _))
    ((sourceSlice_hasSum hτ u v a).summable.mul_of_nonneg hg (fun _ => measureReal_nonneg) hg₀)
  have hrow (A : Finset Sites) : (∑' y, F (A, y)) =
      (P).real (sourceSlice p u v a A) * ∑ y ∈ A, g y := by
    rw [tsum_eq_sum (s := A) (fun y hy => by simp [F, hy]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => by simp [F, hy]
  have hcol (y : Sites) :
      (∑' A, F (A, y)) = (P).real
        (connectionOn (deletedBondSet u v) p u a ∩ connectionOn (deletedBondSet u v) p u y) * g y := by
    let E := connectionOn (deletedBondSet u v) p u a ∩ connectionOn (deletedBondSet u v) p u y
    have hE (A : Finset Sites) : clusterSlice p u v A ∩ E =
        if y ∈ A then sourceSlice p u v a A else ∅ := by
      ext ω
      have hy (hA : ω ∈ clusterSlice p u v A) :
          ω ∈ connectionOn (deletedBondSet u v) p u y ↔ y ∈ A := by
        change y ∈ deletedCluster p u v ω ↔ y ∈ A
        rw [show deletedCluster p u v ω = ↑A from hA]
        rfl
      simp only [E, mem_inter_iff]
      by_cases h : y ∈ A
      · simp only [ite_eq_left h, sourceSlice, mem_inter_iff]
        exact ⟨fun hz => ⟨hz.1, hz.2.1⟩, fun hz => ⟨hz.1, hz.2, (hy hz.1).mpr h⟩⟩
      · simp only [ite_eq_right h, mem_empty_iff_false, iff_false]
        exact fun hz => h ((hy hz.1).mp hz.2.2)
    have hterm (A : Finset Sites) : F (A, y) = (P).real (clusterSlice p u v A ∩ E) * g y := by
      rw [hE]
      by_cases hy : y ∈ A <;> simp [F, hy]
    have hEm : MeasurableSet E :=
      (connectionOn_measurable _ _ _ _).inter (connectionOn_measurable _ _ _ _)
    simp_rw [hterm]
    rw [tsum_mul_right, (hasSum_clusterSlices hτ u v hEm).tsum_eq]
  have hrows := ((summable_prod_of_nonneg h₀).mp hF).2
  have hcols := ((summable_prod_of_nonneg (fun z : Sites × Finset Sites => h₀ (z.2, z.1))).mp
    hF.prod_symm).2
  have heq := Summable.tsum_comm (f := fun A y => F (A, y)) hF
  simp_rw [hrow] at hrows heq
  simp_rw [hcol] at hcols heq
  exact ⟨hcols, heq ▸ hrows.hasSum⟩

private def errorDiagram (p : ℝ) (u v a b : Sites) (yz : Sites × Sites) : ℝ :=
  tau p (yz.2 - a) * deletedTau p u v yz.2 u * deletedTau p u v yz.2 yz.1 *
    deletedTau p u v yz.1 v * tau p (b - yz.1)

private theorem errorDiagram_nonneg (p : ℝ) (u v a b : Sites) (yz : Sites × Sites) :
    0 ≤ errorDiagram p u v a b yz :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
    measureReal_nonneg) measureReal_nonneg) measureReal_nonneg

private def errorDiagramIndices : (Sites × Sites) × (Sites × Sites) ≃
    (Sites × Sites) × (Sites × Sites) where
  toFun w := (w.2, (w.2.2 - w.1.1, w.1.2 - w.2.1))
  invFun w := ((w.1.2 - w.2.1, w.2.2 + w.1.1), w.1)
  left_inv := by rintro ⟨⟨a, b⟩, ⟨y, z⟩⟩; simp
  right_inv := by rintro ⟨⟨y, z⟩, ⟨a, b⟩⟩; simp

private theorem errorDiagram_tsum {p : ℝ} (hτ : Summable (tau p)) (u v : Sites) :
    let B (w : (Sites × Sites) × (Sites × Sites)) := errorDiagram p u v w.1.1 w.1.2 w.2
    Summable B ∧ (∑' w, B w) = chi p ^ 2 * deletedTriangle u v p := by
  dsimp only
  let T := deletedTau p u v
  let K := chainTerm T T T u v
  have hK : Summable K ∧ deletedTriangle u v p = ∑' yz, K yz :=
    matrix_cube_eq_chain (fun _ _ => measureReal_nonneg) (deletedTau_le_tau p u v)
      hτ (fun _ => measureReal_nonneg) u v
  let F (z : Sites × Sites) := tau p z.1 * tau p z.2
  have hF : Summable F := hτ.mul_of_nonneg hτ (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
  have h₀ (yz : Sites × Sites) : 0 ≤ K yz :=
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
  have h₁ (z : Sites × Sites) : 0 ≤ F z := mul_nonneg measureReal_nonneg measureReal_nonneg
  have eq (w : (Sites × Sites) × (Sites × Sites)) :
      errorDiagram p u v w.1.1 w.1.2 w.2 =
        K (errorDiagramIndices w).1 * F (errorDiagramIndices w).2 := by
    simp only [errorDiagram, errorDiagramIndices, Equiv.coe_fn_mk, K, chainTerm, T, F]
    rw [deletedTau_symm p u v w.2.2 u]
    ring
  simp_rw [eq]
  have hP := hK.1.mul_of_nonneg hF h₀ h₁
  refine ⟨hP.comp_injective errorDiagramIndices.injective, ?_⟩
  rw [errorDiagramIndices.tsum_eq (fun w => K w.1 * F w.2), ← hK.1.tsum_mul_tsum hF hP,
    ← hK.2, ← hτ.tsum_mul_tsum hτ hF]
  simp only [chi]
  ring

/-- [PROVED] The mean loss is bounded by the diagram with two full-lattice lines
and three lines in the graph with the pivotal bond deleted. -/
theorem deletedCluster_pivotal_error_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) (u v a b : Sites) :
    deletedClusterPivotalError p u v a b ≤
      ∑' yz : Sites × Sites, tau p (yz.2 - a) * deletedTau p u v yz.2 u *
        deletedTau p u v yz.2 yz.1 * deletedTau p u v yz.1 v * tau p (b - yz.1) := by
  have hτ := subcritical_tau_summable hp
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le.trans (spreadPc dd 1).property.2⟩
  let g (y : Sites) := deletedTau p u v y v * tau p (b - y)
  have hg₀ (y) : 0 ≤ g y := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hg : Summable g := .of_nonneg_of_le hg₀ (fun y =>
    (mul_le_mul_of_nonneg_right (deletedTau_le_one p u v y v) measureReal_nonneg).trans_eq
      (one_mul _)) (summable_tau_sub hτ b)
  have hW := hasSum_weighted_cluster hτ u v a hg hg₀
  have hD := (errorDiagram_tsum hτ u v).1.prod_factor (a, b)
  let c (A : Finset Sites) := (P).real (sourceSlice p u v a A)
  let loss (A : Finset Sites) := deletedTau p u v v b - deletedComplementTau p u v ↑A v b
  have hpoint (A : Finset Sites) : c A * loss A ≤ c A * ∑ y ∈ A, g y := by
    refine mul_le_mul_of_nonneg_left ((connection_loss_le hp' u v v b A).trans ?_)
      measureReal_nonneg
    refine Finset.sum_le_sum fun y _ => ?_
    rw [deletedTau_symm p u v v y]
    exact mul_le_mul_of_nonneg_left (deletedTau_le_tau p u v y b) measureReal_nonneg
  have hE : Summable (fun A => c A * loss A) := .of_nonneg_of_le
    (fun A => mul_nonneg measureReal_nonneg (complement_loss_nonneg p u v v b ↑A))
    hpoint hW.2.summable
  change (∑' A, c A * loss A) ≤ ∑' yz, errorDiagram p u v a b yz
  refine (hE.tsum_le_tsum hpoint hW.2.summable).trans ?_
  rw [hW.2.tsum_eq, hD.tsum_prod]
  refine hW.1.tsum_le_tsum (fun y => ?_)
    ((summable_prod_of_nonneg (errorDiagram_nonneg p u v a b)).mp hD).2
  have h := mul_le_mul_of_nonneg_right (deleted_three_point_le hp' hτ u v a y) (hg₀ y)
  rw [← tsum_mul_right] at h
  simpa only [g, errorDiagram, mul_assoc] using h

end TriangleError

section Susceptibility

private theorem preimage_deletedConnection (e : Sites ≃ Sites)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b)
    (p : ℝ) (u v a b : Sites) :
    pullLabels e he ⁻¹' connectionOn (deletedBondSet u v) p a b =
      connectionOn (deletedBondSet (e u) (e v)) p (e a) (e b) := by
  ext ω
  change Reaches (deletedBondSet u v) p (pullLabels e he ω) a b ↔
    Reaches (deletedBondSet (e u) (e v)) p ω (e a) (e b)
  have hstep (x y : Sites) :
      volumeOpen (deletedBondSet u v) none (pullLabels e he ω) p x y ↔
        volumeOpen (deletedBondSet (e u) (e v)) none ω p (e x) (e y) := by
    rw [volumeOpen_deleted, volumeOpen_deleted, opened_pullLabels]
    exact and_congr_right (fun _ => not_congr ⟨fun h => congrArg (Sym2.map e) h,
      fun h => Sym2.map.injective e.injective
        (show Sym2.map e s(x, y) = Sym2.map e s(u, v) from h)⟩)
  refine ⟨Relation.ReflTransGen.lift e (fun x y => (hstep x y).mp) a b, ?_⟩
  intro h
  have hback (x y : Sites) (hxy : volumeOpen (deletedBondSet (e u) (e v)) none ω p x y) :
      volumeOpen (deletedBondSet u v) none (pullLabels e he ω) p (e.symm x) (e.symm y) :=
    (hstep _ _).mpr (by simpa only [Equiv.apply_symm_apply] using hxy)
  simpa only [Function.onFun, Equiv.symm_apply_apply] using
    Relation.ReflTransGen.lift e.symm hback (e a) (e b) h

private theorem deletedTau_equiv (e : Sites ≃ Sites)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b)
    (p : ℝ) (u v a b : Sites) :
    deletedTau p u v a b = deletedTau p (e u) (e v) (e a) (e b) := by
  have hm := pullLabels_preserving e he
  rw [deletedTau_eq, deletedTau_eq, ← preimage_deletedConnection e he p u v a b,
    ← map_measureReal_apply hm.measurable (connectionOn_measurable _ _ _ _), hm.map_eq]

private theorem orientedProbability_equiv (e : Sites ≃ Sites)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b) (p : ℝ) (u v a b : Sites) :
    (P).real (orientedPivotalEvent p u v a b) =
      (P).real (orientedPivotalEvent p (e u) (e v) (e a) (e b)) := by
  have hm := pullLabels_preserving e he
  rw [orientedPivotalEvent_eq, orientedPivotalEvent_eq]
  have hpre :
      pullLabels e he ⁻¹' (connectionOn (deletedBondSet u v) p u a ∩
        ((connectionOn (deletedBondSet u v) p u b)ᶜ ∩ connectionOn (deletedBondSet u v) p v b)) =
      connectionOn (deletedBondSet (e u) (e v)) p (e u) (e a) ∩
        ((connectionOn (deletedBondSet (e u) (e v)) p (e u) (e b))ᶜ ∩
          connectionOn (deletedBondSet (e u) (e v)) p (e v) (e b)) := by
    simp only [preimage_inter, preimage_compl, preimage_deletedConnection e he]
  rw [← hpre, ← map_measureReal_apply hm.measurable
    ((connectionOn_measurable _ _ _ _).inter
      ((connectionOn_measurable _ _ _ _).compl.inter (connectionOn_measurable _ _ _ _))),
    hm.map_eq]

private theorem deletedTriangle_equiv {p : ℝ} (hτ : Summable (tau p)) (e : Sites ≃ Sites)
    (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b) (u v : Sites) :
    deletedTriangle u v p = deletedTriangle (e u) (e v) p := by
  have hchain (u v : Sites) : deletedTriangle u v p =
      ∑' yz, chainTerm (deletedTau p u v) (deletedTau p u v) (deletedTau p u v) u v yz :=
    (matrix_cube_eq_chain (fun _ _ => measureReal_nonneg) (deletedTau_le_tau p u v)
      hτ (fun _ => measureReal_nonneg) u v).2
  rw [hchain u v, hchain (e u) (e v), ← (Equiv.prodCongr e e).tsum_eq
    (chainTerm (deletedTau p (e u) (e v)) (deletedTau p (e u) (e v))
      (deletedTau p (e u) (e v)) (e u) (e v))]
  exact tsum_congr fun z => by
    simp only [chainTerm, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      ← deletedTau_equiv e he p u v]

private theorem neg_adj (a b : Sites) : spreadAdj 1 (-a) (-b) ↔ spreadAdj 1 a b := by
  have h (i : Fin dd) : ((-a) i - (-b) i).natAbs = (a i - b i).natAbs := by
    simp only [Pi.neg_apply]
    rw [show -(a i) - -(b i) = -(a i - b i) by abel, Int.natAbs_neg]
  simp only [spreadAdj, h]

private theorem deletedTriangle_at_step {p : ℝ} (hτ : Summable (tau p)) {u v s : Sites}
    (huv : spreadAdj 1 u v) (hs : spreadAdj 1 0 s) :
    deletedTriangle 0 s p = deletedTriangle u v p := by
  have hneg (z : Sites) : deletedTriangle 0 (-z) p = deletedTriangle 0 z p := by
    simpa only [Equiv.neg_apply, neg_zero] using
      (deletedTriangle_equiv hτ (Equiv.neg Sites) neg_adj 0 z).symm
  have hperm (π : Equiv.Perm (Fin dd)) (z : Sites) :
      deletedTriangle 0 (coordinatePerm π z) p = deletedTriangle 0 z p := by
    have h := (deletedTriangle_equiv hτ (coordinatePerm π).toEquiv (coordinatePerm_adj π) 0 z).symm
    change deletedTriangle (coordinatePerm π 0) (coordinatePerm π z) p = _ at h
    simpa only [map_zero] using h
  calc
    _ = deletedTriangle 0 (v - u) p :=
      constant_on_neighbours (f := fun z => deletedTriangle 0 z p) hneg hperm hs ((adj_sub _ _).mp huv)
    _ = _ := by
      have h := (deletedTriangle_equiv hτ (Equiv.addLeft (-u)) (spreadAdj_translate (-u)) u v).symm
      change deletedTriangle (-u + u) (-u + v) p = _ at h
      simpa only [neg_add_cancel, neg_add_eq_sub] using h

private def deletedChi (p : ℝ) (u v a : Sites) : ℝ := ∑' b, deletedTau p u v a b

private theorem summable_deleted_row {p : ℝ} (hτ : Summable (tau p)) (u v a : Sites) :
    Summable (deletedTau p u v a) :=
  .of_nonneg_of_le (fun _ => measureReal_nonneg) (deletedTau_le_tau p u v a) (summable_tau_shift hτ a)

private theorem deletedChi_endpoints (p : ℝ) (u v : Sites) :
    deletedChi p u v u = deletedChi p u v v := by
  let e := (Equiv.neg Sites).trans (Equiv.addLeft (u + v))
  have he (a b : Sites) : spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b :=
    (spreadAdj_translate (u + v) (-a) (-b)).trans (neg_adj a b)
  have hu : e u = v := by change u + v + -u = v; abel
  have hv : e v = u := by change u + v + -v = u; abel
  unfold deletedChi
  rw [← e.tsum_eq (deletedTau p u v v)]
  exact tsum_congr fun b => by
    rw [deletedTau_equiv e he p u v u b, hu, hv]
    simp only [deletedTau_eq, deletedBondSet_swap]

private theorem connection_eq_connectionOn_univ (p : ℝ) (a b : Sites) :
    connection p a b = (P).real (connectionOn univ p a b) := by
  unfold connection
  apply congrArg (P).real
  ext ω
  change Relation.ReflTransGen (spreadOpened ω p) a b ↔ Reaches univ p ω a b
  exact ⟨fun h => h.mono (fun _ _ => volumeOpen_univ.mpr) a b,
    fun h => h.mono (fun _ _ => volumeOpen_univ.mp) a b⟩

private theorem connection_le_deleted {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {u v : Sites}
    (huv : spreadAdj 1 u v) (b : Sites) :
    connection p u b ≤ deletedTau p u v u b + p * deletedTau p u v v b := by
  let i : Bond := ⟨s(u, v), huv⟩
  have hsub : connectionOn univ p u b ⊆ connectionOn (deletedBondSet u v) p u b ∪
      (openBondEvent p i ∩ connectionOn (deletedBondSet u v) p v b) := by
    intro ω h
    have h : Reaches univ p ω u b := h
    by_cases hopen : ω ∈ openBondEvent p i
    · have h' := reach_add_bond (h.mono (fun x y hxy =>
        (volumeOpen_forced_iff huv p ω x y).mp (by
          obtain ⟨j, hj, he, hj'⟩ := hxy
          exact ⟨j, hj, he, Or.inl (hj'.resolve_right (Option.some_ne_none _))⟩)) u b)
      rcases h' with h' | ⟨_, h'⟩ | ⟨_, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨hopen, h'⟩
      · exact Or.inl h'
    · left
      apply h.mono _ u b
      intro x y he
      exact ((volumeOpen_split huv p ω (Or.inl rfl) x y).mp he).resolve_right
        (fun h => h.2.elim hopen (Option.some_ne_none _))
  rw [connection_eq_connectionOn_univ, deletedTau_eq, deletedTau_eq]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
  rw [spreadLaw_real_inter (singleton_disjoint_deleted huv) (openBond_info _ _)
    (connectionOn_info _ _ _ _), openBond_real hp]

private theorem chi_le_deletedChi {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hτ : Summable (tau p))
    {u v : Sites} (huv : spreadAdj 1 u v) :
    chi p ≤ (1 + p) * deletedChi p u v u := by
  have hs : Summable (connection p u) := by
    change Summable (fun b => connection p u b)
    simp_rw [connection_eq_tau]
    exact summable_tau_shift hτ u
  have ht := hs.tsum_le_tsum (connection_le_deleted hp huv)
    ((summable_deleted_row hτ u v u).add ((summable_deleted_row hτ u v v).mul_left p))
  have hsum : (∑' b, connection p u b) = chi p := by
    simp_rw [connection_eq_tau, sub_eq_add_neg, chi]
    exact (Equiv.addRight (-u)).tsum_eq (tau p)
  rw [hsum, Summable.tsum_add (summable_deleted_row hτ u v u)
    ((summable_deleted_row hτ u v v).mul_left p), tsum_mul_left] at ht
  change chi p ≤ deletedChi p u v u + p * deletedChi p u v v at ht
  rw [← deletedChi_endpoints p u v] at ht
  simpa only [add_mul, one_mul] using ht

private theorem deletedChi_product_leading {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hτ : Summable (tau p))
    {u v : Sites} (huv : spreadAdj 1 u v) :
    chi p ^ 2 * (1 + p)⁻¹ ^ 2 ≤ deletedChi p u v u * deletedChi p u v v := by
  have hp₁ : 0 < 1 + p := by linarith [hp.1]
  have h := (div_le_iff₀ hp₁).mpr ((chi_le_deletedChi hp hτ huv).trans_eq (mul_comm _ _))
  rw [div_eq_mul_inv] at h
  rw [← deletedChi_endpoints p u v]
  have h₀ : 0 ≤ chi p * (1 + p)⁻¹ :=
    mul_nonneg (zero_le_one.trans (chi_one_le hτ)) (inv_nonneg.mpr hp₁.le)
  calc
    _ = (chi p * (1 + p)⁻¹) * (chi p * (1 + p)⁻¹) := by ring
    _ ≤ _ := mul_le_mul h h h₀ (h₀.trans h)

private theorem sum_orientedProbability {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) {u v : Sites}
    (huv : spreadAdj 1 u v) :
    let M (ab : Sites × Sites) := (P).real (orientedPivotalEvent p u v ab.1 ab.2)
    Summable M ∧ chi p ^ 2 * ((1 + p)⁻¹ ^ 2 - deletedTriangle u v p) ≤ ∑' ab, M ab := by
  dsimp only
  have hτ := subcritical_tau_summable hp
  have hp' : p ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le.trans (spreadPc dd 1).property.2⟩
  let M (ab : Sites × Sites) := (P).real (orientedPivotalEvent p u v ab.1 ab.2)
  let T := deletedTau p u v
  let mainTerm (ab : Sites × Sites) := T ab.1 u * T v ab.2
  let errorTerm (ab : Sites × Sites) := ∑' yz, errorDiagram p u v ab.1 ab.2 yz
  have hcol : Summable (fun a => T a u) := by
    simp_rw [T, deletedTau_symm p u v _ u]
    exact summable_deleted_row hτ u v u
  have hrow := summable_deleted_row hτ u v v
  have hmain : Summable mainTerm :=
    hcol.mul_of_nonneg hrow (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
  have hmain_eq : (∑' ab, mainTerm ab) = deletedChi p u v u * deletedChi p u v v := by
    rw [← hcol.tsum_mul_tsum hrow hmain]
    simp_rw [T, deletedTau_symm p u v _ u, deletedChi]
  have hM : Summable M := .of_nonneg_of_le (fun _ => measureReal_nonneg) (fun ab => by
    have h := (deletedCluster_oriented_pivotal_identity hp u v ab.1 ab.2).2
    change (P).real (orientedPivotalEvent p u v ab.1 ab.2) ≤ _
    rw [h]
    exact sub_le_self _ (tsum_nonneg fun A =>
      mul_nonneg measureReal_nonneg (complement_loss_nonneg p u v v ab.2 ↑A))) hmain
  have hD := errorDiagram_tsum hτ u v
  have herror : Summable errorTerm :=
    ((summable_prod_of_nonneg
      (fun w : (Sites × Sites) × (Sites × Sites) => errorDiagram_nonneg p u v w.1.1 w.1.2 w.2)).mp hD.1).2
  have herror_eq : (∑' ab, errorTerm ab) = chi p ^ 2 * deletedTriangle u v p :=
    hD.1.tsum_prod.symm.trans hD.2
  have hpoint (ab) : mainTerm ab - errorTerm ab ≤ M ab := by
    have h := deletedCluster_pivotal_error_le hp u v ab.1 ab.2
    change deletedClusterPivotalError p u v ab.1 ab.2 ≤ errorTerm ab at h
    exact (sub_le_sub_left h _).trans_eq (deletedCluster_oriented_pivotal_identity hp u v ab.1 ab.2).2.symm
  refine ⟨hM, ?_⟩
  calc
    _ ≤ deletedChi p u v u * deletedChi p u v v - chi p ^ 2 * deletedTriangle u v p := by
      rw [mul_sub]
      exact sub_le_sub_right (deletedChi_product_leading hp' hτ huv) _
    _ = ∑' ab, (mainTerm ab - errorTerm ab) := by
      rw [hmain.tsum_sub herror, hmain_eq, herror_eq]
    _ ≤ _ := (hmain.sub herror).tsum_le_tsum hpoint hM

end Susceptibility

section RussoMajorant

open private Cut cutMass insideEvent exists_small_cut homogeneous_first_exit from MSF10.OdeBlock
open private finite_referenceExits from MSF.Highdim.ProofReferenceExits

private theorem latticeL1_sub_le (x y : Sites) : latticeL1 x ≤ latticeL1 (x - y) + latticeL1 y := by
  unfold latticeL1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simpa [Pi.sub_apply] using Int.natAbs_add_le (x i - y i) (y i)

private theorem summable_geometric_lattice {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (d : ℕ) :
    Summable (fun x : Site d => ρ ^ (∑ i, (x i).natAbs)) := by
  have hZ : Summable (fun k : ℤ => ρ ^ k.natAbs) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    simpa using And.intro (summable_geometric_of_lt_one hρ.1.le hρ.2)
      (summable_geometric_of_lt_one hρ.1.le hρ.2)
  induction d with
  | zero =>
    let _ : Subsingleton (Site 0) := ⟨fun _ _ => funext fun i => i.elim0⟩
    let _ : Fintype (Site 0) := Fintype.ofSubsingleton (0 : Site 0)
    exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).symm
    have h := hZ.mul_of_nonneg ih (fun _ => pow_nonneg hρ.1.le _)
      (fun _ => pow_nonneg hρ.1.le _)
    apply (h.comp_injective e.injective).congr
    intro x
    change ρ ^ ((x 0).natAbs) * ρ ^ (∑ i : Fin d, (x i.succ).natAbs) = _
    rw [Fin.sum_univ_succ, pow_add]

/-- [PROVED] A summable exponential bounds the two-point function uniformly
up to every fixed subcritical parameter. -/
theorem subcritical_tau_exponential_majorant {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) pc) :
    ∃ C ρ : ℝ, 0 < C ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      Summable (fun x : Sites => C * ρ ^ latticeL1 x) ∧
      ∀ p ≤ r, ∀ x : Sites, tau p x ≤ C * ρ ^ latticeL1 x := by
  obtain ⟨W, hW, hcut⟩ := exists_small_cut hr
  let _ : Fintype (Cut W) := (finite_referenceExits 1 W).fintype
  let w (e : Cut W) := (P).real (insideEvent W r 0 e.val.1) * r
  let mass : ℝ := ∑ e, w e
  have hw (e : Cut W) : 0 ≤ w e := mul_nonneg measureReal_nonneg hr.1.le
  have hm₀ : 0 ≤ mass := Finset.sum_nonneg fun e _ => hw e
  have hm₁ : mass < 1 := by
    rw [show mass = r * cutMass W r by
      simp only [mass, w, cutMass, tsum_fintype, ← Finset.sum_mul, mul_comm r]]
    exact hcut
  let c : ℝ := (mass + 1) / 2
  have hc₀ : 0 < c := by dsimp [c]; linarith
  have hc₁ : c < 1 := by dsimp [c]; linarith
  have hmc : mass ≤ c := by dsimp [c]; linarith
  let K := W ∪ (Finset.univ : Finset (Cut W)).image fun e => e.val.2
  let R := K.sup latticeL1 + 1
  have hR : 0 < R := Nat.succ_pos _
  have hK (x : Sites) (hx : x ∈ K) : latticeL1 x < R :=
    Nat.lt_succ_of_le (Finset.le_sup (f := latticeL1) hx)
  have hE (e : Cut W) : latticeL1 e.val.2 < R :=
    hK _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hdecay (n : ℕ) (x : Sites) (hx : n * R ≤ latticeL1 x) : tau r x ≤ c ^ n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, tau]
      exact measureReal_le_one
    | succ n ih =>
      have hx' : x ∉ W := by
        intro hxW
        have h := hK x (Finset.mem_union_left _ hxW)
        rw [Nat.succ_mul] at hx
        omega
      have hshift (e : Cut W) : n * R ≤ latticeL1 (x - e.val.2) := by
        have h := latticeL1_sub_le x e.val.2
        have he := hE e
        rw [Nat.succ_mul] at hx
        omega
      have he := homogeneous_first_exit hW ⟨hr.1.le, hr.2.le.trans (spreadPc dd 1).property.2⟩ hx'
      simp only [tsum_fintype] at he
      calc
        tau r x ≤ ∑ e, w e * tau r (x - e.val.2) := he
        _ ≤ ∑ e, w e * c ^ n := Finset.sum_le_sum fun e _ =>
          mul_le_mul_of_nonneg_left (ih _ (hshift e)) (hw e)
        _ ≤ c ^ (n + 1) := by
          rw [← Finset.sum_mul, pow_succ, mul_comm (c ^ n)]
          exact mul_le_mul_of_nonneg_right hmc (pow_nonneg hc₀.le _)
  let ρ := c ^ ((R : ℝ)⁻¹)
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hc₀ _, Real.rpow_lt_one hc₀.le hc₁ (inv_pos.mpr hR')⟩
  have hρR : ρ ^ R = c := by
    rw [← Real.rpow_natCast]
    change (c ^ ((R : ℝ)⁻¹)) ^ (R : ℝ) = c
    rw [← Real.rpow_mul hc₀.le, inv_mul_cancel₀ hR'.ne', Real.rpow_one]
  refine ⟨c⁻¹, ρ, inv_pos.mpr hc₀, hρ, (summable_geometric_lattice hρ dd).mul_left _, ?_⟩
  intro p hpr x
  let n := latticeL1 x / R
  have hlow : n * R ≤ latticeL1 x := Nat.div_mul_le_self _ _
  have hhigh : latticeL1 x ≤ (n + 1) * R :=
    (Nat.lt_mul_of_div_lt (Nat.lt_succ_self n) hR).le
  have hpow : c ^ (n + 1) ≤ ρ ^ latticeL1 x := by
    rw [← hρR, ← pow_mul, Nat.mul_comm R]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hhigh
    rw [hk, pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hρ.1.le _) (pow_le_one₀ hρ.1.le hρ.2.le)
  rw [pow_succ] at hpow
  have h := (le_div_iff₀ hc₀).mpr hpow
  rw [div_eq_mul_inv, mul_comm (ρ ^ latticeL1 x) c⁻¹] at h
  exact (tau_param_mono hpr x).trans ((hdecay n x hlow).trans h)

private theorem susceptibility_russo_subcritical {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) :
    HasDerivAt chi (∑' x : Sites, deletedPivotalSum 0 0 0 x p) p := by
  let r := (p + pc) / 2
  have hr : r ∈ Ioo (0 : ℝ) pc := ⟨by dsimp [r]; linarith [hp.1, hp.2],
    by dsimp [r]; linarith [hp.2]⟩
  have hpr : p < r := by dsimp [r]; linarith [hp.2]
  obtain ⟨_, _, _, _, hsum, hbound⟩ := subcritical_tau_exponential_majorant hr
  exact susceptibility_russo_exhaustion ⟨hp.1, hpr⟩ (hr.2.trans_le (spreadPc dd 1).property.2)
    (.of_nonneg_of_le (fun _ => measureReal_nonneg) (hbound r le_rfl) hsum)

end RussoMajorant

section Orientations

private theorem exists_bond_pair (i : Bond) : ∃ ab : Sites × Sites, i.val = s(ab.1, ab.2) := by
  obtain ⟨a, b, hab⟩ := bond_has_endpoints i
  exact ⟨(a, b), hab⟩

private def bondPair (i : Bond) : Sites × Sites := (exists_bond_pair i).choose

private theorem bondPair_eq (i : Bond) : i.val = s((bondPair i).1, (bondPair i).2) :=
  (exists_bond_pair i).choose_spec

private def orientedPair (j : Bond × Bool) : Sites × Sites :=
  if j.2 then (bondPair j.1).swap else bondPair j.1

private theorem orientedPair_eq (j : Bond × Bool) :
    j.1.val = s((orientedPair j).1, (orientedPair j).2) := by
  obtain ⟨i, t⟩ := j
  cases t
  · exact bondPair_eq i
  · exact (bondPair_eq i).trans Sym2.eq_swap

private theorem orientedPair_adj (j : Bond × Bool) :
    spreadAdj 1 (orientedPair j).1 (orientedPair j).2 := by
  have h := j.1.property
  rwa [orientedPair_eq j] at h

private abbrev DirectedBond := {ab : Sites × Sites // spreadAdj 1 ab.1 ab.2}
private abbrev Direction := ↥(unitSteps dd)

private def directedBondEquiv : Bond × Bool ≃ DirectedBond :=
  Equiv.ofBijective (fun j => ⟨orientedPair j, orientedPair_adj j⟩) (by
    constructor
    · rintro ⟨i, t⟩ ⟨j, q⟩ h
      have hpair : orientedPair (i, t) = orientedPair (j, q) := congrArg Subtype.val h
      have hij : i = j := Subtype.ext ((orientedPair_eq (i, t)).trans
        ((congrArg (fun ab : Sites × Sites => s(ab.1, ab.2)) hpair).trans (orientedPair_eq (j, q)).symm))
      subst j
      have hne := (spreadGraph dd 1).ne_of_adj (orientedPair_adj (i, false))
      cases t <;> cases q
      · rfl
      · exact (hne (congrArg Prod.fst hpair)).elim
      · exact (hne (congrArg Prod.fst hpair).symm).elim
      · rfl
    · rintro ⟨⟨u, v⟩, huv⟩
      let i : Bond := ⟨s(u, v), huv⟩
      rcases Sym2.eq_iff.mp (bondPair_eq i) with h | h
      · exact ⟨(i, false), Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩
      · exact ⟨(i, true), Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩)

private def directedStepEquiv : DirectedBond ≃ Direction × Sites where
  toFun j := (⟨j.val.2 - j.val.1, mem_unitSteps.mpr ((adj_sub _ _).mp j.property)⟩, j.val.1)
  invFun w := ⟨(w.2, w.2 + w.1.val), (adj_sub _ _).mpr (by
    simpa only [add_sub_cancel_left, Subcritical.UnitStep] using mem_unitSteps.mp w.1.property)⟩
  left_inv := by
    intro j
    apply Subtype.ext
    exact Prod.ext rfl (by change j.val.1 + (j.val.2 - j.val.1) = j.val.2; abel)
  right_inv := by
    rintro ⟨s, u⟩
    apply Prod.ext
    · apply Subtype.ext
      exact add_sub_cancel_left u s.val
    · rfl

private def recenterTargets : Sites × (Direction × Sites) ≃ Direction × (Sites × Sites) where
  toFun w := (w.2.1, (-w.2.2, w.1 - w.2.2))
  invFun w := (w.2.2 - w.2.1, (w.1, -w.2.1))
  left_inv := by rintro ⟨x, ⟨s, u⟩⟩; simp
  right_inv := by rintro ⟨s, ⟨a, b⟩⟩; simp

private def orientationIndices : Sites × (Bond × Bool) ≃ Direction × (Sites × Sites) :=
  (Equiv.prodCongr (Equiv.refl Sites) (directedBondEquiv.trans directedStepEquiv)).trans recenterTargets

private theorem deletedBondSet_diag (a : Sites) : deletedBondSet a a = univ := by
  refine eq_univ_of_forall fun i h => ?_
  have hi := i.property
  rw [h] at hi
  exact (spreadGraph dd 1).ne_of_adj hi rfl

private theorem susceptibility_orientations {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) pc) :
    deriv chi p = ∑' w : Direction × (Sites × Sites),
      (P).real (orientedPivotalEvent p 0 w.1.val w.2.1 w.2.2) := by
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans_le (spreadPc dd 1).property.2⟩
  let F (z : Sites × (Bond × Bool)) :=
    (P).real (orientedPivotalEvent p (orientedPair z.2).1 (orientedPair z.2).2 0 z.1)
  let G (w : Direction × (Sites × Sites)) :=
    (P).real (orientedPivotalEvent p 0 w.1.val w.2.1 w.2.2)
  have hG : Summable G := (summable_prod_of_nonneg (fun _ => measureReal_nonneg)).mpr
    ⟨fun s => (sum_orientedProbability hp (mem_unitSteps.mp s.property)).1, (hasSum_fintype _).summable⟩
  have heq (z : Sites × (Bond × Bool)) : F z = G (orientationIndices z) := by
    let a := (orientedPair z.2).1
    let b := (orientedPair z.2).2
    change (P).real (orientedPivotalEvent p a b 0 z.1) =
      (P).real (orientedPivotalEvent p 0 (b - a) (-a) (z.1 - a))
    have h := orientedProbability_equiv (Equiv.addLeft (-a)) (spreadAdj_translate (-a)) p a b 0 z.1
    change _ = (P).real (orientedPivotalEvent p (-a + a) (-a + b) (-a + 0) (-a + z.1)) at h
    simpa only [neg_add_cancel, add_zero, neg_add_eq_sub] using h
  have hF : Summable F := by
    rw [show F = G ∘ orientationIndices from funext heq]
    exact hG.comp_injective orientationIndices.injective
  have hsum (x : Sites) : (∑' ib : Bond × Bool, F (x, ib)) = deletedPivotalSum 0 0 0 x p := by
    rw [(hF.prod_factor x).tsum_prod, deletedPivotalSum, deletedBondSet_diag]
    apply tsum_congr
    intro i
    let u := (bondPair i).1
    let v := (bondPair i).2
    have huv : spreadAdj 1 u v := orientedPair_adj (i, false)
    rw [tsum_fintype, Fintype.sum_bool]
    change (P).real (orientedPivotalEvent p v u 0 x) + (P).real (orientedPivotalEvent p u v 0 x) =
      pivotalContribution univ i 0 x p
    have hi : i = ⟨s(u, v), huv⟩ := Subtype.ext (bondPair_eq i)
    rw [hi, add_comm]
    exact (pivotalContribution_eq_orientations huv hp' 0 x).symm
  calc
    deriv chi p = ∑' x : Sites, deletedPivotalSum 0 0 0 x p :=
      (susceptibility_russo_subcritical hp).deriv
    _ = ∑' z, F z := by rw [hF.tsum_prod]; simp_rw [hsum]
    _ = ∑' w, G w := by simp_rw [heq]; exact orientationIndices.tsum_eq G

/-- [PROVED] The deleted-edge triangle gives the susceptibility differential
lower bound at every positive subcritical parameter. -/
theorem claim07_proved : claim07 := by
  intro u v huv p hp
  have hτ := subcritical_tau_summable hp
  have hχ : 0 < chi p := zero_lt_one.trans_le (chi_one_le hτ)
  refine ⟨(susceptibility_russo_subcritical hp).differentiableAt, ?_⟩
  let G (w : Direction × (Sites × Sites)) :=
    (P).real (orientedPivotalEvent p 0 w.1.val w.2.1 w.2.2)
  let c := chi p ^ 2 * ((1 + p)⁻¹ ^ 2 - deletedTriangle u v p)
  have hstep (s : Direction) := sum_orientedProbability hp (mem_unitSteps.mp s.property)
  have hG : Summable G := (summable_prod_of_nonneg (fun _ => measureReal_nonneg)).mpr
    ⟨fun s => (hstep s).1, (hasSum_fintype _).summable⟩
  have hcount : Fintype.card Direction = 20 := by
    rw [Fintype.card_coe, card_unitSteps]
    rfl
  have hle : 20 * c ≤ ∑' w, G w := by
    rw [hG.tsum_prod, tsum_fintype]
    have hsum : (∑ _ : Direction, c) ≤ ∑ s : Direction, ∑' ab, G (s, ab) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have h := (hstep s).2
      rwa [deletedTriangle_at_step hτ huv (mem_unitSteps.mp s.property)] at h
    simpa only [Finset.sum_const, Finset.card_univ, hcount, nsmul_eq_mul, Nat.cast_ofNat] using hsum
  apply (le_div_iff₀ (sq_pos_of_pos hχ)).mpr
  calc
    _ = 20 * c := by dsimp [c]; ring
    _ ≤ _ := hle.trans_eq (susceptibility_orientations hp).symm

end Orientations

section ExitLength

private theorem reciprocal_at_exit {t g : ℝ} (ht : t ∈ Ico pTwo pc) (hmax : t ≤ 54 / 1000)
    (hstart : 15359 / 100 < chi pTwo) (hIR : ∀ r ∈ Icc pTwo t, InfraredBound r g)
    (htriangle : deletedTriangle 0 eOne pTwo < 63 / 1000) :
    0 < 1 / chi t ∧
      1 / chi t ≤ 100 / 15359 -
        20 * (((1054 / 1000)⁻¹ ^ 2 - 63 / 1000) * (t - pTwo) -
          (3 * 20 * g ^ 4 * returnIntegral) * (t - pTwo) ^ 2 / 2) := by
  let M : ℝ := (1054 / 1000)⁻¹ ^ 2 - 63 / 1000
  let B : ℝ := 3 * 20 * g ^ 4 * returnIntegral
  let F (q : ℝ) := 1 / chi q + 20 * (M * (q - pTwo) - B * (q - pTwo) ^ 2 / 2)
  have hp₀ : 0 < pTwo := by norm_num [pTwo]
  have hsub : Icc pTwo t ⊆ Ioo (0 : ℝ) pc :=
    fun _ h => ⟨hp₀.trans_le h.1, h.2.trans_lt ht.2⟩
  have hχ (q : ℝ) (hq : q ∈ Icc pTwo t) : 0 < chi q :=
    zero_lt_one.trans_le (chi_one_le (subcritical_tau_summable (hsub hq)))
  have hT (q : ℝ) (hq : q ∈ Icc pTwo t) :
      deletedTriangle 0 eOne q ≤ deletedTriangle 0 eOne pTwo + B * (q - pTwo) := by
    refine increment_le_of_hasDerivAt hq.1 fun r hr => ?_
    obtain ⟨_, _, hd, h₁, h₂, h₃⟩ :=
      claim08_proved.2 0 eOne eOne_adj pTwo t g hsub hIR r ⟨hr.1, hr.2.trans hq.2⟩
    exact ⟨_, h₁.trans (h₂.trans_le h₃), hd.hasDerivAt⟩
  have hF (q : ℝ) (hq : q ∈ Icc pTwo t) : ∃ d ≤ 0, HasDerivAt F d q := by
    obtain ⟨hd, hineq⟩ := claim07_proved 0 eOne eOne_adj q (hsub hq)
    have hder : HasDerivAt F (-deriv chi q / chi q ^ 2 + 20 * (M - B * (q - pTwo))) q := by
      have hR := hd.hasDerivAt.inv (hχ q hq).ne'
      have hL := (hasDerivAt_id' q).sub_const pTwo
      have hP := ((hL.const_mul M).sub (((hL.pow 2).const_mul B).div_const 2)).const_mul 20
      convert hR.add hP using 1
      · funext x
        simp [F, one_div]
      · ring
    refine ⟨_, ?_, hder⟩
    have hpos : 0 < 1 + q := by linarith [hq.1]
    have hm : (1054 / 1000 : ℝ)⁻¹ ^ 2 ≤ (1 + q)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (inv_anti₀ hpos (by linarith [hq.2])) 2
    have hM : M - B * (q - pTwo) ≤ (1 + q)⁻¹ ^ 2 - deletedTriangle 0 eOne q := by
      dsimp only [M]
      linarith only [hm, hT q hq, htriangle]
    have h := (mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 20)).trans hineq
    rw [neg_div]
    linarith only [h]
  have hi := increment_le_of_hasDerivAt ht.1 hF
  have hinit : 1 / chi pTwo ≤ 100 / 15359 := by
    rw [show (100 / 15359 : ℝ) = 1 / (15359 / 100) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) hstart.le
  refine ⟨one_div_pos.mpr (hχ t (right_mem_Icc.mpr ht.1)), ?_⟩
  simp only [F, mul_zero, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] at hi
  dsimp only [M, B] at hi
  linarith only [hi, hinit]

/-- [PROVED] The exit-length statement follows from the numerical bounds for the
starting deleted triangle and the return integral. -/
theorem claim10_of_triangle_and_return_bounds
    (htriangle : deletedTriangle 0 eOne pTwo < 63 / 1000)
    (hreturn : returnIntegral < 405 / 1000) : claim10 := by
  intro p Γ hp hstart hIR
  have strictLength {cap δ : ℝ} (hcap : Γ ≤ cap) (hδ : 0 ≤ δ)
      (htest : (cap, δ) ∈ ({(5 / 4, 787 / 100000), (13 / 10, 79 / 10000),
        (7 / 5, 793 / 100000)} : Set (ℝ × ℝ))) : 20 * (p - pTwo) < δ := by
    by_contra! h
    obtain ⟨htop, hneg⟩ := exitLengthTests_proved hreturn htest
    let t := pTwo + δ / 20
    have ht : t ∈ Icc pTwo p := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hg (q) (hq : q ∈ Icc pTwo t) : InfraredBound q (alpha * cap) :=
      infraredBound_mono (hIR q ⟨hq.1, hq.2.trans ht.2⟩)
        (mul_le_mul_of_nonneg_left hcap (by norm_num [alpha]))
    obtain ⟨hpos, hle⟩ := reciprocal_at_exit ⟨ht.1, ht.2.trans_lt hp.2⟩ htop.le hstart hg htriangle
    rw [show t - pTwo = δ / 20 by dsimp [t]; ring] at hle
    linarith only [hpos, hle, hneg]
  refine ⟨?_, fun h => strictLength h (by norm_num) (by simp),
    fun h => strictLength h (by norm_num) (by simp), fun h => strictLength h (by norm_num) (by simp)⟩
  intro h
  rw [show pTwo + (p - pTwo) = p by ring] at h ⊢
  exact reciprocal_at_exit hp h hstart hIR htriangle

end ExitLength

end MSF10
