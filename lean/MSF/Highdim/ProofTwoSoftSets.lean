import MSF.Highdim.ProofCountCap
import MSF.Highdim.ProofExploration
import MSF.Highdim.ProofTargetDensity
import MSF.Highdim.Vocabulary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Result 30 of the manuscript, the marked common-cluster lower bound. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (finiteBox mem_finiteBox)
open scoped BigOperators Classical ENNReal Topology

open private pathInSet exteriorCriticalCluster softSetBounds markedContactWeight
  sharedMarkedContactWeight from MSF.Highdim.StatementsB
open private measurable_reachable measurable_spreadOpened spreadOpened_symm
  spreadLaw_probability spreadWeight_eq_label from MSF.Highdim.ProofForestLower
open private kernel_sub_comm reachable_translate spreadAdj_translate spreadWeight_translate translateBond
  translateBond_injective translateLabels from MSF.Highdim.ProofPropUpper
open private disjointOpen disjointOpen_le openBonds mem_openBonds openBonds_config
  openBonds_mono openLabel measurable_openLabel bondConfig from MSF.Highdim.ProofTargetDensity
open private rad_le_of_spreadAdj rad_triangle from MSF.Highdim.ProofDyadicDensity
open private rad_sub_rev from MSF.Highdim.ProofExploration
open private kernel_scale kernel_two_conv_finite from MSF.Highdim.ProofPropPoint
open private shellCount from MSF.Highdim.Vocabulary

attribute [local instance] spreadLaw_probability

variable {d R : ℕ}

private abbrev Critical (ω : SpreadWgt d R) := spreadOpened ω (spreadPc d R : ℝ)
private abbrev BondTest (d R : ℕ) := Finset (SpreadBond d R) → Prop

private def openedBonds (ω : SpreadWgt d R) (F : Finset (SpreadBond d R)) : Prop :=
  ∀ e ∈ F, (ω e : ℝ) ≤ (spreadPc d R : ℝ)

private def witnessEvent (P : BondTest d R) : Set (SpreadWgt d R) :=
  {ω | ∃ F, openedBonds ω F ∧ P F}

private def apart (P Q : BondTest d R) : BondTest d R :=
  fun F => ∃ I J, I ⊆ F ∧ J ⊆ F ∧ Disjoint I J ∧ P I ∧ Q J

private theorem apart_mono (P Q : BondTest d R) : Monotone (apart P Q) := by
  rintro F F' h ⟨I, J, hi, hj, hd, hp, hq⟩
  exact ⟨I, J, hi.trans h, hj.trans h, hd, hp, hq⟩

private theorem witness_apart {P Q : BondTest d R} {ω : SpreadWgt d R}
    {I J : Finset (SpreadBond d R)} (hi : openedBonds ω I) (hj : openedBonds ω J)
    (hd : Disjoint I J) (hp : P I) (hq : Q J) : ω ∈ witnessEvent (apart P Q) := by
  refine ⟨I ∪ J, ?_, I, J, Finset.subset_union_left, Finset.subset_union_right, hd, hp, hq⟩
  intro e he
  exact (Finset.mem_union.mp he).elim (hi e) (hj e)

private theorem witness_apart_three {P Q S : BondTest d R} {ω : SpreadWgt d R}
    {I J K : Finset (SpreadBond d R)} (hi : openedBonds ω I) (hj : openedBonds ω J)
    (hk : openedBonds ω K) (hij : Disjoint I J) (hik : Disjoint I K) (hjk : Disjoint J K)
    (hp : P I) (hq : Q J) (hs : S K) : ω ∈ witnessEvent (apart P (apart Q S)) :=
  witness_apart hi (fun e he => (Finset.mem_union.mp he).elim (hj e) (hk e))
    (Finset.disjoint_union_right.mpr ⟨hij, hik⟩) hp
    ⟨J, K, Finset.subset_union_left, Finset.subset_union_right, hjk, hq, hs⟩

private def bondMarginal (d R : ℕ) : Measure Bool :=
  (volume : Measure unitInterval).map (openLabel (spreadPc d R : ℝ))

private instance bondMarginal_probability : IsProbabilityMeasure (bondMarginal d R) :=
  by unfold bondMarginal; infer_instance

private def cutoffConfig (F : Finset (SpreadBond d R)) (ω : SpreadWgt d R) : F → Bool :=
  fun e => openLabel (spreadPc d R : ℝ) (ω e.val)

private theorem cutoffConfig_real (F : Finset (SpreadBond d R)) (E : Set (F → Bool)) :
    (spreadLaw d R).real (cutoffConfig F ⁻¹' E) =
      (Measure.pi (fun _ : F => bondMarginal d R)).real E := by
  let project : SpreadWgt d R → F → unitInterval := fun ω e => ω e.val
  let threshold : (F → unitInterval) → F → Bool := fun ω e => openLabel (spreadPc d R : ℝ) (ω e)
  have hp : Measurable project := measurable_pi_iff.mpr fun e => measurable_pi_apply e.val
  have ht : Measurable threshold :=
    measurable_pi_iff.mpr fun e => (measurable_openLabel _).comp (measurable_pi_apply e)
  have hm : (spreadLaw d R).map project = Measure.infinitePi (fun _ : F => volume) :=
    Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
  change (spreadLaw d R).real ((threshold ∘ project) ⁻¹' E) = _
  rw [← map_measureReal_apply (ht.comp hp) E.to_countable.measurableSet,
    ← Measure.map_map ht hp, hm]
  change ((Measure.infinitePi (fun _ : F => (volume : Measure unitInterval))).map
    (fun ω e => openLabel (spreadPc d R : ℝ) (ω e))).real E = _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_openLabel _), Measure.infinitePi_eq_pi]
  rfl

private def cutoffEvent (F : Finset (SpreadBond d R)) (P : BondTest d R) : Set (F → Bool) :=
  {σ | P ((openBonds σ).map (Function.Embedding.subtype _))}

private theorem cutoffEvent_upper (F : Finset (SpreadBond d R)) {P : BondTest d R}
    (hP : Monotone P) : IsUpperSet (cutoffEvent F P) :=
  fun _ _ h hp => hP (Finset.map_subset_map.mpr (openBonds_mono h)) hp

private theorem preimage_cutoffEvent (F : Finset (SpreadBond d R)) {P : BondTest d R}
    (hP : Monotone P) : cutoffConfig F ⁻¹' cutoffEvent F P =
      {ω | ∃ I ⊆ F, openedBonds ω I ∧ P I} := by
  ext ω
  let O := (openBonds (cutoffConfig F ω)).map (Function.Embedding.subtype _)
  have hO (e : SpreadBond d R) : e ∈ O ↔ e ∈ F ∧ (ω e : ℝ) ≤ (spreadPc d R : ℝ) := by
    simp only [O, Finset.mem_map, mem_openBonds, cutoffConfig, openLabel, decide_eq_true_eq]
    exact ⟨fun ⟨i, hi, he⟩ => he ▸ ⟨i.property, hi⟩, fun ⟨he, ho⟩ => ⟨⟨e, he⟩, ho, rfl⟩⟩
  change P O ↔ ∃ I ⊆ F, openedBonds ω I ∧ P I
  exact ⟨fun hp => ⟨O, fun e he => (hO e |>.mp he).1, fun e he => (hO e |>.mp he).2, hp⟩,
    fun ⟨I, hi, ho, hp⟩ => hP (fun e he => (hO e).mpr ⟨hi he, ho e he⟩) hp⟩

private theorem cutoff_apart_subset (F : Finset (SpreadBond d R)) {P Q : BondTest d R} :
    cutoffEvent F (apart P Q) ⊆ disjointOpen (cutoffEvent F P) (cutoffEvent F Q) := by
  intro σ hσ
  obtain ⟨I, J, hi, hj, hd, hp, hq⟩ := hσ
  let pull (H : Finset (SpreadBond d R)) := (openBonds σ).filter fun e : F => e.val ∈ H
  have hmap {H : Finset (SpreadBond d R)}
      (hH : H ⊆ (openBonds σ).map (Function.Embedding.subtype _)) :
      (pull H).map (Function.Embedding.subtype _) = H := by
    ext e
    constructor
    · rintro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp hi).2
    · intro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hH he)
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩, rfl⟩
  refine ⟨pull I, pull J, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · exact (Finset.disjoint_map (Function.Embedding.subtype _)).mp (by rwa [hmap hi, hmap hj])
  · change P ((openBonds (bondConfig (pull I))).map (Function.Embedding.subtype _))
    rwa [openBonds_config, hmap hi]
  · change Q ((openBonds (bondConfig (pull J))).map (Function.Embedding.subtype _))
    rwa [openBonds_config, hmap hj]

/-- BK for increasing events certified by finite sets of open bonds. -/
private theorem witness_bk {P Q : BondTest d R} (hP : Monotone P) (hQ : Monotone Q) :
    (spreadLaw d R).real (witnessEvent (apart P Q)) ≤
      (spreadLaw d R).real (witnessEvent P) * (spreadLaw d R).real (witnessEvent Q) := by
  let μ := spreadLaw d R
  let E (F : Finset (SpreadBond d R)) := cutoffConfig F ⁻¹' cutoffEvent F (apart P Q)
  have hE (F) : E F = {ω | ∃ I ⊆ F, openedBonds ω I ∧ apart P Q I} :=
    preimage_cutoffEvent F (apart_mono P Q)
  have hUnion : witnessEvent (apart P Q) = ⋃ F, E F := by
    ext ω
    simp only [mem_iUnion, hE, witnessEvent, mem_ofPred_eq]
    exact ⟨fun ⟨I, ho, hp⟩ => ⟨I, I, Subset.rfl, ho, hp⟩, fun ⟨_, I, _, ho, hp⟩ => ⟨I, ho, hp⟩⟩
  have hd : Directed (· ⊆ ·) E := by
    intro I J
    refine ⟨I ∪ J, ?_, ?_⟩
    · rw [hE, hE]
      rintro ω ⟨K, hK, ho, hp⟩
      exact ⟨K, hK.trans Finset.subset_union_left, ho, hp⟩
    · rw [hE, hE]
      rintro ω ⟨K, hK, ho, hp⟩
      exact ⟨K, hK.trans Finset.subset_union_right, ho, hp⟩
  have hcut (F) (A : BondTest d R) (hA : Monotone A) :
      μ.real (cutoffConfig F ⁻¹' cutoffEvent F A) ≤ μ.real (witnessEvent A) := by
    rw [preimage_cutoffEvent F hA]
    exact measureReal_mono (fun _ ⟨I, _, ho, hp⟩ => ⟨I, ho, hp⟩)
  have hbound (F) : μ.real (E F) ≤ μ.real (witnessEvent P) * μ.real (witnessEvent Q) := by
    dsimp only [E, μ]
    rw [cutoffConfig_real]
    refine (measureReal_mono (cutoff_apart_subset F)).trans
      ((disjointOpen_le _ (cutoffEvent_upper F hP) (cutoffEvent_upper F hQ)).trans ?_)
    rw [← cutoffConfig_real, ← cutoffConfig_real]
    exact mul_le_mul (hcut F P hP) (hcut F Q hQ) measureReal_nonneg measureReal_nonneg
  let a := μ.real (witnessEvent P) * μ.real (witnessEvent Q)
  have ha : 0 ≤ a := mul_nonneg measureReal_nonneg measureReal_nonneg
  have hle : μ (witnessEvent (apart P Q)) ≤ ENNReal.ofReal a := by
    rw [hUnion, hd.measure_iUnion]
    exact iSup_le fun F => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E F))]
      exact ENNReal.ofReal_le_ofReal (hbound F)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal ha)

private def certified (W : Set (Site d)) (x y : Site d) : BondTest d R :=
  fun F => pathInSet W (fun u v => ∃ e ∈ F, e.val = s(u, v)) x y

private theorem certified_mono (W : Set (Site d)) (x y : Site d) :
    Monotone (certified (R := R) W x y) := by
  rintro F F' h ⟨hx, hy, hxy⟩
  exact ⟨hx, hy, Relation.ReflTransGen.mono
    (fun _ _ ⟨hu, hv, e, he, heuv⟩ => ⟨hu, hv, e, h he, heuv⟩) _ _ hxy⟩

private def connectionEvent (W : Set (Site d)) (x y : Site d) : Set (SpreadWgt d R) :=
  {ω | pathInSet W (Critical ω) x y}

private abbrev connectionProb (R : ℕ) (W : Set (Site d)) (x y : Site d) : ℝ :=
  (spreadLaw d R).real (connectionEvent W x y)

private theorem measurable_connectionEvent (W : Set (Site d)) (x y : Site d) :
    MeasurableSet (connectionEvent (R := R) W x y) :=
  (measurable_const.and (measurable_const.and (measurable_reachable
    (fun u v => measurable_const.and (measurable_const.and (measurable_spreadOpened _ u v))) x y))).setOf

private def connectionGraph (ω : SpreadWgt d R) (W : Set (Site d)) : SimpleGraph (Site d) where
  Adj u v := u ∈ W ∧ v ∈ W ∧ Critical ω u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, spreadOpened_symm h.2.2⟩⟩
  loopless := ⟨fun u h => (spreadGraph d R).loopless.irrefl u h.2.2.1⟩

private theorem simpleConnection {ω : SpreadWgt d R} {W : Set (Site d)} {x y : Site d}
    (h : ω ∈ connectionEvent W x y) :
    ∃ p : (connectionGraph ω W).Walk x y, p.IsPath ∧ ∀ i ≤ p.length, p.getVert i ∈ W := by
  have hr := ((connectionGraph ω W).reachable_iff_reflTransGen x y).mpr h.2.2
  let p := hr.some.toPath
  refine ⟨p.val, p.property, fun i hi => ?_⟩
  by_cases hlt : i < p.val.length
  · exact (p.val.adj_getVert_succ hlt).1
  · rw [p.val.getVert_of_length_le (by omega)]
    exact h.2.1

private def bondAt {ω : SpreadWgt d R} {W : Set (Site d)} {x y : Site d}
    (p : (connectionGraph ω W).Walk x y) (i : Fin p.length) : SpreadBond d R :=
  ⟨s(p.getVert i, p.getVert (i + 1 : ℕ)), (p.adj_getVert_succ i.isLt).2.2.1⟩

private def segmentBonds {ω : SpreadWgt d R} {W : Set (Site d)} {x y : Site d}
    (p : (connectionGraph ω W).Walk x y) (a b : ℕ) : Finset (SpreadBond d R) :=
  (Finset.univ.filter fun i : Fin p.length => a ≤ (i : ℕ) ∧ (i : ℕ) < b).image (bondAt p)

private theorem segment_open {ω : SpreadWgt d R} {W : Set (Site d)} {x y : Site d}
    (p : (connectionGraph ω W).Walk x y) (a b : ℕ) : openedBonds ω (segmentBonds p a b) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact (spreadWeight_eq_label ω (p.adj_getVert_succ i.isLt).2.2.1) ▸
    (p.adj_getVert_succ i.isLt).2.2.2

private theorem segment_certified {ω : SpreadWgt d R} {W D : Set (Site d)} {x y : Site d}
    (p : (connectionGraph ω W).Walk x y) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    (hD : ∀ i, a ≤ i → i ≤ b → p.getVert i ∈ D) :
    certified D (p.getVert a) (p.getVert b) (segmentBonds p a b) := by
  refine ⟨hD a le_rfl hab, hD b hab le_rfl, ?_⟩
  let rel := fun u v => u ∈ D ∧ v ∈ D ∧ ∃ e ∈ segmentBonds p a b, e.val = s(u, v)
  have hi (i : ℕ) (hai : a ≤ i) (hib : i < b) : rel (p.getVert i) (p.getVert (i + 1)) := by
    let j : Fin p.length := ⟨i, hib.trans_le hb⟩
    exact ⟨hD i hai hib.le, hD (i + 1) (by omega) (by omega), bondAt p j,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai, hib⟩, rfl⟩, rfl⟩
  have hpath (i : ℕ) (hai : a ≤ i) (hib : i ≤ b) :
      Relation.ReflTransGen rel (p.getVert a) (p.getVert i) := by
    induction i, hai using Nat.le_induction with
    | base => exact .refl
    | succ i hai ih => exact (ih (by omega)).tail (hi i hai (by omega))
  exact hpath b hab le_rfl

private theorem segment_disjoint {ω : SpreadWgt d R} {W : Set (Site d)} {x y : Site d}
    {p : (connectionGraph ω W).Walk x y} (hp : p.IsPath) {a b c e : ℕ} (hbc : b ≤ c) :
    Disjoint (segmentBonds p a b) (segmentBonds p c e) := by
  apply Finset.disjoint_left.mpr
  rintro f hf hf'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hf'
  have hij : (i : ℕ) < j := ((Finset.mem_filter.mp hi).2.2.trans_le hbc).trans_le
    (Finset.mem_filter.mp hj).2.1
  have he := Sym2.eq_iff.mp (congrArg Subtype.val hj')
  have hiL := i.isLt
  have hjL := j.isLt
  rcases he with he | he
  · exact (ne_of_gt hij) (hp.getVert_injOn hjL.le hiL.le he.1)
  · exact (by omega : (j : ℕ) + 1 ≠ (i : ℕ))
      (hp.getVert_injOn (by exact hjL) hiL.le he.2)

private theorem witness_certified (W : Set (Site d)) (x y : Site d) :
    witnessEvent (certified (R := R) W x y) = connectionEvent W x y := by
  ext ω
  constructor
  · rintro ⟨F, ho, hx, hy, hxy⟩
    refine ⟨hx, hy, Relation.ReflTransGen.mono
      (fun u v ⟨hu, hv, e, he, huv⟩ => ⟨hu, hv, ?_⟩) _ _ hxy⟩
    have ha : spreadAdj R u v := by
      have h := e.property
      rw [huv] at h
      exact h
    refine ⟨ha, ?_⟩
    rw [spreadWeight_eq_label ω ha, ← (Subtype.ext huv : e = ⟨s(u, v), ha⟩)]
    exact ho e he
  · intro h
    obtain ⟨p, _, hp⟩ := simpleConnection h
    refine ⟨segmentBonds p 0 p.length, segment_open p 0 p.length, ?_⟩
    simpa only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using
      segment_certified p (Nat.zero_le _) le_rfl (fun i _ hi => hp i hi)

private theorem connection_bk (W D : Set (Site d)) (u v x y : Site d) :
    (spreadLaw d R).real (witnessEvent (apart (certified W u v) (certified D x y))) ≤
      connectionProb R W u v * connectionProb R D x y := by
  simpa only [witness_certified] using
    witness_bk (certified_mono (R := R) W u v) (certified_mono (R := R) D x y)

private theorem connection_bk_three (A B C : Set (Site d)) (u v x y z w : Site d) :
    (spreadLaw d R).real (witnessEvent (apart (certified A u v)
      (apart (certified B x y) (certified C z w)))) ≤
      connectionProb R A u v * (connectionProb R B x y * connectionProb R C z w) := by
  refine (witness_bk (certified_mono (R := R) A u v) (apart_mono (certified B x y)
    (certified C z w))).trans ?_
  rw [witness_certified]
  exact mul_le_mul_of_nonneg_left (connection_bk B C x y z w) measureReal_nonneg

private theorem fullConnection (x y : Site d) :
    connectionProb R univ x y = t_c R (y - x) := by
  let E : Set (SpreadWgt d R) := {ω | y - x ∈ spreadCluster ω (spreadPc d R : ℝ) 0}
  have hE : MeasurableSet E := (measurable_reachable (measurable_spreadOpened _) _ _).setOf
  have hMap : (spreadLaw d R).map (translateLabels x) = spreadLaw d R :=
    Measure.map_infinitePi_infinitePi_of_inj (translateBond_injective x)
  have hm : Measurable (translateLabels (R := R) x) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply (translateBond x e)
  have hPre : translateLabels x ⁻¹' E = connectionEvent univ x y := by
    ext ω
    have hPath := reachable_translate x (u := 0) (v := y - x)
      (r₁ := Critical (translateLabels x ω)) (r₂ := Critical ω)
      (fun u v => by simp only [Critical, spreadOpened, spreadWeight_translate, spreadAdj_translate])
    rw [add_zero, show x + (y - x) = y by abel] at hPath
    change Relation.ReflTransGen (Critical (translateLabels x ω)) 0 (y - x) ↔
      pathInSet univ (Critical ω) x y
    simpa only [pathInSet, mem_univ, true_and] using hPath
  change (spreadLaw d R).real (connectionEvent univ x y) = _
  rw [← hPre, ← map_measureReal_apply hm hE, hMap]
  rfl

private theorem connection_symm {ω : SpreadWgt d R} {W : Set (Site d)} {x y : Site d}
    (h : ω ∈ connectionEvent W x y) : ω ∈ connectionEvent W y x :=
  ⟨h.2.1, h.1, ((connectionGraph ω W).reachable_iff_reflTransGen y x).mp
    (((connectionGraph ω W).reachable_iff_reflTransGen x y).mpr h.2.2).symm⟩

private theorem connection_trans {ω : SpreadWgt d R} {W : Set (Site d)} {x y z : Site d}
    (h : ω ∈ connectionEvent W x y) (h' : ω ∈ connectionEvent W y z) :
    ω ∈ connectionEvent W x z :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

private def contactCandidates (R : ℕ) (G : Finset (Site d)) : Finset (Site d × Site d) :=
  (G.product (finiteBox 0 R)).image fun (u, v) => (u, u + v)

private def ports (R : ℕ) (G : Finset (Site d)) (W : Set (Site d)) : Finset (Site d × Site d) :=
  (contactCandidates R G).filter fun e => e.2 ∈ W ∧ spreadAdj R e.1 e.2

private theorem mem_ports {G : Finset (Site d)} {W : Set (Site d)} {e : Site d × Site d} :
    e ∈ ports R G W ↔ e.1 ∈ G ∧ e.2 ∈ W ∧ spreadAdj R e.1 e.2 := by
  constructor
  · intro he
    obtain ⟨h, hw, ha⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_product.mp huv).1, hw, ha⟩
  · rintro ⟨hu, hw, ha⟩
    have hr : e.2 - e.1 ∈ finiteBox 0 R := (mem_finiteBox ..).mpr (by
      change rad (e.2 - e.1 - 0) ≤ R
      rw [sub_zero, rad_sub_rev]
      exact rad_le_of_spreadAdj ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(e.1, e.2 - e.1),
      Finset.mem_product.mpr ⟨hu, hr⟩, Prod.ext rfl (by simp)⟩, hw, ha⟩

private def earlyPart (U₁ U₂ G₁ G₂ : Finset (Site d)) := (U₁ \ G₁) ∪ (U₂ \ G₂)

private def exterior (U₁ U₂ : Finset (Site d)) : Set (Site d) :=
  ((U₁ ∪ U₂ : Finset (Site d)) : Set (Site d))ᶜ

private def throughSite (R : ℕ) (u a v : Site d) : Set (SpreadWgt d R) :=
  witnessEvent (apart (certified univ u a) (certified univ a v))

private def throughPorts (R : ℕ) (W : Set (Site d)) (u v : Site d)
    (e f : Site d × Site d) : Set (SpreadWgt d R) :=
  witnessEvent (apart (certified univ u e.1) (apart (certified W e.2 f.2) (certified univ f.1 v)))

/-- Split a simple path at an early site or at its last exit and following entrance.
For the two-port bound the BK witnesses use the three intervening paths, so the
upper bound can drop the probabilities of the two crossing bonds. -/
private theorem connection_cover {U₁ U₂ G₁ G₂ : Finset (Site d)} {x y : Site d}
    (h₁ : G₁ ⊆ U₁) (h₂ : G₂ ⊆ U₂) (hx : x ∈ G₁) (hy : y ∈ G₂)
    (hdis : Disjoint U₁ U₂) (hsep : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ spreadAdj R u v)
    {ω : SpreadWgt d R} (hω : ω ∈ connectionEvent univ x y) :
    (∃ a ∈ earlyPart U₁ U₂ G₁ G₂, ω ∈ throughSite R x a y) ∨
      ∃ e ∈ ports R G₁ (exterior U₁ U₂), ∃ f ∈ ports R G₂ (exterior U₁ U₂),
        ω ∈ throughPorts R (exterior U₁ U₂) x y e f := by
  obtain ⟨p, hp, _⟩ := simpleConnection hω
  let z := p.getVert
  have hz₀ : z 0 = x := p.getVert_zero
  have hzL : z p.length = y := p.getVert_length
  have hzU₂ : z p.length ∈ U₂ := by rw [hzL]; exact h₂ hy
  by_cases hA : ∃ j ≤ p.length, z j ∈ earlyPart U₁ U₂ G₁ G₂
  · obtain ⟨j, hj, hjA⟩ := hA
    refine Or.inl ⟨z j, hjA, ?_⟩
    have hc₁ := segment_certified p (Nat.zero_le j) hj (D := univ) (fun _ _ _ => mem_univ _)
    have hc₂ := segment_certified p hj le_rfl (D := univ) (fun _ _ _ => mem_univ _)
    rw [← hz₀, ← hzL]
    exact witness_apart (segment_open p 0 j) (segment_open p j p.length)
      (segment_disjoint hp le_rfl) hc₁ hc₂
  · let visits := (Finset.range (p.length + 1)).filter fun j => z j ∈ U₁
    have hVisit : visits.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, hz₀ ▸ h₁ hx⟩⟩
    let j := visits.max' hVisit
    have hj := Finset.mem_filter.mp (visits.max'_mem hVisit)
    have hjL : j ≤ p.length := by have := Finset.mem_range.mp hj.1; omega
    have hjLast (i : ℕ) (hji : j < i) (hi : i ≤ p.length) : z i ∉ U₁ := by
      intro hi₁
      exact hji.not_ge (visits.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi₁⟩))
    have hjLt : j < p.length := by
      apply lt_of_le_of_ne hjL
      intro he
      exact Finset.disjoint_left.mp hdis (he ▸ hj.2) hzU₂
    let after := (Finset.Ioc j p.length).filter fun i => z i ∈ U₂
    have hAfter : after.Nonempty := ⟨p.length, Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hjLt, le_rfl⟩, hzU₂⟩⟩
    let l := after.min' hAfter
    obtain ⟨hlJL, hl₂⟩ := Finset.mem_filter.mp (after.min'_mem hAfter)
    obtain ⟨hjl, hlL⟩ := Finset.mem_Ioc.mp hlJL
    have hlFirst (i : ℕ) (hji : j < i) (hil : i < l) : z i ∉ U₂ := by
      intro hi₂
      exact hil.not_ge (after.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨hji, hil.le.trans hlL⟩, hi₂⟩))
    have hgap : j + 1 < l := by
      apply lt_of_le_of_ne (by omega : j + 1 ≤ l)
      intro he
      apply hsep _ hj.2 _ hl₂
      simpa only [he] using (show spreadAdj R (z j) (z (j + 1)) from
        (p.adj_getVert_succ hjLt).2.2.1)
    have hW (i : ℕ) (hi : j + 1 ≤ i) (hi' : i ≤ l - 1) : z i ∈ exterior U₁ U₂ := by
      change ¬ z i ∈ U₁ ∪ U₂
      exact fun hu => (Finset.mem_union.mp hu).elim (hjLast i (by omega) (by omega))
        (hlFirst i (by omega) (by omega))
    have hjG : z j ∈ G₁ := by
      by_contra h
      exact hA ⟨j, hjL, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj.2, h⟩)⟩
    have hlG : z l ∈ G₂ := by
      by_contra h
      exact hA ⟨l, hlL, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hl₂, h⟩)⟩
    have ha₁ : spreadAdj R (z j) (z (j + 1)) := (p.adj_getVert_succ hjLt).2.2.1
    have ha₂ : spreadAdj R (z l) (z (l - 1)) := by
      have ha := (p.adj_getVert_succ (i := l - 1) (by omega)).2.2.1
      rw [show l - 1 + 1 = l by omega] at ha
      exact SimpleGraph.Adj.symm (G := spreadGraph d R) ha
    refine Or.inr ⟨(z j, z (j + 1)), mem_ports.mpr ⟨hjG, hW _ le_rfl (by omega), ha₁⟩,
      (z l, z (l - 1)), mem_ports.mpr ⟨hlG, hW _ (by omega) le_rfl, ha₂⟩, ?_⟩
    have hc₁ := segment_certified p (Nat.zero_le j) hjL (D := univ) (fun _ _ _ => mem_univ _)
    have hc₂ := segment_certified p (by omega : j + 1 ≤ l - 1) (by omega) hW
    have hc₃ := segment_certified p hlL le_rfl (D := univ) (fun _ _ _ => mem_univ _)
    rw [← hz₀, ← hzL]
    exact witness_apart_three (segment_open p 0 j) (segment_open p (j + 1) (l - 1))
      (segment_open p l p.length) (segment_disjoint hp (by omega))
      (segment_disjoint hp (by omega)) (segment_disjoint hp (by omega)) hc₁ hc₂ hc₃

private theorem connection_cost {U₁ U₂ G₁ G₂ : Finset (Site d)} {x y : Site d}
    (h₁ : G₁ ⊆ U₁) (h₂ : G₂ ⊆ U₂) (hx : x ∈ G₁) (hy : y ∈ G₂)
    (hdis : Disjoint U₁ U₂) (hsep : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ spreadAdj R u v) :
    let W := exterior U₁ U₂
    connectionProb R univ x y ≤
      (∑ a ∈ earlyPart U₁ U₂ G₁ G₂, connectionProb R univ x a * connectionProb R univ a y) +
      ∑ e ∈ ports R G₁ W, ∑ f ∈ ports R G₂ W,
        connectionProb R univ x e.1 * (connectionProb R W e.2 f.2 * connectionProb R univ f.1 y) := by
  let W := exterior U₁ U₂
  let A := earlyPart U₁ U₂ G₁ G₂
  let B := ⋃ a ∈ A, throughSite R x a y
  let C := ⋃ e ∈ ports R G₁ W, ⋃ f ∈ ports R G₂ W, throughPorts R W x y e f
  have hSub : connectionEvent univ x y ⊆ B ∪ C := by
    intro ω hω
    rcases connection_cover h₁ h₂ hx hy hdis hsep hω with ⟨a, ha, h⟩ | ⟨e, he, f, hf, h⟩
    · exact Or.inl (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, h⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he,
        mem_iUnion.mpr ⟨f, mem_iUnion.mpr ⟨hf, h⟩⟩⟩⟩)
  refine ((measureReal_mono hSub).trans (measureReal_union_le B C)).trans (add_le_add ?_ ?_)
  · exact (measureReal_biUnion_finset_le A _).trans
      (Finset.sum_le_sum fun a _ => connection_bk univ univ x a a y)
  · refine (measureReal_biUnion_finset_le (ports R G₁ W) _).trans (Finset.sum_le_sum fun e _ => ?_)
    exact (measureReal_biUnion_finset_le (ports R G₂ W) _).trans
      (Finset.sum_le_sum fun f _ => connection_bk_three univ W univ x e.1 e.2 f.2 f.1 y)

private def throughJunction (R : ℕ) (x y z a : Site d) : Set (SpreadWgt d R) :=
  witnessEvent (apart (certified univ x a) (apart (certified univ a y) (certified univ a z)))

/-- The third path starts at the last common vertex of the two original paths. -/
private theorem junction_cover {W : Set (Site d)} {x y z : Site d} {ω : SpreadWgt d R}
    (hxy : ω ∈ connectionEvent W x y) (hxz : ω ∈ connectionEvent W x z) :
    ∃ a, ω ∈ throughJunction R x y z a := by
  obtain ⟨p, hp, _⟩ := simpleConnection hxy
  obtain ⟨q, _, _⟩ := simpleConnection hxz
  let meet := (Finset.range (q.length + 1)).filter fun j =>
    ∃ i ≤ p.length, q.getVert j = p.getVert i
  have hmeet : meet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, 0, Nat.zero_le _, by simp⟩⟩
  let j := meet.max' hmeet
  obtain ⟨hj', i, hi, he⟩ := Finset.mem_filter.mp (meet.max'_mem hmeet)
  have hj : j ≤ q.length := by have := Finset.mem_range.mp hj'; omega
  have hlast (l : ℕ) (hjl : j < l) (hl : l ≤ q.length) (t : ℕ) (ht : t ≤ p.length) :
      q.getVert l ≠ p.getVert t := by
    intro hEq
    exact hjl.not_ge (meet.le_max' _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), t, ht, hEq⟩))
  have hDis (a b : ℕ) : Disjoint (segmentBonds p a b) (segmentBonds q j q.length) := by
    apply Finset.disjoint_left.mpr
    rintro f hf hf'
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hf'
    have hjk := (Finset.mem_filter.mp hk).2.1
    have hkL := k.isLt
    have hlL := l.isLt
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hk') with hb | hb
    · exact hlast (k + 1) (by omega) (by omega) (l + 1) (by omega) hb.2
    · exact hlast (k + 1) (by omega) (by omega) l (by omega) hb.2
  have hc₁ := segment_certified p (Nat.zero_le i) hi (D := univ) (fun _ _ _ => mem_univ _)
  have hc₂ := segment_certified p hi le_rfl (D := univ) (fun _ _ _ => mem_univ _)
  have hc₃ := segment_certified q hj le_rfl (D := univ) (fun _ _ _ => mem_univ _)
  rw [he] at hc₃
  refine ⟨p.getVert i, ?_⟩
  exact witness_apart_three (segment_open p 0 i) (segment_open p i p.length)
    (segment_open q j q.length) (segment_disjoint hp le_rfl) (hDis 0 i) (hDis i p.length)
    (by simpa only [SimpleGraph.Walk.getVert_zero] using hc₁)
    (by simpa only [SimpleGraph.Walk.getVert_length] using hc₂)
    (by simpa only [SimpleGraph.Walk.getVert_length] using hc₃)

private theorem kernel_nonnegative (j : ℝ) (x : Site d) : 0 ≤ k j x :=
  Real.rpow_nonneg (by positivity) _

private theorem bulk_bounds (mf : MeanField d R) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ x y : Site d, c * k 2 (x - y) ≤ connectionProb R univ x y) ∧
    ∀ x y : Site d, connectionProb R univ x y ≤ C * k 2 (x - y) := by
  obtain ⟨c, C, hc, hC, h⟩ := mf.bounds
  refine ⟨c, C, hc, hc.trans_le hC, fun x y => ?_, fun x y => ?_⟩ <;>
    rw [fullConnection, kernel_sub_comm 2 x y]
  · exact (h _).1
  · exact (h _).2

private def capacityCoefficient (d : ℕ) (L : ℝ) := (2 : ℝ) ^ (2 - (d : ℝ)) / (32 * L)

/-- The low-potential sites retain a fixed fraction of the original mass (2102–2109). -/
private theorem potential_weights (mf : MeanField d R) {U G : Finset (Site d)} {L η m : ℝ}
    (hL : 1 ≤ L) (hη : η ≤ 1 / 4) (hm : 0 < m) (hG : softSetBounds G U L η m) :
    ∃ T ⊆ G, ∃ μ : T → ℝ, (∀ u, 0 ≤ μ u) ∧
      (∀ z : Site d, (∑ u : T, μ u * k 2 (z - u.val)) ≤ 1) ∧
      capacityCoefficient d L * m ≤ ∑ u : T, μ u ∧ (∑ u : T, μ u) ≤ L * m := by
  obtain ⟨hGU, hU, hU', hSmall, hE⟩ := hG
  have hsize := Finset.card_sdiff_add_card_eq_card hGU
  have hsize' : ((U \ G).card : ℝ) + G.card = U.card := by exact_mod_cast hsize
  have hGsize : (1 / 2 : ℝ) * m ≤ G.card := by
    nlinarith only [hsize', hU, hSmall, mul_le_mul_of_nonneg_right hη hm.le]
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨T, hTG, hHalf, hRows⟩ := WP2.SlabCore.half_rows_of_energy G (fun x y => k 2 (x - y))
    hLpos (by norm_num : (0 : ℝ) < 1 / 2) (fun _ _ _ _ => kernel_nonnegative _ _) hGsize hE
  have hTcard : m / 4 ≤ (T.card : ℝ) := by
    have hHalf' : (G.card : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hHalf
    linarith only [hHalf', hGsize]
  have hT : T.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < m / 4).trans_le hTcard))
  let M := T.sup' hT (fun y => ∑ z ∈ T, k 2 (y - z))
  have hM : 0 < M := by
    obtain ⟨y, hy⟩ := hT
    exact (Finset.sum_pos (fun z _ => Real.rpow_pos_of_pos (by positivity) _) ⟨y, hy⟩).trans_le
      (Finset.le_sup' (fun y => ∑ z ∈ T, k 2 (y - z)) hy)
  have hM' : M ≤ 4 * L := by
    refine Finset.sup'_le hT _ fun y hy => ?_
    calc
      _ ≤ ∑ z ∈ G, k 2 (y - z) :=
        Finset.sum_le_sum_of_subset_of_nonneg hTG (fun _ _ _ => kernel_nonnegative _ _)
      _ ≤ 2 * L / (1 / 2) := hRows y hy
      _ = _ := by ring
  let scale := (2 : ℝ) ^ (2 - (d : ℝ))
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hCap : capacityCoefficient d L * m < Cap T := by
    calc
      capacityCoefficient d L * m < scale * (m / 4) / (4 * L) := by
        have hpos : 0 < capacityCoefficient d L * m := by unfold capacityCoefficient; positivity
        have he : scale * (m / 4) / (4 * L) = 2 * (capacityCoefficient d L * m) := by
          dsimp [scale, capacityCoefficient]
          ring
        linarith only [he, hpos]
      _ ≤ scale * (T.card : ℝ) / M :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTcard hScale.le) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hM hM')
      _ ≤ Cap T := lemCountCap d R mf T hT
  unfold Cap at hCap
  obtain ⟨_, ⟨μ, hμ, hP, rfl⟩, hMass⟩ := exists_lt_of_lt_csSup
    (by exact ⟨0, fun _ => 0, by simp, by simp, by simp⟩) hCap
  have hAtom (u : T) : μ u ≤ 1 := by
    have h := Finset.single_le_sum (f := fun v : T => WP2.k (u.val - v.val) * μ v)
      (fun v _ => mul_nonneg (kernel_nonnegative 2 _) (hμ v)) (Finset.mem_univ u)
    simpa [WP2.k, WP2.ModelChecks.rad_eq_norm] using h.trans (hP u.val)
  refine ⟨T, hTG, μ, hμ, fun z => ?_, hMass.le, ?_⟩
  · simpa only [mul_comm, WP2.k, k] using hP z
  · calc
      _ ≤ ∑ _ : T, (1 : ℝ) := Finset.sum_le_sum fun u _ => hAtom u
      _ = (T.card : ℝ) := by simp
      _ ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card (hTG.trans hGU)
      _ ≤ L * m := hU'

private theorem box_distance {o₁ o₂ u v : Site d} {r : ℝ} (hr : 1 ≤ r)
    (hc : (rad (o₁ - o₂) : ℝ) = r) (hu : u ∈ box o₁ ⌊r / 10⌋₊)
    (hv : v ∈ box o₂ ⌊r / 10⌋₊) :
    r / 2 ≤ (rad (u - v) : ℝ) ∧ 1 + (rad (u - v) : ℝ) ≤ 3 * r := by
  have hf : (⌊r / 10⌋₊ : ℝ) ≤ r / 10 := Nat.floor_le (by positivity)
  have hU : (rad (u - o₁) : ℝ) ≤ r / 10 := (Nat.cast_le.mpr hu).trans hf
  have hV : (rad (v - o₂) : ℝ) ≤ r / 10 := (Nat.cast_le.mpr hv).trans hf
  have hU' : (rad (o₁ - u) : ℝ) ≤ r / 10 := by rwa [rad_sub_rev o₁ u]
  have hV' : (rad (o₂ - v) : ℝ) ≤ r / 10 := by rwa [rad_sub_rev o₂ v]
  constructor
  · linarith only [hc, hU', hV, rad_triangle o₁ u o₂, rad_triangle u v o₂]
  · linarith only [hc, hr, hU, hV', rad_triangle u o₁ v, rad_triangle o₁ o₂ v]

private def separationFactor (d : ℕ) : ℝ := (2 : ℝ) ^ ((d : ℝ) - 2)

private theorem kernel_far (hd : (2 : ℝ) ≤ d) {r : ℝ} (hr : 0 < r) {x : Site d}
    (h : r / 2 ≤ (rad x : ℝ)) : k 2 x ≤ separationFactor d * r ^ (2 - (d : ℝ)) :=
  kernel_scale hd hr zero_lt_two (by linarith only [h] : r ≤ 2 * (1 + (rad x : ℝ)))

private abbrev pairMass (R : ℕ) (W : Set (Site d)) (G₁ G₂ : Finset (Site d)) : ℝ :=
  ∑ e ∈ ports R G₁ W, ∑ f ∈ ports R G₂ W, connectionProb R W e.2 f.2

private theorem weighted_sum_swap {ι κ ζ : Type*} [Fintype ι] [Fintype κ] (S : Finset ζ)
    (μ : ι → ℝ) (ν : κ → ℝ) (F : ι → ζ → ℝ) (G : κ → ζ → ℝ) (H : ζ → ℝ) :
    (∑ u : ι, ∑ v : κ, (μ u * ν v) * ∑ a ∈ S, F u a * (H a * G v a)) =
      ∑ a ∈ S, (∑ u : ι, μ u * F u a) * (∑ v : κ, ν v * G v a) * H a := by
  conv_lhs => simp only [Finset.mul_sum]
  have hInner (u : ι) :
      (∑ v : κ, ∑ a ∈ S, (μ u * ν v) * (F u a * (H a * G v a))) =
        ∑ a ∈ S, ∑ v : κ, (μ u * ν v) * (F u a * (H a * G v a)) := Finset.sum_comm
  simp_rw [hInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ u : ι, (μ u * F u a) * ((∑ v : κ, ν v * G v a) * H a) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    _ = (∑ u : ι, μ u * F u a) * ((∑ v : κ, ν v * G v a) * H a) := (Finset.sum_mul ..).symm
    _ = _ := by ring

private theorem full_symm (R : ℕ) (u v : Site d) :
    connectionProb R univ u v = connectionProb R univ v u := by
  exact congrArg (spreadLaw d R).real (Set.ext fun _ => ⟨connection_symm, connection_symm⟩)

private def bulkPotential (R : ℕ) {T : Finset (Site d)} (μ : T → ℝ) (z : Site d) : ℝ :=
  ∑ u : T, μ u * connectionProb R univ z u.val

private theorem bulkPotential_bound {T : Finset (Site d)} {μ : T → ℝ}
    (hμ : ∀ u, 0 ≤ μ u) {C M : ℝ}
    (hBulk : ∀ x y : Site d, connectionProb R univ x y ≤ C * k 2 (x - y))
    (hC : 0 ≤ C) (z : Site d) (hM : (∑ u : T, μ u * k 2 (z - u.val)) ≤ M) :
    bulkPotential R μ z ≤ C * M := by
  refine le_trans (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hBulk z u.val) (hμ u)) ?_
  exact (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring :
      (∑ u : T, μ u * (C * k 2 (z - u.val))) = C * ∑ u : T, μ u * k 2 (z - u.val)).le.trans
    (mul_le_mul_of_nonneg_left hM hC)

private theorem bulkPotential_far {T : Finset (Site d)} {μ : T → ℝ}
    {C M r : ℝ} (hμ : ∀ u, 0 ≤ μ u) (hC : 0 ≤ C)
    (hBulk : ∀ x y : Site d, connectionProb R univ x y ≤ C * k 2 (x - y))
    (hd : (2 : ℝ) ≤ d) (hr : 0 < r) (z : Site d) (hM : (∑ u : T, μ u) ≤ M)
    (hNear : ∀ u : T, r / 2 ≤ (rad (z - u.val) : ℝ)) :
    bulkPotential R μ z ≤ C * (M * (separationFactor d * r ^ (2 - (d : ℝ)))) := by
  apply bulkPotential_bound hμ hBulk hC
  refine (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (kernel_far hd hr (hNear u)) (hμ u)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hM (by unfold separationFactor; positivity)

/-- The first moment of the two contact counts, before truncation (2111–2138). -/
private theorem firstMoment (mf : MeanField d R) {L : ℝ} (hL : 1 ≤ L) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {η r m : ℝ} {o₁ o₂ : Site d} {U₁ U₂ G₁ G₂ : Finset (Site d)},
        η ≤ η₀ → 1 ≤ r → 2 * (R : ℝ) < r → (rad (o₁ - o₂) : ℝ) = r → 0 < m →
        (U₁ : Set (Site d)) ⊆ box o₁ ⌊r / 10⌋₊ → (U₂ : Set (Site d)) ⊆ box o₂ ⌊r / 10⌋₊ →
        softSetBounds G₁ U₁ L η m → softSetBounds G₂ U₂ L η m →
        c * m ^ 2 * r ^ (2 - (d : ℝ)) ≤ pairMass R (exterior U₁ U₂) G₁ G₂ := by
  obtain ⟨c, C, hc, hC, hLow, hHigh⟩ := bulk_bounds mf
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  let a := capacityCoefficient d L
  let lower := c * (3 : ℝ) ^ (2 - (d : ℝ)) * a ^ 2
  let loss := C ^ 2 * separationFactor d * L
  have ha : 0 < a := by unfold a capacityCoefficient; positivity
  have hlower : 0 < lower := by dsimp [lower]; positivity
  have hloss : 0 < loss := by unfold loss separationFactor; positivity
  refine ⟨min (1 / 4) (lower / (4 * loss)), lt_min (by norm_num) (by positivity),
    lower / (2 * C ^ 2), by positivity, ?_⟩
  intro η r m o₁ o₂ U₁ U₂ G₁ G₂ hη hr hR hcents hm hU₁ hU₂ hG₁ hG₂
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hsep (u : Site d) (hu : u ∈ U₁) (v : Site d) (hv : v ∈ U₂) :=
    box_distance hr hcents (hU₁ hu) (hU₂ hv)
  have hdis : Disjoint U₁ U₂ := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have := (hsep w hw w hw').1
    simp [WP2.ModelChecks.rad_eq_norm] at this
    linarith only [hr, this]
  have hnoEdge : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ spreadAdj R u v := by
    intro u hu v hv ha'
    have h : (rad (u - v) : ℝ) ≤ R := Nat.cast_le.mpr (rad_le_of_spreadAdj ha')
    linarith only [hR, h, (hsep u hu v hv).1]
  let A := earlyPart U₁ U₂ G₁ G₂
  let W := exterior U₁ U₂
  let E := ports R G₁ W
  let F := ports R G₂ W
  let scale := r ^ (2 - (d : ℝ))
  have hs : 0 < scale := Real.rpow_pos_of_pos hrpos _
  obtain ⟨T₁, hT₁, μ, hμ, hμP, hμLo, hμHi⟩ :=
    potential_weights mf hL (hη.trans (min_le_left ..)) hm hG₁
  obtain ⟨T₂, hT₂, ν, hν, hνP, hνLo, hνHi⟩ :=
    potential_weights mf hL (hη.trans (min_le_left ..)) hm hG₂
  let P₁ := bulkPotential R μ
  let P₂ := bulkPotential R ν
  have hp₁ (z : Site d) : 0 ≤ P₁ z := Finset.sum_nonneg fun u _ => mul_nonneg (hμ u) measureReal_nonneg
  have hp₂ (z : Site d) : 0 ≤ P₂ z := Finset.sum_nonneg fun u _ => mul_nonneg (hν u) measureReal_nonneg
  have hP₁ (z : Site d) : P₁ z ≤ C := by simpa only [mul_one] using bulkPotential_bound hμ hHigh hC.le z (hμP z)
  have hP₂ (z : Site d) : P₂ z ≤ C := by simpa only [mul_one] using bulkPotential_bound hν hHigh hC.le z (hνP z)
  have hF₁ (z : Site d) (hz : z ∈ U₂) : P₁ z ≤ C * (L * m * (separationFactor d * scale)) :=
    bulkPotential_far hμ hC.le hHigh hd hrpos z hμHi fun u => by
      rw [rad_sub_rev]
      exact (hsep _ (hG₁.1 (hT₁ u.property)) z hz).1
  have hF₂ (z : Site d) (hz : z ∈ U₁) : P₂ z ≤ C * (L * m * (separationFactor d * scale)) :=
    bulkPotential_far hν hC.le hHigh hd hrpos z hνHi fun v =>
      (hsep z hz _ (hG₂.1 (hT₂ v.property))).1
  let full := ∑ u : T₁, ∑ v : T₂, (μ u * ν v) * connectionProb R univ u.val v.val
  let lowPoint := c * (3 : ℝ) ^ (2 - (d : ℝ)) * scale
  have hlowPoint : 0 ≤ lowPoint := by dsimp [lowPoint]; positivity
  have hFull : lower * m ^ 2 * scale ≤ full := by
    have hPoint (u : T₁) (v : T₂) : lowPoint ≤ connectionProb R univ u.val v.val := by
      have hle := (hsep _ (hG₁.1 (hT₁ u.property)) _ (hG₂.1 (hT₂ v.property))).2
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle (sub_nonpos.mpr hd)
      rw [Real.mul_rpow (by norm_num) hrpos.le] at hpow
      simpa only [lowPoint, scale, mul_assoc] using
        (mul_le_mul_of_nonneg_left hpow hc.le).trans (hLow _ _)
    calc
      _ = (a * m * (a * m)) * lowPoint := by dsimp [lower, lowPoint]; ring
      _ ≤ ((∑ u : T₁, μ u) * (∑ v : T₂, ν v)) * lowPoint :=
        mul_le_mul_of_nonneg_right (mul_le_mul hμLo hνLo (by positivity)
          (Finset.sum_nonneg fun u _ => hμ u)) hlowPoint
      _ = ∑ u : T₁, ∑ v : T₂, (μ u * ν v) * lowPoint := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ full := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hPoint u v) (mul_nonneg (hμ u) (hν v))
  have hBound : full ≤ (∑ z ∈ A, P₁ z * P₂ z) +
      ∑ e ∈ E, ∑ f ∈ F, P₁ e.1 * P₂ f.1 * connectionProb R W e.2 f.2 := by
    have h₁ (u : T₁) (v : T₂) := connection_cost hG₁.1 hG₂.1 (hT₁ u.property) (hT₂ v.property) hdis hnoEdge
    have h₂ (u : T₁) (v : T₂) : connectionProb R univ u.val v.val ≤
        (∑ z ∈ A, connectionProb R univ z u.val * (1 * connectionProb R univ z v.val)) +
          ∑ p ∈ E ×ˢ F, connectionProb R univ p.1.1 u.val *
            (connectionProb R W p.1.2 p.2.2 * connectionProb R univ p.2.1 v.val) := by
      rw [Finset.sum_product E F (fun p => connectionProb R univ p.1.1 u.val *
        (connectionProb R W p.1.2 p.2.2 * connectionProb R univ p.2.1 v.val))]
      simp only [one_mul]
      simp_rw [full_symm R _ u.val]
      exact h₁ u v
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset T₁)) fun u _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset T₂)) fun v _ =>
        mul_le_mul_of_nonneg_left (h₂ u v) (mul_nonneg (hμ u) (hν v))
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    rw [weighted_sum_swap, weighted_sum_swap, Finset.sum_product E F (fun p =>
      ((∑ u : T₁, μ u * connectionProb R univ p.1.1 u.val) *
        ∑ v : T₂, ν v * connectionProb R univ p.2.1 v.val) * connectionProb R W p.1.2 p.2.2)] at hsum
    simpa only [mul_one, bulkPotential, P₁, P₂] using hsum
  have hEarly : (A.card : ℝ) ≤ 2 * η * m := by
    have h : (A.card : ℝ) ≤ ((U₁ \ G₁).card : ℝ) + ((U₂ \ G₂).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (U₁ \ G₁) (U₂ \ G₂)
    linarith only [h, hG₁.2.2.2.1, hG₂.2.2.2.1]
  have hBad : (∑ z ∈ A, P₁ z * P₂ z) ≤ (lower / 2) * m ^ 2 * scale := by
    calc
      _ ≤ ∑ z ∈ A, loss * m * scale := by
        apply Finset.sum_le_sum
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · have h := mul_le_mul (hP₁ z) (hF₂ z (Finset.mem_sdiff.mp hz).1) (hp₂ z) hC.le
          convert h using 1
          dsimp [loss]
          ring
        · have h := mul_le_mul (hF₁ z (Finset.mem_sdiff.mp hz).1) (hP₂ z) (hp₂ z)
            (by unfold separationFactor; positivity)
          convert h using 1
          dsimp [loss]
          ring
      _ = (A.card : ℝ) * (loss * m * scale) := by simp
      _ ≤ (2 * η * m) * (loss * m * scale) := mul_le_mul_of_nonneg_right hEarly (by positivity)
      _ = (2 * η * loss) * (m ^ 2 * scale) := by ring
      _ ≤ _ := by
        have hstep := (le_div_iff₀ (by positivity : 0 < 4 * loss)).mp (hη.trans (min_le_right ..))
        have hη' : 2 * η * loss ≤ lower / 2 := by linarith only [hstep]
        convert mul_le_mul_of_nonneg_right hη' (by positivity : 0 ≤ m ^ 2 * scale) using 1
        ring
  have hPorts : (∑ e ∈ E, ∑ f ∈ F, P₁ e.1 * P₂ f.1 * connectionProb R W e.2 f.2) ≤
      C ^ 2 * pairMass R W G₁ G₂ := by
    change _ ≤ C ^ 2 * (∑ e ∈ E, ∑ f ∈ F, connectionProb R W e.2 f.2)
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ =>
      mul_le_mul_of_nonneg_right (by
        simpa only [pow_two] using (mul_le_mul (hP₁ e.1) (hP₂ f.1) (hp₂ f.1) hC.le))
        measureReal_nonneg
  change (lower / (2 * C ^ 2)) * m ^ 2 * scale ≤ pairMass R W G₁ G₂
  have hmain := hFull.trans (hBound.trans (add_le_add hBad hPorts))
  rw [show (lower / (2 * C ^ 2)) * m ^ 2 * scale = (lower / 2 * m ^ 2 * scale) / C ^ 2 by ring]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hmain])

private def junctionKernel (x y z a : Site d) : ℝ :=
  k 2 (a - x) * (k 2 (a - y) * k 2 (a - z))

private theorem kernel_product_sum (hd : 6 < d) : ∃ K : ℝ, 0 < K ∧
    ∀ (x y : Site d) (S : Finset (Site d)),
      (∑ a ∈ S, k 2 (a - x) * k 2 (a - y)) ≤ K * k 4 (x - y) := by
  obtain ⟨K, hK, h⟩ := kernel_two_conv_finite hd
  refine ⟨K, hK, fun x y S => ?_⟩
  have h' := h (y - x) (S.image (fun a => a - x))
  rw [Finset.sum_image (by intro a _ b _ hab; exact sub_left_injective hab)] at h'
  simp only [sub_sub_sub_cancel_right, kernel_sub_comm 2 y, kernel_sub_comm 4 y x] at h'
  exact h'

private theorem junction_summable (hd : 6 < d) (x y z : Site d) :
    Summable (junctionKernel x y z) := by
  obtain ⟨K, _, hK⟩ := kernel_product_sum hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  refine summable_of_sum_le (c := K * k 4 (x - y))
    (fun a => mul_nonneg (kernel_nonnegative _ _) (mul_nonneg (kernel_nonnegative _ _) (kernel_nonnegative _ _)))
    (fun S => (Finset.sum_le_sum fun a _ => ?_).trans (hK x y S))
  have h : k 2 (a - z) ≤ 1 := by
    simpa only [k, Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
      (by norm_num : (0 : ℝ) < 1) (le_add_of_nonneg_right (Nat.cast_nonneg (rad (a - z))))
      (sub_nonpos.mpr hd')
  unfold junctionKernel
  calc
    _ ≤ (k 2 (a - x) * k 2 (a - y)) * 1 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (kernel_nonnegative _ _))
        (kernel_nonnegative _ _)
    _ = _ := mul_one _

/-- The three-point diagram on the spread-out graph (2146–2148). -/
private theorem triplet_bound {C : ℝ} (hC : 0 < C) (hd : 6 < d)
    (hBulk : ∀ u v : Site d, connectionProb R univ u v ≤ C * k 2 (u - v))
    (W : Set (Site d)) (x y z : Site d) :
    (spreadLaw d R).real (connectionEvent W x y ∩ connectionEvent W x z) ≤
      ∑' a, C ^ 3 * junctionKernel x y z a := by
  let μ := spreadLaw d R
  let f := fun a => C ^ 3 * junctionKernel x y z a
  have hf (a : Site d) : 0 ≤ f a := by
    exact mul_nonneg (pow_nonneg hC.le _) (mul_nonneg (kernel_nonnegative _ _)
      (mul_nonneg (kernel_nonnegative _ _) (kernel_nonnegative _ _)))
  have hsum : Summable f := (junction_summable hd x y z).mul_left _
  have hSub : connectionEvent W x y ∩ connectionEvent W x z ⊆ ⋃ a, throughJunction R x y z a := by
    rintro ω ⟨h₁, h₂⟩
    exact mem_iUnion.mpr (junction_cover h₁ h₂)
  have hDiag (a : Site d) : μ.real (throughJunction R x y z a) ≤ f a := by
    refine (connection_bk_three univ univ univ x a a y a z).trans ?_
    have hx : connectionProb R univ x a ≤ C * k 2 (a - x) := by
      rw [kernel_sub_comm 2 a x]; exact hBulk x a
    have hy := hBulk a y
    have hz := hBulk a z
    have h := mul_le_mul hx (mul_le_mul hy hz measureReal_nonneg
      (mul_nonneg hC.le (kernel_nonnegative _ _))) (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (mul_nonneg hC.le (kernel_nonnegative _ _))
    convert h using 1
    simp only [f, junctionKernel]
    ring
  have hle : μ (connectionEvent W x y ∩ connectionEvent W x z) ≤ ENNReal.ofReal (∑' a, f a) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hf hsum]
    refine ((measure_mono hSub).trans (measure_iUnion_le _)).trans (ENNReal.tsum_le_tsum fun a => ?_)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (throughJunction R x y z a))]
    exact ENNReal.ofReal_le_ofReal (hDiag a)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hf))

private def countingPotential (G : Finset (Site d)) (a : Site d) : ℝ :=
  ∑ u ∈ G, k 2 (a - u)

private theorem countingPotential_nonnegative (G : Finset (Site d)) (a : Site d) :
    0 ≤ countingPotential G a := Finset.sum_nonneg fun _ _ => kernel_nonnegative _ _

private def portPotential (R : ℕ) (G : Finset (Site d)) (W : Set (Site d)) (a : Site d) : ℝ :=
  ∑ e ∈ ports R G W, k 2 (a - e.2)

private theorem portPotential_nonnegative (R : ℕ) (G : Finset (Site d)) (W : Set (Site d))
    (a : Site d) : 0 ≤ portPotential R G W a := Finset.sum_nonneg fun _ _ => kernel_nonnegative _ _

private def rangeFactor (d R : ℕ) : ℝ :=
  ((finiteBox (0 : Site d) R).card : ℝ) * (1 + (R : ℝ)) ^ ((d : ℝ) - 2)

private theorem rangeFactor_pos (d R : ℕ) : 0 < rangeFactor d R := by
  have h : 0 ∈ finiteBox (0 : Site d) R := (mem_finiteBox ..).mpr (by
    simp [box, WP2.rad])
  exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h⟩)) (by positivity)

private theorem portPotential_bound (hd : (2 : ℝ) ≤ d) (G : Finset (Site d))
    (W : Set (Site d)) (a : Site d) :
    portPotential R G W a ≤ rangeFactor d R * countingPotential G a := by
  let A := (1 + (R : ℝ)) ^ ((d : ℝ) - 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hshift (e : Site d × Site d) (he : e ∈ ports R G W) : k 2 (a - e.2) ≤ A * k 2 (a - e.1) := by
    have ha := (mem_ports.mp he).2.2
    have hR : (rad (e.2 - e.1) : ℝ) ≤ R := by rw [rad_sub_rev]; exact_mod_cast rad_le_of_spreadAdj ha
    have htri := rad_triangle a e.2 e.1
    exact kernel_scale hd (by positivity) (by positivity) (by
      nlinarith only [hR, htri, mul_nonneg (Nat.cast_nonneg (α := ℝ) R)
        (Nat.cast_nonneg (α := ℝ) (rad (a - e.2)))])
  let B := finiteBox (0 : Site d) R
  calc
    _ ≤ ∑ e ∈ ports R G W, A * k 2 (a - e.1) := Finset.sum_le_sum hshift
    _ ≤ ∑ e ∈ contactCandidates R G, A * k 2 (a - e.1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
        mul_nonneg hA (kernel_nonnegative _ _))
    _ = ∑ e ∈ G ×ˢ B, A * k 2 (a - e.1) := by
      unfold contactCandidates
      rw [Finset.sum_image (by
        rintro ⟨u, v⟩ _ ⟨x, y⟩ _ he
        have hx : u = x := congrArg Prod.fst he
        subst x
        exact Prod.ext rfl (add_left_cancel (congrArg Prod.snd he)))]
      exact Finset.sum_congr rfl (fun ⟨_, _⟩ _ => rfl)
    _ = _ := by
      rw [Finset.sum_product G B (fun e => A * k 2 (a - e.1))]
      simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
      rfl

private abbrev tripleMass (R : ℕ) (W : Set (Site d)) (G₁ G₂ : Finset (Site d)) : ℝ :=
  ∑ e ∈ ports R G₁ W, ∑ f ∈ ports R G₁ W, ∑ g ∈ ports R G₂ W,
    (spreadLaw d R).real (connectionEvent W e.2 f.2 ∩ connectionEvent W e.2 g.2)

private theorem tripleMass_diagram (mf : MeanField d R) : ∃ K : ℝ, 0 < K ∧
    ∀ (W : Set (Site d)) (G₁ G₂ : Finset (Site d)) (B : ℝ),
      (∀ S : Finset (Site d), (∑ a ∈ S, (countingPotential G₁ a) ^ 2 * countingPotential G₂ a) ≤ B) →
      tripleMass R W G₁ G₂ ≤ K * B := by
  obtain ⟨c, C, hc, hC, _, hBulk⟩ := bulk_bounds mf
  let D := rangeFactor d R
  have hD : 0 < D := rangeFactor_pos d R
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := mf.dim_gt_six; omega)
  refine ⟨C ^ 3 * D ^ 3, by positivity, fun W G₁ G₂ B hB => ?_⟩
  let E := ports R G₁ W
  let F := ports R G₂ W
  let f := fun (e e' g : Site d × Site d) a => C ^ 3 * junctionKernel e.2 e'.2 g.2 a
  have hSummable (e e' g) : Summable (f e e' g) := (junction_summable mf.dim_gt_six _ _ _).mul_left _
  calc
    tripleMass R W G₁ G₂ ≤ ∑ e ∈ E, ∑ e' ∈ E, ∑ g ∈ F, ∑' a, f e e' g a :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => Finset.sum_le_sum fun g _ =>
        triplet_bound hC mf.dim_gt_six hBulk W e.2 e'.2 g.2
    _ = ∑' a, C ^ 3 * (portPotential R G₁ W a) ^ 2 * portPotential R G₂ W a := by
      simp_rw [← Summable.tsum_finsetSum (fun g (_ : g ∈ F) => hSummable _ _ g),
        ← Summable.tsum_finsetSum (fun e' (_ : e' ∈ E) => summable_sum (s := F) (fun g _ => hSummable _ e' g)),
        ← Summable.tsum_finsetSum (fun e (_ : e ∈ E) => summable_sum (s := E) (fun e' _ =>
          summable_sum (s := F) (fun g _ => hSummable e e' g)))]
      congr 1
      funext a
      let x (e : Site d × Site d) := k 2 (a - e.2)
      let X := ∑ e ∈ E, x e
      let Y := ∑ g ∈ F, x g
      change (∑ e ∈ E, ∑ e' ∈ E, ∑ g ∈ F, C ^ 3 * (x e * (x e' * x g))) = C ^ 3 * X ^ 2 * Y
      calc
        _ = ∑ e ∈ E, ∑ e' ∈ E, (C ^ 3 * x e * x e') * Y := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
          rw [show Y = ∑ g ∈ F, x g from rfl, Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => by ring
        _ = ∑ e ∈ E, (C ^ 3 * x e * X) * Y := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by
          simp only [← Finset.sum_mul]
          change (∑ e ∈ E, C ^ 3 * x e) * X * Y = _
          rw [← Finset.mul_sum]
          change C ^ 3 * X * X * Y = _
          ring
    _ ≤ C ^ 3 * D ^ 3 * B := by
      apply Real.tsum_le_of_sum_le
      · intro a
        exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (portPotential_nonnegative ..)
      · intro S
        calc
          _ ≤ ∑ a ∈ S, (C ^ 3 * D ^ 3) * ((countingPotential G₁ a) ^ 2 * countingPotential G₂ a) := by
            refine Finset.sum_le_sum fun a _ => ?_
            have h₁ := pow_le_pow_left₀ (portPotential_nonnegative R G₁ W a)
              (portPotential_bound hd G₁ W a (R := R)) 2
            have h₂ := portPotential_bound hd G₂ W a (R := R)
            have h := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hC.le 3)) h₂
              (portPotential_nonnegative R G₂ W a) (by positivity)
            convert h using 1
            ring
          _ = (C ^ 3 * D ^ 3) * ∑ a ∈ S, (countingPotential G₁ a) ^ 2 * countingPotential G₂ a :=
            (Finset.mul_sum ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hB S) (by positivity)

private def energyPower (d : ℕ) : ℝ := 2 / ((d : ℝ) - 2)

private theorem energy_four_le {G : Finset (Site d)} (hd : 6 < d) {L m : ℝ}
    (hm : 0 < m) (hCard : (G.card : ℝ) ≤ L * m) (hE : energy 2 G ≤ L * m) :
    energy 4 G ≤ (L + L ^ 2) * m * m ^ energyPower d := by
  let s := m ^ (1 / ((d : ℝ) - 2))
  have hs : 0 < s := Real.rpow_pos_of_pos hm _
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have hpoint (x : Site d) : k 4 x ≤ s ^ 2 * k 2 x + s ^ (4 - (d : ℝ)) := by
    let t : ℝ := 1 + (rad x : ℝ)
    have ht : 0 < t := by dsimp [t]; positivity
    rcases le_total t s with h | h
    · have hEq : k 4 x = t ^ 2 * k 2 x := by
        change t ^ (4 - (d : ℝ)) = t ^ (2 : ℕ) * t ^ (2 - (d : ℝ))
        rw [← Real.rpow_two, ← Real.rpow_add ht]
        congr 1
        ring
      rw [hEq]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h 2) (kernel_nonnegative _ _)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_nonpos hs h (by linarith : 4 - (d : ℝ) ≤ 0)).trans
        (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (kernel_nonnegative _ _)))
  have hS₂ : s ^ (2 : ℕ) = m ^ energyPower d := by
    rw [← Real.rpow_two, show (s : ℝ) = m ^ (1 / ((d : ℝ) - 2)) from rfl, ← Real.rpow_mul hm.le]
    congr 1
    unfold energyPower
    ring
  have hS₄ : s ^ (4 - (d : ℝ)) = m ^ (energyPower d - 1) := by
    dsimp [s, energyPower]
    rw [← Real.rpow_mul hm.le]
    congr 1
    field_simp [show (d : ℝ) - 2 ≠ 0 by linarith]
    ring
  calc
    energy 4 G ≤ ∑ u ∈ G, ∑ v ∈ G, (s ^ 2 * k 2 (u - v) + s ^ (4 - (d : ℝ))) := by
      unfold energy
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpoint (u - v)
    _ = s ^ 2 * energy 2 G + (G.card : ℝ) ^ 2 * s ^ (4 - (d : ℝ)) := by
      simp only [energy, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ s ^ 2 * (L * m) + (L * m) ^ 2 * s ^ (4 - (d : ℝ)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hCard 2) (by positivity))
    _ = _ := by
      rw [hS₂, hS₄]
      have hM : m * m ^ (energyPower d - 1) = m ^ energyPower d := by
        nth_rw 1 [← Real.rpow_one m]
        rw [← Real.rpow_add hm]
        congr 1
        ring
      calc
        _ = m ^ energyPower d * (L * m) + L ^ 2 * m * (m * m ^ (energyPower d - 1)) := by ring
        _ = _ := by rw [hM]; ring

private theorem countingPotential_square {K : ℝ} (hK : ∀ (x y : Site d) (S : Finset (Site d)),
      (∑ a ∈ S, k 2 (a - x) * k 2 (a - y)) ≤ K * k 4 (x - y))
    (G S : Finset (Site d)) : (∑ a ∈ S, (countingPotential G a) ^ 2) ≤ K * energy 4 G := by
  calc
    _ = ∑ u ∈ G, ∑ v ∈ G, ∑ a ∈ S, k 2 (a - u) * k 2 (a - v) := by
      simp only [countingPotential, pow_two]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ u ∈ G, ∑ v ∈ G, K * k 4 (u - v) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hK u v S
    _ = _ := by simp only [energy, Finset.mul_sum]

private def farFactor (d : ℕ) : ℝ := (5 : ℝ) ^ ((d : ℝ) - 2)

private theorem countingPotential_far (hd : (2 : ℝ) ≤ d) {r M : ℝ} (hr : 0 < r)
    (G : Finset (Site d)) (a : Site d) (hM : (G.card : ℝ) ≤ M)
    (hFar : ∀ u ∈ G, r / 5 ≤ (rad (a - u) : ℝ)) :
    countingPotential G a ≤ farFactor d * M * r ^ (2 - (d : ℝ)) := by
  calc
    _ ≤ ∑ _u ∈ G, farFactor d * r ^ (2 - (d : ℝ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      exact kernel_scale hd hr (by norm_num) (by linarith only [hFar u hu])
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h : 0 ≤ farFactor d * r ^ (2 - (d : ℝ)) := by unfold farFactor; positivity
      calc
        _ ≤ M * (farFactor d * r ^ (2 - (d : ℝ))) := mul_le_mul_of_nonneg_right hM h
        _ = _ := by ring

/-- The two regions of the junction sum use the energy and the local row bound, respectively. -/
private theorem mixedPotential_bound (hd : 6 < d) {L : ℝ} (hL : 1 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ} {m : ℝ} {o₁ o₂ : Site d} {G₁ G₂ : Finset (Site d)},
      1 ≤ n → rad (o₁ - o₂) = n → 0 < m →
      let r := (n : ℝ)
      (G₁ : Set (Site d)) ⊆ box o₁ ⌊r / 10⌋₊ → (G₂ : Set (Site d)) ⊆ box o₂ ⌊r / 10⌋₊ →
      (G₁.card : ℝ) ≤ L * m → (G₂.card : ℝ) ≤ L * m → energy 2 G₁ ≤ L * m →
      ∀ S : Finset (Site d),
        (∑ a ∈ S, (countingPotential G₁ a) ^ 2 * countingPotential G₂ a) ≤
          D * m ^ 2 * r ^ (2 - (d : ℝ)) * (m ^ energyPower d + m * r ^ (4 - (d : ℝ))) := by
  obtain ⟨K, hK, hConv⟩ := kernel_product_sum hd
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hLpos := zero_lt_one.trans_le hL
  let A := farFactor d * L
  have hA : 0 < A := by unfold A farFactor; positivity
  have hShell : 0 ≤ shellCount d := by unfold shellCount; positivity
  let D₁ := A * K * (L + L ^ 2)
  let D₂ := A ^ 2 * (shellCount d * L)
  have hD₁ : 0 < D₁ := by dsimp [D₁]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp [D₂]; positivity
  refine ⟨D₁ + D₂, add_pos_of_pos_of_nonneg hD₁ hD₂, ?_⟩
  intro n m o₁ o₂ G₁ G₂ hn hc hm r hG₁ hG₂ hCard₁ hCard₂ hEnergy S
  have hr : 0 < r := Nat.cast_pos.mpr (by omega)
  have hc' : (rad (o₁ - o₂) : ℝ) = r := by change (rad (o₁ - o₂) : ℝ) = (n : ℝ); rw [hc]
  have hRev (u v : Site d) : (rad (u - v) : ℝ) = (rad (v - u) : ℝ) := by rw [rad_sub_rev u v]
  have hbox {o u : Site d} (hu : u ∈ box o ⌊r / 10⌋₊) : (rad (u - o) : ℝ) ≤ r / 10 :=
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))
  let P₁ := countingPotential G₁
  let P₂ := countingPotential G₂
  let scale := r ^ (2 - (d : ℝ))
  have hscale : 0 < scale := Real.rpow_pos_of_pos hr _
  let near (a : Site d) := (rad (a - o₂) : ℝ) < r / 3
  let S₁ := S.filter fun a => ¬ near a
  let S₂ := S.filter near
  have hFar (a : Site d) (ha : ¬ near a) : P₂ a ≤ A * m * scale := by
    have h := countingPotential_far hd₂ hr G₂ a hCard₂ (fun u hu => by
      have hdist : r / 3 ≤ (rad (a - o₂) : ℝ) := le_of_not_gt ha
      linarith only [hdist, hbox (hG₂ hu), rad_triangle a u o₂, hr])
    simpa only [A, scale, mul_assoc] using h
  have hNear (a : Site d) (ha : near a) : P₁ a ≤ A * m * scale := by
    have h := countingPotential_far hd₂ hr G₁ a hCard₁ (fun u hu => by
      have hdist : (rad (a - o₂) : ℝ) < r / 3 := ha
      linarith only [hdist, hbox (hG₁ hu), hRev o₁ u, rad_triangle o₁ u o₂,
        rad_triangle u a o₂, hRev u a, hc', hr])
    simpa only [A, scale, mul_assoc] using h
  have hLocal : ∑ a ∈ S₂, P₂ a ≤ shellCount d * L * m * r ^ (2 : ℕ) := by
    change ∑ a ∈ S₂, ∑ u ∈ G₂, k 2 (a - u) ≤ _
    rw [Finset.sum_comm]
    have hRow (u : Site d) (hu : u ∈ G₂) : ∑ a ∈ S₂, k 2 (a - u) ≤ shellCount d * r ^ (2 : ℕ) := by
      have hin (a : Site d) (ha : a ∈ S₂) : rad (u - a) < n := by
        have hdist : (rad (a - o₂) : ℝ) < r / 3 := (Finset.mem_filter.mp ha).2
        have h : (rad (u - a) : ℝ) < r := by
          linarith only [hdist, hbox (hG₂ hu), rad_triangle u o₂ a, hRev o₂ a, hr]
        exact Nat.cast_lt.mp h
      have h := WP2.lattice_kernel_row_mass (show 1 ≤ d by omega) u S₂ n hin
      rw [show (∑ a ∈ S₂, k 2 (a - u)) = ∑ a ∈ S₂, WP2.k (u - a) by
        exact Finset.sum_congr rfl fun a _ => by rw [kernel_sub_comm 2 a u]; simp only [WP2.k, k]]
      simpa only [shellCount, Nat.cast_mul, Nat.cast_ofNat] using h
    calc
      _ ≤ ∑ _u ∈ G₂, shellCount d * r ^ (2 : ℕ) := Finset.sum_le_sum hRow
      _ = (G₂.card : ℝ) * (shellCount d * r ^ (2 : ℕ)) := by simp
      _ ≤ (L * m) * (shellCount d * r ^ (2 : ℕ)) := mul_le_mul_of_nonneg_right hCard₂ (by positivity)
      _ = _ := by ring
  have h₁ : ∑ a ∈ S₁, (P₁ a) ^ 2 * P₂ a ≤ D₁ * m ^ 2 * scale * m ^ energyPower d := by
    calc
      _ ≤ ∑ a ∈ S₁, (A * m * scale) * (P₁ a) ^ 2 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [mul_comm ((P₁ a) ^ 2)]
        exact mul_le_mul_of_nonneg_right (hFar a (Finset.mem_filter.mp ha).2) (sq_nonneg _)
      _ = (A * m * scale) * ∑ a ∈ S₁, (P₁ a) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (A * m * scale) * (K * ((L + L ^ 2) * m * m ^ energyPower d)) :=
        mul_le_mul_of_nonneg_left ((countingPotential_square hConv G₁ S₁).trans
          (mul_le_mul_of_nonneg_left (energy_four_le hd hm hCard₁ hEnergy) hK.le)) (by positivity)
      _ = _ := by dsimp [D₁]; ring
  have hScale : scale * r ^ (2 : ℕ) = r ^ (4 - (d : ℝ)) := by
    dsimp [scale]
    rw [← Real.rpow_two, ← Real.rpow_add hr]
    congr 1
    ring
  have h₂ : ∑ a ∈ S₂, (P₁ a) ^ 2 * P₂ a ≤ D₂ * m ^ 2 * scale * (m * r ^ (4 - (d : ℝ))) := by
    calc
      _ ≤ ∑ a ∈ S₂, (A * m * scale) ^ 2 * P₂ a := by
        exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (countingPotential_nonnegative ..) (hNear a (Finset.mem_filter.mp ha).2) 2)
          (countingPotential_nonnegative ..)
      _ = (A * m * scale) ^ 2 * ∑ a ∈ S₂, P₂ a := (Finset.mul_sum ..).symm
      _ ≤ (A * m * scale) ^ 2 * (shellCount d * L * m * r ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hLocal (sq_nonneg _)
      _ = D₂ * m ^ 2 * scale * (m * (scale * r ^ (2 : ℕ))) := by dsimp [D₂]; ring
      _ = _ := by rw [hScale]
  have hSum := Finset.sum_filter_add_sum_filter_not S near (fun a => (P₁ a) ^ 2 * P₂ a)
  change _ ≤ (D₁ + D₂) * m ^ 2 * scale * (m ^ energyPower d + m * r ^ (4 - (d : ℝ)))
  rw [← hSum]
  refine (add_le_add h₂ h₁).trans ?_
  have h₃ : 0 ≤ D₁ * m ^ 2 * scale * (m * r ^ (4 - (d : ℝ))) := by positivity
  have h₄ : 0 ≤ D₂ * m ^ 2 * scale * m ^ energyPower d := by positivity
  linarith only [h₃, h₄]

private abbrev Clusters (ω : SpreadWgt d R) (W : Set (Site d)) :=
  ↥(Set.range fun x : W => exteriorCriticalCluster ω W x.val)

private def clusterOf (ω : SpreadWgt d R) (W : Set (Site d)) (x : W) : Clusters ω W :=
  ⟨exteriorCriticalCluster ω W x.val, ⟨x, rfl⟩⟩

private theorem cluster_subset {ω : SpreadWgt d R} {W : Set (Site d)} (K : Clusters ω W) :
    K.val ⊆ W := by
  obtain ⟨x, hx⟩ := K.property
  rw [← hx]
  exact fun _ h => h.2.1

private theorem clusterOf_eq_iff {ω : SpreadWgt d R} {W : Set (Site d)}
    (x : W) (K : Clusters ω W) : clusterOf ω W x = K ↔ x.val ∈ K.val := by
  obtain ⟨y, hy⟩ := K.property
  change exteriorCriticalCluster ω W y.val = K.val at hy
  constructor
  · intro h
    rw [← h]
    exact ⟨x.property, x.property, .refl⟩
  · intro h
    have h₀ : ω ∈ connectionEvent W y.val x.val := by
      change x.val ∈ exteriorCriticalCluster ω W y.val
      rwa [hy]
    apply Subtype.ext
    rw [← hy]
    exact Set.ext fun _ => ⟨connection_trans h₀, connection_trans (connection_symm h₀)⟩

private abbrev Port (R : ℕ) (G : Finset (Site d)) (W : Set (Site d)) := ↥(ports R G W)

private def portSite {G : Finset (Site d)} {W : Set (Site d)} (e : Port R G W) : W :=
  ⟨e.val.2, (mem_ports.mp e.property).2.1⟩

private def clusterCount (R : ℕ) (G : Finset (Site d)) (W K : Set (Site d)) : ℕ :=
  ((ports R G W).filter fun e => e.2 ∈ K).card

private theorem clusterCount_eq {G : Finset (Site d)} {W K : Set (Site d)} (hK : K ⊆ W) :
    clusterCount R G W K = {e : Site d × Site d | e.1 ∈ G ∧ e.2 ∈ K ∧ spreadAdj R e.1 e.2}.ncard := by
  have h : (((ports R G W).filter fun e => e.2 ∈ K) : Set (Site d × Site d)) =
      {e | e.1 ∈ G ∧ e.2 ∈ K ∧ spreadAdj R e.1 e.2} := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_filter, mem_ports, mem_ofPred_eq]
    exact ⟨fun ⟨⟨hg, _, ha⟩, hk⟩ => ⟨hg, hk, ha⟩, fun ⟨hg, hk, ha⟩ => ⟨⟨hg, hK hk, ha⟩, hk⟩⟩
  rw [← h, Set.ncard_coe_finset]
  rfl

private def countAt (R : ℕ) (G : Finset (Site d)) (W : Set (Site d)) (x : Site d)
    (ω : SpreadWgt d R) : ℕ := clusterCount R G W (exteriorCriticalCluster ω W x)

private theorem countAt_eq_sum (G : Finset (Site d)) (W : Set (Site d)) (x : Site d)
    (ω : SpreadWgt d R) : countAt R G W x ω =
      ∑ e ∈ ports R G W, if ω ∈ connectionEvent W x e.2 then 1 else 0 := by
  simp only [countAt, clusterCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

private theorem measurable_countAt (G : Finset (Site d)) (W : Set (Site d)) (x : Site d) :
    Measurable (countAt R G W x) := by
  change Measurable (fun ω => countAt R G W x ω)
  simp_rw [countAt_eq_sum]
  exact Finset.measurable_fun_sum _ fun e _ =>
    measurable_const.ite (measurable_connectionEvent W x e.2) measurable_const

private def markPerContact (q : ℝ) (n : ℕ) : ℝ := (1 - (1 - q) ^ n) / (n : ℝ)

private theorem card_mul_markPerContact (q : ℝ) (n : ℕ) :
    (n : ℝ) * markPerContact q n = 1 - (1 - q) ^ n := by
  cases n with
  | zero => simp [markPerContact]
  | succ n => rw [markPerContact, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

private def pairObservable (R : ℕ) (W : Set (Site d)) (G₁ G₂ : Finset (Site d))
    (f : ℕ → ℕ → ℝ) (ω : SpreadWgt d R) : ℝ :=
  ∑ e : Port R G₁ W, ∑ g : Port R G₂ W, (connectionEvent W e.val.2 g.val.2).indicator
    (fun ω => f (countAt R G₁ W e.val.2 ω) (countAt R G₂ W g.val.2 ω)) ω

private theorem card_cluster_ports {G : Finset (Site d)} {W K : Set (Site d)} :
    (Finset.univ.filter (fun e : Port R G W => e.val.2 ∈ K)).card = clusterCount R G W K := by
  simp only [clusterCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_coe_sort (ports R G W) (fun e => if e.2 ∈ K then 1 else 0)

/-- Only the finitely many clusters incident to both port sets occur in the sum. -/
private theorem shared_eq_pairs (W : Set (Site d)) (G₁ G₂ : Finset (Site d)) (q : ℝ)
    (ω : SpreadWgt d R) : sharedMarkedContactWeight ω W G₁ G₂ q =
      pairObservable R W G₁ G₂ (fun n l => markPerContact q n * markPerContact q l) ω := by
  let P : Finset (Port R G₁ W × Port R G₂ W) :=
    Finset.univ.filter fun p => ω ∈ connectionEvent W p.1.val.2 p.2.val.2
  let cl (p : Port R G₁ W × Port R G₂ W) := clusterOf ω W (portSite p.1)
  let Q := P.image cl
  let N₁ (K : Clusters ω W) := clusterCount R G₁ W K.val
  let N₂ (K : Clusters ω W) := clusterCount R G₂ W K.val
  let score (p : Port R G₁ W × Port R G₂ W) :=
    markPerContact q (countAt R G₁ W p.1.val.2 ω) * markPerContact q (countAt R G₂ W p.2.val.2 ω)
  let weight (K : Clusters ω W) := markedContactWeight R G₁ K.val q * markedContactWeight R G₂ K.val q
  have hWeight (K : Clusters ω W) : weight K =
      ((N₁ K * N₂ K : ℕ) : ℝ) * (markPerContact q (N₁ K) * markPerContact q (N₂ K)) := by
    simp only [weight, Nat.cast_mul]
    have hN₁ : markedContactWeight R G₁ K.val q = 1 - (1 - q) ^ N₁ K := by
      unfold markedContactWeight N₁
      rw [clusterCount_eq (cluster_subset K)]
    have hN₂ : markedContactWeight R G₂ K.val q = 1 - (1 - q) ^ N₂ K := by
      unfold markedContactWeight N₂
      rw [clusterCount_eq (cluster_subset K)]
    rw [hN₁, hN₂, ← card_mul_markPerContact q (N₁ K), ← card_mul_markPerContact q (N₂ K)]
    ring
  have hFiber (K : Clusters ω W) :
      P.filter (fun p => cl p = K) =
        (Finset.univ.filter (fun e : Port R G₁ W => e.val.2 ∈ K.val)) ×ˢ
          (Finset.univ.filter (fun g : Port R G₂ W => g.val.2 ∈ K.val)) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    have hc := clusterOf_eq_iff (ω := ω) (portSite p.1) K
    refine ⟨fun ⟨hp, h⟩ => ?_, fun ⟨he, hg⟩ => ?_⟩
    · have he : p.1.val.2 ∈ K.val := hc.mp h
      rw [← h]
      exact ⟨⟨hp.1, hp.1, .refl⟩, hp⟩
    · have heq : cl p = K := hc.mpr he
      have hg' : p.2.val.2 ∈ (cl p).val := by rw [heq]; exact hg
      exact ⟨hg', heq⟩
  have hCard (K : Clusters ω W) : (P.filter fun p => cl p = K).card = N₁ K * N₂ K := by
    rw [hFiber, Finset.card_product, card_cluster_ports, card_cluster_ports]
  have hScore {p : Port R G₁ W × Port R G₂ W} {K : Clusters ω W}
      (hp : p ∈ P.filter fun p => cl p = K) :
      score p = markPerContact q (N₁ K) * markPerContact q (N₂ K) := by
    have hm := Finset.mem_product.mp (hFiber K ▸ hp)
    have h₁ := (clusterOf_eq_iff (ω := ω) (portSite p.1) K).mpr (Finset.mem_filter.mp hm.1).2
    have h₂ := (clusterOf_eq_iff (ω := ω) (portSite p.2) K).mpr (Finset.mem_filter.mp hm.2).2
    change markPerContact q (clusterCount R G₁ W (clusterOf ω W (portSite p.1)).val) *
      markPerContact q (clusterCount R G₂ W (clusterOf ω W (portSite p.2)).val) = _
    rw [h₁, h₂]
  have hSupport (K : Clusters ω W) (hK : K ∉ Q) : weight K = 0 := by
    have hEmpty : P.filter (fun p => cl p = K) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp', heq⟩ := Finset.mem_filter.mp hp
      exact hK (heq ▸ Finset.mem_image_of_mem cl hp')
    rw [hWeight K, ← hCard K, hEmpty]
    simp
  change (∑' K : Clusters ω W, weight K) = _
  calc
    _ = ∑ K ∈ Q, weight K := tsum_eq_sum hSupport
    _ = ∑ K ∈ Q, ∑ p ∈ P.filter (fun p => cl p = K), score p := by
      refine Finset.sum_congr rfl fun K _ => ?_
      calc
        _ = ((P.filter fun p => cl p = K).card : ℝ) *
            (markPerContact q (N₁ K) * markPerContact q (N₂ K)) := by rw [hCard, hWeight]
        _ = ∑ _p ∈ P.filter (fun p => cl p = K),
            markPerContact q (N₁ K) * markPerContact q (N₂ K) := by simp
        _ = _ := Finset.sum_congr rfl fun _ hp => (hScore hp).symm
    _ = ∑ p ∈ P, score p := Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem cl hp) _
    _ = _ := by
      simp only [P, Finset.sum_filter, Fintype.sum_prod_type, pairObservable, indicator, score]

private theorem integrable_portTerm (W : Set (Site d)) (G₁ G₂ : Finset (Site d))
    (f : ℕ → ℕ → ℝ) (x y : Site d) :
    Integrable ((connectionEvent W x y).indicator fun ω =>
      f (countAt R G₁ W x ω) (countAt R G₂ W y ω)) (spreadLaw d R) := by
  let M₁ := Finset.Iic (ports R G₁ W).card
  let M₂ := Finset.Iic (ports R G₂ W).card
  let B := ∑ n ∈ M₁, ∑ l ∈ M₂, |f n l|
  have hm := (measurable_of_countable (fun p : ℕ × ℕ => f p.1 p.2)).comp
    ((measurable_countAt (R := R) G₁ W x).prodMk (measurable_countAt (R := R) G₂ W y))
  apply Integrable.indicator _ (measurable_connectionEvent W x y)
  refine (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  let n := countAt R G₁ W x ω
  let l := countAt R G₂ W y ω
  have hn : n ∈ M₁ := Finset.mem_Iic.mpr (Finset.card_filter_le ..)
  have hl : l ∈ M₂ := Finset.mem_Iic.mpr (Finset.card_filter_le ..)
  change ‖f n l‖ ≤ B
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun l => |f n l|) (fun l _ => abs_nonneg _) hl).trans
    (Finset.single_le_sum (f := fun n => ∑ l ∈ M₂, |f n l|)
      (fun n _ => Finset.sum_nonneg fun l _ => abs_nonneg _) hn)

private theorem integral_pairObservable (W : Set (Site d)) (G₁ G₂ : Finset (Site d))
    (f : ℕ → ℕ → ℝ) :
    (∫ ω, pairObservable R W G₁ G₂ f ω ∂spreadLaw d R) =
      ∑ e : Port R G₁ W, ∑ g : Port R G₂ W,
        ∫ ω, (connectionEvent W e.val.2 g.val.2).indicator (fun ω =>
          f (countAt R G₁ W e.val.2 ω) (countAt R G₂ W g.val.2 ω)) ω ∂spreadLaw d R := by
  unfold pairObservable
  rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun g _ => integrable_portTerm ..)]
  exact Finset.sum_congr rfl fun e _ => integral_finsetSum _ (fun g _ => integrable_portTerm ..)

private theorem integrable_pairObservable (W : Set (Site d)) (G₁ G₂ : Finset (Site d))
    (f : ℕ → ℕ → ℝ) : Integrable (pairObservable R W G₁ G₂ f) (spreadLaw d R) :=
  integrable_finsetSum _ fun _e _ => integrable_finsetSum _ fun _g _ => integrable_portTerm ..

private theorem integral_observable_one (W : Set (Site d)) (G₁ G₂ : Finset (Site d)) :
    (∫ ω, pairObservable R W G₁ G₂ (fun _ _ => 1) ω ∂spreadLaw d R) = pairMass R W G₁ G₂ := by
  rw [integral_pairObservable]
  simp_rw [integral_indicator_const _ (measurable_connectionEvent ..), smul_eq_mul, mul_one]
  rw [Finset.sum_coe_sort (ports R G₁ W) (fun e => ∑ g : Port R G₂ W, connectionProb R W e.2 g.val.2)]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_coe_sort (ports R G₂ W)
    (fun g => connectionProb R W e.2 g.2)

private theorem integral_observable_left (W : Set (Site d)) (G₁ G₂ : Finset (Site d)) :
    (∫ ω, pairObservable R W G₁ G₂ (fun n _ => (n : ℝ)) ω ∂spreadLaw d R) = tripleMass R W G₁ G₂ := by
  rw [integral_pairObservable]
  have h (x y : Site d) :
      (∫ ω, (connectionEvent W x y).indicator (fun ω => (countAt R G₁ W x ω : ℝ)) ω ∂spreadLaw d R) =
        ∑ f ∈ ports R G₁ W, (spreadLaw d R).real (connectionEvent W x f.2 ∩ connectionEvent W x y) := by
    have heq (ω : SpreadWgt d R) :
        (connectionEvent W x y).indicator (fun ω => (countAt R G₁ W x ω : ℝ)) ω =
          ∑ f ∈ ports R G₁ W, (connectionEvent W x f.2 ∩ connectionEvent W x y).indicator
            (fun _ => (1 : ℝ)) ω := by
      by_cases hω : ω ∈ connectionEvent W x y <;> simp [indicator, hω, countAt_eq_sum]
    simp_rw [heq]
    rw [integral_finsetSum _ fun f _ => (integrable_const _).indicator
      ((measurable_connectionEvent W x f.2).inter (measurable_connectionEvent W x y))]
    exact Finset.sum_congr rfl fun f _ => by
      rw [integral_indicator_const _ ((measurable_connectionEvent W x f.2).inter
        (measurable_connectionEvent W x y)), smul_eq_mul, mul_one]
  simp_rw [h]
  rw [Finset.sum_coe_sort (ports R G₁ W) (fun e => ∑ g : Port R G₂ W,
    ∑ f ∈ ports R G₁ W, (spreadLaw d R).real (connectionEvent W e.2 f.2 ∩ connectionEvent W e.2 g.val.2))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_coe_sort (ports R G₂ W)
    (fun g => (spreadLaw d R).real (connectionEvent W e.2 f.2 ∩ connectionEvent W e.2 g.2))

private theorem observable_flip (W : Set (Site d)) (G₁ G₂ : Finset (Site d))
    (f : ℕ → ℕ → ℝ) (ω : SpreadWgt d R) :
    pairObservable R W G₁ G₂ f ω = pairObservable R W G₂ G₁ (fun n l => f l n) ω := by
  unfold pairObservable
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => ?_
  have h : connectionEvent (R := R) W e.val.2 g.val.2 = connectionEvent W g.val.2 e.val.2 :=
    Set.ext fun _ => ⟨connection_symm, connection_symm⟩
  rw [h]

private theorem integral_observable_right (W : Set (Site d)) (G₁ G₂ : Finset (Site d)) :
    (∫ ω, pairObservable R W G₁ G₂ (fun _ l => (l : ℝ)) ω ∂spreadLaw d R) = tripleMass R W G₂ G₁ := by
  simp_rw [observable_flip (R := R) W G₁ G₂ (fun _ l => (l : ℝ))]
  exact integral_observable_left W G₂ G₁

private theorem port_count_positive (G : Finset (Site d)) (W : Set (Site d)) (e : Port R G W)
    (ω : SpreadWgt d R) : 0 < countAt R G W e.val.2 ω := by
  apply Finset.card_pos.mpr
  have he := (mem_ports.mp e.property).2.1
  refine ⟨e.val, Finset.mem_filter.mpr ⟨e.property, he, he, .refl⟩⟩

private theorem markPerContact_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    0 ≤ markPerContact q n := by
  apply div_nonneg _ (Nat.cast_nonneg n)
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq') (sub_le_self _ hq))

private theorem markPerContact_lower {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a * b ≤ 1) {n : ℕ} (hn : 0 < n) (h : b * (n : ℝ) ≤ 1) :
    a * b / (1 + a) ≤ markPerContact (a * b) n := by
  let q := a * b
  have hq : 0 ≤ q := mul_nonneg ha.le hb
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hInv : 1 - q ≤ (1 + q)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + q)).mpr
    nlinarith only [sq_nonneg q]
  have hPow : (1 - q) ^ n ≤ (1 + (n : ℝ) * q)⁻¹ := by
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hab) hInv n
    rw [inv_pow] at hp
    exact hp.trans (inv_anti₀ (by positivity)
      (one_add_mul_le_pow (by linarith only [hq] : -2 ≤ q) n))
  have hnq : (n : ℝ) * q ≤ a := by
    calc
      _ = a * (b * (n : ℝ)) := by dsimp [q]; ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left h ha.le
      _ = _ := mul_one _
  change q / (1 + a) ≤ (1 - (1 - q) ^ n) / (n : ℝ)
  apply (le_div_iff₀ hn').mpr
  calc
    _ = ((n : ℝ) * q) / (1 + a) := by ring
    _ ≤ ((n : ℝ) * q) / (1 + (n : ℝ) * q) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hnq])
    _ = 1 - (1 + (n : ℝ) * q)⁻¹ := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hPow _

/-- The marked mean is bounded below by the first moment minus the large-count loss (2171–2183). -/
private theorem marked_integral_ge (W : Set (Site d)) (G₁ G₂ : Finset (Site d))
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a * b ≤ 1) :
    ((a / (1 + a)) ^ 2 * b ^ 2) *
      (pairMass R W G₁ G₂ - b * (tripleMass R W G₁ G₂ + tripleMass R W G₂ G₁)) ≤
      ∫ ω, sharedMarkedContactWeight ω W G₁ G₂ (a * b) ∂spreadLaw d R := by
  let q := a * b
  let K := (a / (1 + a)) ^ 2 * b ^ 2
  let f := fun n l : ℕ => K * (1 - b * ((n : ℝ) + (l : ℝ)))
  let g := fun n l : ℕ => markPerContact q n * markPerContact q l
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmark (n l : ℕ) (hn : 0 < n) (hl : 0 < l) : f n l ≤ g n l := by
    have hnp : 0 ≤ markPerContact q n := markPerContact_nonneg (mul_nonneg ha.le hb) hab _
    have hlp : 0 ≤ markPerContact q l := markPerContact_nonneg (mul_nonneg ha.le hb) hab _
    by_cases h : 1 ≤ b * ((n : ℝ) + (l : ℝ))
    · exact (mul_nonpos_of_nonneg_of_nonpos hK (sub_nonpos.mpr h)).trans (mul_nonneg hnp hlp)
    · have hn' : b * (n : ℝ) ≤ 1 := by
        linarith only [lt_of_not_ge h, mul_nonneg hb (Nat.cast_nonneg (α := ℝ) l)]
      have hl' : b * (l : ℝ) ≤ 1 := by
        linarith only [lt_of_not_ge h, mul_nonneg hb (Nat.cast_nonneg (α := ℝ) n)]
      have hLower := mul_le_mul (markPerContact_lower ha hb hab hn hn')
        (markPerContact_lower ha hb hab hl hl') (by positivity) hnp
      have hEq : K = (q / (1 + a)) * (q / (1 + a)) := by dsimp [K, q]; ring
      calc
        f n l ≤ K * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hK
        _ ≤ g n l := by rwa [mul_one, hEq]
  have hPoint (ω : SpreadWgt d R) : pairObservable R W G₁ G₂ f ω ≤ pairObservable R W G₁ G₂ g ω := by
    apply Finset.sum_le_sum
    intro e _
    apply Finset.sum_le_sum
    intro e' _
    by_cases hω : ω ∈ connectionEvent W e.val.2 e'.val.2
    · simpa only [indicator_of_mem hω] using hmark _ _ (port_count_positive _ _ e ω)
        (port_count_positive _ _ e' ω)
    · simp only [indicator_of_notMem hω, le_refl]
  have hId (ω : SpreadWgt d R) : pairObservable R W G₁ G₂ f ω = K *
      (pairObservable R W G₁ G₂ (fun _ _ => 1) ω - b *
        (pairObservable R W G₁ G₂ (fun n _ => (n : ℝ)) ω +
          pairObservable R W G₁ G₂ (fun _ l => (l : ℝ)) ω)) := by
    simp only [pairObservable, mul_add, mul_sub, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro e' _
    by_cases hω : ω ∈ connectionEvent W e.val.2 e'.val.2
    · simp [f, hω, indicator]
      ring
    · simp [hω, indicator]
  have hInt := integral_mono (integrable_pairObservable (R := R) W G₁ G₂ f)
    (integrable_pairObservable (R := R) W G₁ G₂ g) hPoint
  have hShared : pairObservable R W G₁ G₂ g = fun ω => sharedMarkedContactWeight ω W G₁ G₂ q :=
    funext fun ω => (shared_eq_pairs W G₁ G₂ q ω).symm
  rw [hShared] at hInt
  simp_rw [hId] at hInt
  let U := pairObservable R W G₁ G₂ (fun _ _ => 1)
  let V := pairObservable R W G₁ G₂ (fun n _ => (n : ℝ))
  let Z := pairObservable R W G₁ G₂ (fun _ l => (l : ℝ))
  have hU : Integrable U (spreadLaw d R) := integrable_pairObservable ..
  have hV : Integrable V (spreadLaw d R) := integrable_pairObservable ..
  have hZ : Integrable Z (spreadLaw d R) := integrable_pairObservable ..
  have hAdd : (∫ ω, V ω + Z ω ∂spreadLaw d R) =
      (∫ ω, V ω ∂spreadLaw d R) + (∫ ω, Z ω ∂spreadLaw d R) := integral_add hV hZ
  have hSub : (∫ ω, U ω - b * (V ω + Z ω) ∂spreadLaw d R) =
      (∫ ω, U ω ∂spreadLaw d R) - ∫ ω, b * (V ω + Z ω) ∂spreadLaw d R :=
    integral_sub hU ((hV.add hZ).const_mul b)
  have hExpectation : (∫ ω, U ω - b * (V ω + Z ω) ∂spreadLaw d R) =
      pairMass R W G₁ G₂ - b * (tripleMass R W G₁ G₂ + tripleMass R W G₂ G₁) := by
    rw [hSub, integral_const_mul, hAdd]
    dsimp only [U, V, Z]
    rw [integral_observable_one, integral_observable_left, integral_observable_right]
  rw [integral_const_mul] at hInt
  change K * (∫ ω, U ω - b * (V ω + Z ω) ∂spreadLaw d R) ≤ _ at hInt
  rw [hExpectation] at hInt
  exact hInt

private theorem scaled_loss_small {d : ℕ} (hd : 6 < d) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n → ∀ m : ℝ, 0 < m → m ≤ M * (n : ℝ) ^ (4 : ℕ) →
      let r := (n : ℝ)
      r ^ (-2 : ℤ) * (m ^ energyPower d + m * r ^ (4 - (d : ℝ))) ≤ ε := by
  let γ := energyPower d
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  have hγ : 0 < γ := div_pos (by norm_num) (by linarith)
  have hγ' : γ < 1 / 2 := by
    apply (div_lt_iff₀ (by linarith : 0 < (d : ℝ) - 2)).mpr
    linarith
  let f (n : ℕ) := M ^ γ * (n : ℝ) ^ (4 * γ - 2) + M * (n : ℝ) ^ (6 - (d : ℝ))
  have hlim {t : ℝ} (ht : t < 0) : Tendsto (fun n : ℕ => (n : ℝ) ^ t) atTop (𝓝 0) := by
    simpa only [neg_neg, Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr ht)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hLim : Tendsto f atTop (𝓝 0) := by
    simpa only [f, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := M ^ γ)).mul (hlim (show 4 * γ - 2 < 0 by linarith))).add
        ((tendsto_const_nhds (x := M)).mul (hlim (show 6 - (d : ℝ) < 0 by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually_lt_const hε)
  refine ⟨N, fun n hn hn₁ m hm hSize => ?_⟩
  dsimp only
  let r : ℝ := n
  have hr : 0 < r := Nat.cast_pos.mpr (by omega)
  have hb : r ^ (-2 : ℤ) = r ^ (-2 : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_ofNat] using (Real.rpow_intCast r (-2)).symm
  have hPow : m ^ γ ≤ M ^ γ * r ^ (4 * γ) := by
    have h := Real.rpow_le_rpow hm.le hSize hγ.le
    rw [Real.mul_rpow hM.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.le] at h
    exact h
  change r ^ (-2 : ℤ) * (m ^ γ + m * r ^ (4 - (d : ℝ))) ≤ ε
  rw [hb]
  refine (mul_le_mul_of_nonneg_left (add_le_add hPow
    (mul_le_mul_of_nonneg_right hSize (by positivity))) (by positivity)).trans ?_
  suffices heq : r ^ (-2 : ℝ) * (M ^ γ * r ^ (4 * γ) + (M * r ^ (4 : ℕ)) * r ^ (4 - (d : ℝ))) = f n by
    rw [heq]
    exact (hN n hn).le
  have h₁ : r ^ (-2 : ℝ) * r ^ (4 * γ) = r ^ (4 * γ - 2) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have h₂ : r ^ (-2 : ℝ) * r ^ (4 : ℕ) * r ^ (4 - (d : ℝ)) = r ^ (6 - (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  change _ = M ^ γ * r ^ (4 * γ - 2) + M * r ^ (6 - (d : ℝ))
  rw [← h₁, ← h₂]
  ring

/-- The two-set marked cluster bound, with constants uniform in the size comparators. -/
theorem twoSoftSets_proved : paperLemTwoSoftSets := by
  intro d R mf L hL
  obtain ⟨η₀, hη₀, c₀, hc₀, hFirst⟩ := firstMoment mf hL
  obtain ⟨D, hD, hMixed⟩ := mixedPotential_bound mf.dim_gt_six hL
  obtain ⟨K, hK, hDiag⟩ := tripleMass_diagram mf
  refine ⟨η₀, hη₀, fun multiplier hMultiplier => ?_⟩
  refine ⟨(multiplier / (1 + multiplier)) ^ 2 * (c₀ / 2), by positivity, ?_⟩
  intro c_m C_m hc_m hCm η _ hη
  let ε := c₀ / (4 * (K * D))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := scaled_loss_small mf.dim_gt_six (hc_m.trans_le hCm) hε
  refine ⟨max (2 * R + 1) (max N ⌈multiplier⌉₊), by omega, ?_⟩
  intro o₁ o₂ ho r m hm₁ hm₂ U₁ U₂ G₁ G₂ hU₁ hU₂ hG₁ hG₂ W b
  let n := rad (o₁ - o₂)
  have hsep : 2 * R + 1 ≤ n := le_trans (le_max_left ..) ho
  have hn : 1 ≤ n := by omega
  have hNn : N ≤ n := (le_max_left ..).trans ((le_max_right ..).trans ho)
  have hCeil : ⌈multiplier⌉₊ ≤ n := (le_max_right ..).trans ((le_max_right ..).trans ho)
  have hr : 1 ≤ r := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hrp := zero_lt_one.trans_le hr
  have hR : 2 * (R : ℝ) < r := by
    change 2 * (R : ℝ) < (n : ℝ)
    exact_mod_cast (show 2 * R < n by omega)
  have hm : 0 < m := (mul_pos hc_m (pow_pos hrp 4)).trans_le hm₁
  have hb : 0 < b := zpow_pos hrp _
  have hMark : multiplier * b ≤ 1 := by
    have hM : multiplier ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr hCeil)
    change multiplier * r ^ (-2 : ℤ) ≤ 1
    rw [zpow_neg, ← div_eq_mul_inv]
    change multiplier / r ^ (2 : ℕ) ≤ 1
    exact (div_le_one (sq_pos_of_pos hrp)).mpr
      (hM.trans (by nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hr) hrp.le]))
  let scale := r ^ (2 - (d : ℝ))
  let B := m ^ energyPower d + m * r ^ (4 - (d : ℝ))
  have hs : 0 < scale := Real.rpow_pos_of_pos hrp _
  have hPair : c₀ * m ^ 2 * scale ≤ pairMass R W G₁ G₂ :=
    hFirst hη hr hR rfl hm hU₁ hU₂ hG₁ hG₂
  have hG₁' : (G₁ : Set (Site d)) ⊆ box o₁ ⌊r / 10⌋₊ := fun _ hu => hU₁ (hG₁.1 hu)
  have hG₂' : (G₂ : Set (Site d)) ⊆ box o₂ ⌊r / 10⌋₊ := fun _ hu => hU₂ (hG₂.1 hu)
  have hCard₁ : (G₁.card : ℝ) ≤ L * m := (Nat.cast_le.mpr (Finset.card_le_card hG₁.1)).trans hG₁.2.2.1
  have hCard₂ : (G₂.card : ℝ) ≤ L * m := (Nat.cast_le.mpr (Finset.card_le_card hG₂.1)).trans hG₂.2.2.1
  have hThird₁ : tripleMass R W G₁ G₂ ≤ K * (D * m ^ 2 * scale * B) :=
    hDiag W G₁ G₂ _ (hMixed hn rfl hm hG₁' hG₂' hCard₁ hCard₂ hG₁.2.2.2.2)
  have hThird₂ : tripleMass R W G₂ G₁ ≤ K * (D * m ^ 2 * scale * B) :=
    hDiag W G₂ G₁ _ (hMixed hn (rad_sub_rev o₂ o₁) hm hG₂' hG₁' hCard₂ hCard₁ hG₂.2.2.2.2)
  have hSmall : b * B ≤ ε := hN n hNn hn m hm hm₂
  have hLoss : b * (tripleMass R W G₁ G₂ + tripleMass R W G₂ G₁) ≤ (c₀ / 2) * m ^ 2 * scale := by
    calc
      _ ≤ b * (K * (D * m ^ 2 * scale * B) + K * (D * m ^ 2 * scale * B)) :=
        mul_le_mul_of_nonneg_left (add_le_add hThird₁ hThird₂) hb.le
      _ = (2 * (K * D) * m ^ 2 * scale) * (b * B) := by ring
      _ ≤ (2 * (K * D) * m ^ 2 * scale) * ε := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = _ := by dsimp [ε]; field_simp; ring
  have hMain : (c₀ / 2) * m ^ 2 * scale ≤
      pairMass R W G₁ G₂ - b * (tripleMass R W G₁ G₂ + tripleMass R W G₂ G₁) := by
    linarith only [hPair, hLoss]
  have hIntegral := marked_integral_ge (R := R) W G₁ G₂ hMultiplier hb.le hMark
  calc
    _ = ((multiplier / (1 + multiplier)) ^ 2 * b ^ 2) * ((c₀ / 2) * m ^ 2 * scale) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMain (by positivity)).trans hIntegral

end MSF.Highdim
