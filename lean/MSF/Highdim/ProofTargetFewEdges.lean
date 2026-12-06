import MSF.Highdim.ProofTargetManyEdges

/-! The few-edges estimate for the exposed target, manuscript lines 1185–1216. -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site)
open scoped BigOperators Classical

open private deletedTarget deletedTargetEdgeCount edgesBetween fewDeletedEdgesProb prefixSites
  prefixTargetEdgeCount retainedPrefix from MSF.Highdim.StatementsA
open private measurable_weakPrimAt measurable_weakWeight weakExitLaw_isProbabilityMeasure
  from MSF.Highdim.StatementsB
open private visited_card_le from MSF.Highdim.ProofClusterTests
open private mem_weakPrimVisited_iff from MSF.Highdim.ProofDyadicDensity
open private contact_of_open_step history_congr measurable_visited visited_mono weakExit_real_inter
  weakWeight_eq_of_eqOn from MSF.Highdim.ProofExploration
open private cubeBonds from MSF.Highdim.ProofForestLower
open private prefix_avoids_target target_mono from MSF.Highdim.ProofTargetManyEdges
open private deletedEdge deletedTarget_eq forall_ends measurable_reachesExterior path_restrict
  reachesExterior_mono from MSF.Highdim.ProofWeakEscape

attribute [local instance] weakExitLaw_isProbabilityMeasure

local instance targetFewEdgesOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

variable {d R : ℕ} {D : Finset (Site d)}

private theorem edge_none_after {ω : WeakExitWgt R D} {o : D} {j : ℕ}
    (h : weakPrimEdge ω o j = none) (k : ℕ) : weakPrimEdge ω o (j + k) = none := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hSeen : weakPrimVisited ω o (j + k + 1) = weakPrimVisited ω o (j + k) := by
      change (match weakPrimEdge ω o (j + k) with
        | some e => insert e.2 (weakPrimVisited ω o (j + k))
        | none => weakPrimVisited ω o (j + k)) = _
      rw [ih]
    rw [Nat.add_succ, weakPrimEdge, hSeen]
    exact ih

private theorem retained_of_mass {ω : WeakExitWgt R D} {o : D} {b : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hMass : n ≤ X_b ω o b) : retainedPrefix ω o n := by
  intro j hj
  cases j with
  | zero => exact ⟨o.val, o.property, rfl⟩
  | succ j =>
    cases hEdge : weakPrimEdge ω o j with
    | some e =>
      have hAt : weakPrimAt ω o (j + 1) = some e.2 := by simp [weakPrimAt, hEdge]
      have he : e.2 ∈ prefixSites ω o n :=
        (mem_weakPrimVisited_iff ω o e.2 (n - 1)).mpr ⟨j + 1, by omega, hAt⟩
      exact ⟨e.2, by_contra fun hOut => prefix_avoids_target hn hMass e.2 he (Or.inl hOut), hAt⟩
    | none =>
      exfalso
      have hSubset : V_b ω o b ⊆ (weakPrimVisited ω o j : Set (Site d)) := by
        rintro z ⟨t, ht, _⟩
        refine (mem_weakPrimVisited_iff ω o z j).mpr ⟨t, ?_, ht⟩
        by_contra! hLate
        let k := t - (j + 1)
        have hTime : t = j + k + 1 := by dsimp [k]; omega
        rw [hTime, weakPrimAt, edge_none_after hEdge k] at ht
        contradiction
      have hCard := Set.ncard_le_ncard hSubset (weakPrimVisited ω o j).finite_toSet
      rw [Set.ncard_coe_finset] at hCard
      exact (not_le_of_gt hj) (hMass.trans (hCard.trans (visited_card_le ω o j)))

private theorem prefix_subset_domain {ω : WeakExitWgt R D} {o : D} {n : ℕ}
    (hn : 1 ≤ n) (hRetained : retainedPrefix ω o n) : prefixSites ω o n ⊆ D := by
  intro z hz
  obtain ⟨j, hj, hAt⟩ := (mem_weakPrimVisited_iff ω o z (n - 1)).mp hz
  obtain ⟨y, hy, hAt'⟩ := hRetained j (by omega)
  exact (Option.some.inj (hAt'.symm.trans hAt)) ▸ hy

private def retainedPrefixEvent (o : D) (n : ℕ) (U : Finset (Site d)) : Set (WeakExitWgt R D) :=
  {ω | retainedPrefix ω o n ∧ prefixSites ω o n = U}

private theorem measurable_retainedPrefixEvent (o : D) (n : ℕ) (U : Finset (Site d)) :
    MeasurableSet (retainedPrefixEvent (R := R) o n U) := by
  have hRetained : Measurable (fun ω : WeakExitWgt R D => retainedPrefix ω o n) :=
    .forall fun j => measurable_const.imp (.exists fun z : Site d =>
      measurable_const.and ((measurable_weakPrimAt o j).eq_const (some z)))
  exact (hRetained.and ((measurable_visited o (n - 1)).eq_const U)).setOf

/-- All comparisons through a prefix with site set `U` use bonds incident to `U`
(lines 1195–1199). -/
private theorem retainedPrefixEvent_congr {ω η : WeakExitWgt R D} {o : D} {n : ℕ}
    {U : Finset (Site d)} (hUD : U ⊆ D)
    (hEq : EqOn ω η {e | e.val ∈ (cubeBonds R (U : Set (Site d))ᶜ)ᶜ})
    (hω : ω ∈ retainedPrefixEvent o n U) : η ∈ retainedPrefixEvent o n U := by
  obtain ⟨hRetained, hSites⟩ := hω
  have hHistory (j : ℕ) (hj : j ≤ n - 1) :
      weakPrimVisited ω o j = weakPrimVisited η o j ∧ weakPrimEdge ω o j = weakPrimEdge η o j := by
    refine history_congr o j fun u hu v ha => ?_
    have huU : u ∈ U := hSites ▸ (visited_mono ω o hj hu : u ∈ prefixSites ω o n)
    exact weakWeight_eq_of_eqOn hEq (hUD huU) ha fun he => he u (Sym2.mem_mk_left u v) huU
  refine ⟨?_, (hHistory (n - 1) le_rfl).1.symm.trans hSites⟩
  intro j hj
  obtain ⟨z, hz, hAt⟩ := hRetained j hj
  refine ⟨z, hz, ?_⟩
  cases j with
  | zero => exact hAt
  | succ j =>
    rw [weakPrimAt, ← (hHistory j (by omega)).2]
    exact hAt

private theorem measurable_fewDeletedEdges {U : Finset (Site d)} (hUD : U ⊆ D) (b : ℝ) (m : ℕ) :
    MeasurableSet {ω : WeakExitWgt R D | deletedTargetEdgeCount ω U b < m} := by
  have hTarget (z : Site d) : Measurable (fun ω : WeakExitWgt R D => z ∈ deletedTarget ω U (b / 2)) := by
    simp_rw [deletedTarget_eq hUD]
    exact measurable_reachesExterior (fun x y => measurable_const.and (measurable_const.and
      (measurable_const.and ((measurable_weakWeight x y).le' measurable_const)))) z
  have hCount : Measurable (fun ω : WeakExitWgt R D => deletedTargetEdgeCount ω U b) :=
    measurable_ncard.comp (measurable_set_iff.mpr fun e =>
      measurable_const.and ((hTarget e.2).and measurable_const))
  exact (hCount.lt measurable_const).setOf

/-- A deleted target uses only labels on bonds with both endpoints outside `U`
(lines 1200–1202). -/
private theorem deletedTarget_congr {ω η : WeakExitWgt R D} {U : Finset (Site d)} (hUD : U ⊆ D)
    (a : ℝ) (hEq : EqOn ω η {e | e.val ∈ cubeBonds R (U : Set (Site d))ᶜ}) :
    deletedTarget ω U a = deletedTarget η U a := by
  rw [deletedTarget_eq hUD, deletedTarget_eq hUD]
  have hEdge (x y : Site d) (hxD : x ∈ D) :
      deletedEdge U (spreadOpened (weakExitExtend ω) ((spreadPc d R : ℝ) + a)) x y ↔
        deletedEdge U (spreadOpened (weakExitExtend η) ((spreadPc d R : ℝ) + a)) x y := by
    refine and_congr_right fun hx => and_congr_right fun hy => and_congr_right fun ha => ?_
    rw [weakWeight_eq_of_eqOn hEq hxD ha ((forall_ends (· ∈ (U : Set (Site d))ᶜ)).mpr ⟨hx, hy⟩)]
  ext z
  exact ⟨reachesExterior_mono (fun x y hx => (hEdge x y hx).mp),
    reachesExterior_mono (fun x y hx => (hEdge x y hx).mpr)⟩

/-- An open path to the exterior lies in the target, so it survives deletion of
any disjoint set `U` (lines 1204–1207). -/
private theorem deletedTarget_eq_of_avoids {ω : WeakExitWgt R D} {U : Finset (Site d)} {a : ℝ}
    (hAvoid : ∀ u ∈ U, u ∉ S_b ω a) : deletedTarget ω U a = S_b ω a := by
  ext x
  constructor
  · rintro (hx | ⟨hxD, _, y, hy, hPath⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨hxD, y, hy, hPath.mono (fun _ _ hs => ⟨hs.1, hs.2.2.2⟩) x y⟩
  · rintro (hx | ⟨hxD, y, hy, hPath⟩)
    · exact Or.inl hx
    · obtain ⟨hxTarget, hRestricted⟩ := path_restrict (A := S_b ω a) hPath (Or.inl hy)
        (fun _ _ hs hv => contact_of_open_step hs.1 hs.2 hv)
      exact Or.inr ⟨hxD, fun hxU => hAvoid x hxU hxTarget, y, hy,
        hRestricted.mono (fun u v hs => ⟨hs.2.2.1, fun hu => hAvoid u hu hs.1,
          fun hv => hAvoid v hv hs.2.1, hs.2.2.2⟩) x y⟩

/-- Result 15 of the manuscript. -/
theorem targetFewEdges_proved : paperLemTargetFewEdges := by
  intro d R _mf armMax c_cube absorbCoeff cut D o b hb _hbMax n m hn _hm
  let μ := weakExitLaw R D
  let A (U : Finset (Site d)) := retainedPrefixEvent (R := R) o n U
  let B (U : Finset (Site d)) : Set (WeakExitWgt R D) := {ω | deletedTargetEdgeCount ω U b < m}
  let ψ (U : Finset (Site d)) := fewDeletedEdgesProb R D U b m
  let E : Set (WeakExitWgt R D) := {ω | n ≤ X_b ω o b ∧ prefixTargetEdgeCount ω o b n < m}
  have hCover : E ⊆ ⋃ U ∈ D.powerset, A U ∩ B U := by
    rintro ω ⟨hMass, hCount⟩
    let U := prefixSites ω o n
    have hRetained := retained_of_mass hn hMass
    have hTarget : deletedTarget ω U (b / 2) = S_b ω (b / 2) :=
      deletedTarget_eq_of_avoids fun z hz hContact =>
        prefix_avoids_target hn hMass z hz (target_mono ω (by linarith) hContact)
    refine mem_iUnion₂.mpr ⟨U, Finset.mem_powerset.mpr (prefix_subset_domain hn hRetained),
      ⟨hRetained, rfl⟩, ?_⟩
    change deletedTargetEdgeCount ω U b < m
    rw [deletedTargetEdgeCount, hTarget]
    exact hCount
  have hMeas (U : Finset (Site d)) : MeasurableSet (A U) := measurable_retainedPrefixEvent o n U
  have hProduct (U : Finset (Site d)) (hU : U ∈ D.powerset) :
      μ.real (A U ∩ B U) = μ.real (A U) * ψ U := by
    have hUD := Finset.mem_powerset.mp hU
    refine weakExit_real_inter (E := (cubeBonds R (U : Set (Site d))ᶜ)ᶜ)
      (F := cubeBonds R (U : Set (Site d))ᶜ) disjoint_compl_left (hMeas U)
      (measurable_fewDeletedEdges hUD b m) ?_ ?_
    · intro ω η hEq hω
      exact retainedPrefixEvent_congr hUD hEq hω
    · intro ω η hEq hω
      change deletedTargetEdgeCount ω U b < m at hω
      change deletedTargetEdgeCount η U b < m
      unfold deletedTargetEdgeCount at hω ⊢
      rwa [← deletedTarget_congr hUD (b / 2) hEq]
  have hIntegrand (ω : WeakExitWgt R D) :
      (if retainedPrefix ω o n then ψ (prefixSites ω o n) else 0) =
        ∑ U ∈ D.powerset, (A U).indicator (fun _ => ψ U) ω := by
    by_cases hRetained : retainedPrefix ω o n
    · let U := prefixSites ω o n
      have hU : U ∈ D.powerset := Finset.mem_powerset.mpr (prefix_subset_domain hn hRetained)
      rw [ite_eq_left hRetained, Finset.sum_eq_single_of_mem U hU,
        Set.indicator_of_mem (show ω ∈ A U from ⟨hRetained, rfl⟩)]
      intro V _ hVU
      exact Set.indicator_of_notMem (fun hω : ω ∈ A V => hVU hω.2.symm) _
    · rw [ite_eq_right hRetained]
      exact (Finset.sum_eq_zero fun U _ =>
        Set.indicator_of_notMem (fun hω : ω ∈ A U => hRetained hω.1) _).symm
  change μ.real E ≤ ∫ ω, (if retainedPrefix ω o n then ψ (prefixSites ω o n) else 0) ∂μ
  calc
    _ ≤ μ.real (⋃ U ∈ D.powerset, A U ∩ B U) := measureReal_mono hCover (measure_ne_top μ _)
    _ ≤ ∑ U ∈ D.powerset, μ.real (A U ∩ B U) := measureReal_biUnion_finset_le _ _
    _ = ∑ U ∈ D.powerset, μ.real (A U) * ψ U := Finset.sum_congr rfl hProduct
    _ = _ := by
      simp_rw [hIntegrand]
      rw [integral_finsetSum _ (fun U _ => (integrable_const (ψ U)).indicator (hMeas U))]
      simp_rw [integral_indicator_const _ (hMeas _), smul_eq_mul]

end MSF.Highdim
