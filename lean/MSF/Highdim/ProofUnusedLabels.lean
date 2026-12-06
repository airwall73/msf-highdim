import MSF.Highdim.ProofCompletedLaw
import MSF.Highdim.Skeleton
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Unused labels after an invasion, Lemma 5 of the manuscript. -/

noncomputable section

namespace MSF.Highdim

open Filter MeasureTheory Set
open WP2 (Site)
open scoped BigOperators Classical ENNReal MeasureTheory Topology

open private bondBetween fullPrimNext fullPrimVisited invasionSites unusedThreshold
  winningHistory winningHistoryInfo from MSF.Highdim.StatementsA
open private fullPrimVisited_eq_ordinaryPrimSites from MSF.Highdim.Skeleton
open private ordinaryPrimNext ordinaryPrimSites ordinaryWinner prefixFrontier
  from MSF.Highdim.StatementsB
open private measurable_ordinaryPrimNext measurable_ordinaryPrimSites measurable_ordinaryWinner_le
  measurable_recordedSites ordinaryPrimNext_exists ordinaryPrimNext_minimizes ordinaryPrimSites_mono
  ordinaryWinner_label_mem recordedSites spreadLaw_probability from MSF.Highdim.ProofForestLower
open private completionRectangleMass eligibleBond eligibleBond_eq eligibleBond_frontier
  eligibleBond_weight frontier_eligible measurable_truncatedLabelLaw ordinaryPrimNext_of_strict_minimum
  replaceLabels replaceLabels_measurePreserving spreadLaw_ae_distinct_interior truncatedLabelLaw
  volume_above_inter winner_bond_internal from MSF.Highdim.ProofCompletedLaw

attribute [local instance] spreadLaw_probability

local instance unusedLabelsOptionMeasurable {α : Type*} : MeasurableSpace (Option α) := ⊤

variable {d R : ℕ}

private theorem winningHistory_eq_ordinaryWinner (ω : SpreadWgt d R) (j : ℕ) :
    winningHistory ω j = ordinaryWinner ω 0 j := by
  rw [winningHistory, ordinaryWinner, fullPrimVisited_eq_ordinaryPrimSites]
  dsimp only [fullPrimNext, ordinaryPrimNext]
  split <;> rfl

private theorem winningHistory_of_next {ω : SpreadWgt d R} {j : ℕ} {f : Site d × Site d}
    (hf : ordinaryPrimNext ω (ordinaryPrimSites ω {0} j) = some f) :
    winningHistory ω j = (f, spreadWeight ω f.1 f.2) := by
  simp only [winningHistory_eq_ordinaryWinner, ordinaryWinner, hf, Option.getD_some]

private theorem visited_mem_invasion {ω : SpreadWgt d R} {j : ℕ} {x : Site d}
    (hx : x ∈ ordinaryPrimSites ω {0} j) : x ∈ invasionSites ω 0 :=
  ⟨j, fullPrimVisited_eq_ordinaryPrimSites ω 0 j ▸ hx⟩

private theorem winningValue_mem (ω : SpreadWgt d R) (j : ℕ) :
    (winningHistory ω j).2 ∈ Icc (0 : ℝ) 1 :=
  winningHistory_eq_ordinaryWinner ω j ▸ ordinaryWinner_label_mem ω 0 j

private theorem winningLevel_le_unusedThreshold {ω : SpreadWgt d R} {e : SpreadBond d R}
    {j : ℕ} (he : prefixFrontier e (ordinaryPrimSites ω {0} j)) :
    (winningHistory ω j).2 ≤ (unusedThreshold ω e : ℝ) := by
  have hFront : prefixFrontier e (fullPrimVisited ω 0 j) :=
    fullPrimVisited_eq_ordinaryPrimSites ω 0 j ▸ he
  exact le_sSup (a := (⟨_, winningValue_mem ω j⟩ : unitInterval)) (Or.inr ⟨j, hFront, rfl⟩)

/-- After the invasion visits a boundary bond's inside endpoint, the bond stays eligible.
The invasion cannot keep adding sites in the union of the critical clusters of the sites
visited by that time. -/
theorem unusedLabels_threshold
    (hFinite : ∀ᵐ ω ∂spreadLaw d R, ∀ x : Site d,
      (spreadCluster ω (spreadPc d R : ℝ) x).Finite) :
    ∀ᵐ ω ∂spreadLaw d R, ∀ e : SpreadBond d R,
      bondBetween e (invasionSites ω 0) (invasionSites ω 0)ᶜ →
        spreadPc d R ≤ unusedThreshold ω e := by
  filter_upwards [hFinite] with ω hω
  rintro e ⟨⟨x, hxe, n, hxn⟩, y, hye, hy⟩
  let P := ordinaryPrimSites ω {0}
  have hx : x ∈ P n := by
    simpa only [P, fullPrimVisited_eq_ordinaryPrimSites] using hxn
  have hFront {j : ℕ} (hj : n ≤ j) : prefixFrontier e (P j) :=
    ⟨⟨x, hxe, ordinaryPrimSites_mono ω {0} hj hx⟩,
      ⟨y, hye, fun hyj => hy (visited_mem_invasion hyj)⟩⟩
  suffices h : ∃ j ≥ n, (spreadPc d R : ℝ) < (winningHistory ω j).2 by
    obtain ⟨j, hj, hHeavy⟩ := h
    exact hHeavy.le.trans (winningLevel_le_unusedThreshold (hFront hj))
  by_contra! hLight
  let K := ⋃ z ∈ (P n : Set (Site d)), spreadCluster ω (spreadPc d R : ℝ) z
  have hK : K.Finite := (P n).finite_toSet.biUnion (fun z _ => hω z)
  let S := hK.toFinset
  have hGrow (k : ℕ) : P (n + k) ⊆ S ∧ (P (n + k)).card = (P n).card + k := by
    induction k with
    | zero =>
      exact ⟨fun z hz => hK.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨z, hz, .refl⟩), rfl⟩
    | succ k ih =>
      have hj : n ≤ n + k := Nat.le_add_right n k
      obtain ⟨g, hg, _⟩ := frontier_eligible (hFront hj)
      obtain ⟨f, hf⟩ := ordinaryPrimNext_exists (ω := ω) ⟨g, hg⟩
      have hm := ordinaryPrimNext_minimizes hf
      have hOpen : spreadOpened ω (spreadPc d R : ℝ) f.1 f.2 :=
        ⟨hm.1.2.2, by simpa only [winningHistory_of_next hf] using hLight (n + k) hj⟩
      obtain ⟨z, hz, hPath⟩ := Set.mem_iUnion₂.mp (hK.mem_toFinset.mp (ih.1 hm.1.1))
      have hNew : f.2 ∈ S := hK.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨z, hz, hPath.tail hOpen⟩)
      change ordinaryPrimSites ω {0} ((n + k) + 1) ⊆ S ∧
        (ordinaryPrimSites ω {0} ((n + k) + 1)).card = (P n).card + (k + 1)
      rw [ordinaryPrimSites, hf, Finset.card_insert_of_notMem hm.1.2.1, ih.2]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hNew, ih.1⟩, rfl⟩
  have hCard := Finset.card_le_card (hGrow (S.card + 1)).1
  rw [(hGrow (S.card + 1)).2] at hCard
  omega

private abbrev PrimHistory (d : ℕ) := ℕ → (Site d × Site d) × ℝ

private def takeWinners (n : ℕ) (record : PrimHistory d) : PrimHistory d :=
  fun j => if j < n then record j else ((0, 0), 0)

private abbrev historyPrefix (n : ℕ) (ω : SpreadWgt d R) : PrimHistory d :=
  takeWinners n (winningHistory ω)

private theorem measurable_takeWinners (n : ℕ) : Measurable (takeWinners (d := d) n) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases hj : j < n
  · simpa only [takeWinners, ite_eq_left hj] using measurable_pi_apply (X := fun _ =>
      (Site d × Site d) × ℝ) j
  · simpa only [takeWinners, ite_eq_right hj] using
      (measurable_const : Measurable (fun _ : PrimHistory d => (((0, 0), 0) : (Site d × Site d) × ℝ)))

private theorem measurable_winningHistory : Measurable (winningHistory (d := d) (R := R)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  simp only [winningHistory_eq_ordinaryWinner]
  refine ((measurable_of_countable (fun e : Option (Site d × Site d) => e.getD (0, 0))).comp
    (measurable_ordinaryPrimNext (measurable_ordinaryPrimSites 0 j))).prodMk ?_
  exact measurable_of_Iic fun a => (measurable_ordinaryWinner_le 0 j a).setOf

private def historyFiltration (d R : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (SpreadWgt d R)) where
  seq n := MeasurableSpace.comap (historyPrefix (d := d) (R := R) n) inferInstance
  mono' := by
    intro m n hmn
    apply MeasurableSpace.comap_le_comap_of_eq_comp (takeWinners m) (measurable_takeWinners m)
    funext ω j
    by_cases hj : j < m
    · simp [takeWinners, hj, hj.trans_le hmn]
    · simp [takeWinners, hj]
  le' n := ((measurable_takeWinners n).comp measurable_winningHistory).comap_le

private theorem measurable_historyPrefix (n : ℕ) :
    Measurable[historyFiltration d R n] (historyPrefix (d := d) (R := R) n) :=
  comap_measurable _

private theorem iSup_historyFiltration : (⨆ n, historyFiltration d R n) = winningHistoryInfo d R := by
  apply le_antisymm
  · exact iSup_le fun n => ((measurable_takeWinners n).comp (comap_measurable _)).comap_le
  · let _ : MeasurableSpace (SpreadWgt d R) := ⨆ n, historyFiltration d R n
    refine (show Measurable (winningHistory (d := d) (R := R)) from ?_).comap_le
    refine measurable_pi_iff.mpr fun j => ?_
    have hj : Measurable[historyFiltration d R (j + 1)]
        (fun ω : SpreadWgt d R => winningHistory ω j) := by
      simpa only [Function.comp_def, takeWinners, ite_eq_left (Nat.lt_succ_self j)] using
        (measurable_pi_apply j).comp (measurable_historyPrefix (d := d) (R := R) (j + 1))
    exact hj.mono (le_iSup (fun n => historyFiltration d R n) (j + 1)) le_rfl

private theorem recordedSites_of_agrees {ω : SpreadWgt d R} {record : PrimHistory d} (j : ℕ)
    (h : ∀ i < j, record i = winningHistory ω i) :
    recordedSites 0 (0, record) j = ordinaryPrimSites ω {0} j := by
  rw [← fullPrimVisited_eq_ordinaryPrimSites]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [recordedSites]
    change insert (record j).1.2 (recordedSites 0 (0, record) j) = _
    rw [h j (Nat.lt_succ_self j), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    rfl

private theorem recordedSites_prefix (ω : SpreadWgt d R) {j n : ℕ} (hj : j ≤ n) :
    recordedSites 0 (0, historyPrefix n ω) j = ordinaryPrimSites ω {0} j :=
  recordedSites_of_agrees j fun _ hi => ite_eq_left (hi.trans_le hj)

private def historyComparison (e : SpreadBond d R) (record : PrimHistory d) (j : ℕ) : unitInterval :=
  if prefixFrontier e (recordedSites 0 (0, record) j) then
    Set.projIcc 0 1 zero_le_one (record j).2
  else 0

private def prefixThreshold (n : ℕ) (ω : SpreadWgt d R) (e : SpreadBond d R) : unitInterval :=
  (Finset.range n).sup (historyComparison e (historyPrefix n ω))

private theorem prefixThreshold_eq_sup (n : ℕ) (ω : SpreadWgt d R) (e : SpreadBond d R) :
    prefixThreshold n ω e = (Finset.range n).sup (historyComparison e (winningHistory ω)) := by
  refine Finset.sup_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [historyComparison, recordedSites_prefix ω hj'.le,
    recordedSites_of_agrees j (fun _ _ => rfl), takeWinners, ite_eq_left hj']

private theorem historyComparison_eq (ω : SpreadWgt d R) (e : SpreadBond d R) (j : ℕ) :
    historyComparison e (winningHistory ω) j =
      if prefixFrontier e (ordinaryPrimSites ω {0} j) then ⟨_, winningValue_mem ω j⟩ else 0 := by
  simp only [historyComparison, recordedSites_of_agrees j (fun _ _ => rfl)]
  split
  · exact Set.projIcc_of_mem zero_le_one (winningValue_mem ω j)
  · rfl

private theorem winningLevel_le_prefixThreshold {ω : SpreadWgt d R} {e : SpreadBond d R}
    {j n : ℕ} (hj : j < n) (he : prefixFrontier e (ordinaryPrimSites ω {0} j)) :
    (winningHistory ω j).2 ≤ (prefixThreshold n ω e : ℝ) := by
  rw [prefixThreshold_eq_sup]
  have h := Finset.le_sup (f := historyComparison e (winningHistory ω)) (Finset.mem_range.mpr hj)
  rw [historyComparison_eq, ite_eq_left he] at h
  exact h

private theorem prefixThreshold_mono (ω : SpreadWgt d R) (e : SpreadBond d R) :
    Monotone (fun n => prefixThreshold n ω e) := by
  intro m n hmn
  change prefixThreshold m ω e ≤ prefixThreshold n ω e
  rw [prefixThreshold_eq_sup, prefixThreshold_eq_sup]
  exact Finset.sup_mono (Finset.range_mono hmn)

private theorem iSup_prefixThreshold (ω : SpreadWgt d R) (e : SpreadBond d R) :
    (⨆ n, prefixThreshold n ω e) = unusedThreshold ω e := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    rw [prefixThreshold_eq_sup, Finset.sup_le_iff]
    intro j _
    rw [historyComparison_eq]
    split
    · exact winningLevel_le_unusedThreshold ‹_›
    · exact (unusedThreshold ω e).property.1
  · apply sSup_le
    rintro l (rfl | ⟨j, hj, hl⟩)
    · exact (⨆ n, prefixThreshold n ω e).property.1
    · have hFront : prefixFrontier e (ordinaryPrimSites ω {0} j) :=
        fullPrimVisited_eq_ordinaryPrimSites ω 0 j ▸ hj
      have h : l ≤ prefixThreshold (j + 1) ω e := by
        change (l : ℝ) ≤ (prefixThreshold (j + 1) ω e : ℝ)
        rw [hl]
        exact winningLevel_le_prefixThreshold (Nat.lt_succ_self j) hFront
      exact h.trans (le_iSup (fun n => prefixThreshold n ω e) (j + 1))

private theorem measurable_prefixThreshold (n : ℕ) (e : SpreadBond d R) :
    Measurable[historyFiltration d R n] (fun ω => prefixThreshold n ω e) := by
  have hLevel (j : ℕ) : Measurable (fun record : PrimHistory d => historyComparison e record j) := by
    refine ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp
      (measurable_pi_apply j).snd).ite ?_ measurable_const
    exact ((measurable_of_countable (prefixFrontier e)).comp
      ((measurable_recordedSites 0 j).comp (measurable_const.prodMk measurable_id))).setOf
  have hSup (k : ℕ) : Measurable (fun record : PrimHistory d =>
      (Finset.range k).sup (historyComparison e record)) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      simp only [Finset.range_add_one, Finset.sup_insert]
      exact (hLevel k).sup ih
  exact (hSup n).comp (measurable_historyPrefix n)

private def unusedAt (es : Finset (SpreadBond d R)) (n : ℕ) : Set (SpreadWgt d R) :=
  {ω | ∀ e ∈ es, ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {0} n}

private theorem measurableSet_unusedAt (es : Finset (SpreadBond d R)) (n : ℕ) :
    MeasurableSet[historyFiltration d R n] (unusedAt es n) := by
  have hSites : Measurable[historyFiltration d R n] (fun ω : SpreadWgt d R =>
      ordinaryPrimSites ω {0} n) := by
    have hPair : Measurable[historyFiltration d R n]
        (fun ω : SpreadWgt d R => ((0 : ℕ), historyPrefix n ω)) :=
      measurable_const.prodMk (measurable_historyPrefix n)
    simpa only [Function.comp_def, recordedSites_prefix _ le_rfl] using
      (measurable_recordedSites 0 n).comp hPair
  let _ : MeasurableSpace (SpreadWgt d R) := historyFiltration d R n
  exact ((measurable_of_countable (fun P : Finset (Site d) =>
    ∀ e ∈ es, ∃ x ∈ e.val, x ∉ P)).comp hSites).setOf

private theorem prefixThreshold_lt_label {ω : SpreadWgt d R} {e : SpreadBond d R} {n : ℕ}
    (hDistinct : Function.Injective ω) (hPos : 0 < ω e)
    (hOut : ∃ x ∈ e.val, x ∉ ordinaryPrimSites ω {0} n) :
    prefixThreshold n ω e < ω e := by
  rw [prefixThreshold_eq_sup, Finset.sup_lt_iff (show ⊥ < ω e from hPos)]
  intro j hj
  rw [historyComparison_eq]
  split
  · rename_i hFront
    obtain ⟨g, hg, rfl⟩ := frontier_eligible hFront
    obtain ⟨f, hf⟩ := ordinaryPrimNext_exists (ω := ω) ⟨g, hg⟩
    have hm := ordinaryPrimNext_minimizes hf
    have hNe : eligibleBond hm.1 ≠ eligibleBond hg := by
      intro heq
      obtain ⟨x, hx, hxOut⟩ := hOut
      exact hxOut (winner_bond_internal (Finset.mem_range.mp hj) hf x (heq.symm ▸ hx))
    have hMin := hm.2 g hg
    rw [eligibleBond_weight ω hm.1, eligibleBond_weight ω hg] at hMin
    have hLt := lt_of_le_of_ne hMin (fun h => hNe (hDistinct (Subtype.ext h)))
    change (winningHistory ω j).2 < (ω (eligibleBond hg) : ℝ)
    rw [winningHistory_of_next hf, eligibleBond_weight ω hm.1]
    exact hLt
  · exact hPos

/-- The first `n` winners replay when the tested labels exceed their prefix thresholds. -/
private theorem historyPrefix_eq_of_above {ω η : SpreadWgt d R} {es : Finset (SpreadBond d R)}
    {n : ℕ} (hOut : ω ∈ unusedAt es n) (hDistinct : Set.InjOn ω (↑es : Set (SpreadBond d R))ᶜ)
    (hEq : Set.EqOn ω η (↑es : Set (SpreadBond d R))ᶜ)
    (hAbove : ∀ e ∈ es, prefixThreshold n ω e < η e) :
    historyPrefix n ω = historyPrefix n η := by
  have hWinnerOutside {j : ℕ} (hj : j < n) {f : Site d × Site d}
      (hf : ordinaryPrimNext ω (ordinaryPrimSites ω {0} j) = some f) :
      eligibleBond (ordinaryPrimNext_minimizes hf).1 ∉ es := by
    intro he
    obtain ⟨x, hx, hxOut⟩ := hOut _ he
    exact hxOut (winner_bond_internal hj hf x hx)
  have hNext (j : ℕ) (hj : j < n) :
      ordinaryPrimNext η (ordinaryPrimSites ω {0} j) =
        ordinaryPrimNext ω (ordinaryPrimSites ω {0} j) := by
    cases hf : ordinaryPrimNext ω (ordinaryPrimSites ω {0} j) with
    | none =>
      cases hg : ordinaryPrimNext η (ordinaryPrimSites ω {0} j) with
      | none => rfl
      | some g =>
        obtain ⟨f, hf'⟩ := ordinaryPrimNext_exists (ω := ω) ⟨g, (ordinaryPrimNext_minimizes hg).1⟩
        rw [hf] at hf'
        contradiction
    | some f =>
      have hfElig := (ordinaryPrimNext_minimizes hf).1
      have hfOut := hWinnerOutside hj hf
      apply ordinaryPrimNext_of_strict_minimum hfElig
      intro g hg hNe
      rw [eligibleBond_weight η hfElig, eligibleBond_weight η hg, ← hEq hfOut]
      by_cases hgE : eligibleBond hg ∈ es
      · have hLower := winningLevel_le_prefixThreshold hj (eligibleBond_frontier hg)
        rw [winningHistory_of_next hf, eligibleBond_weight ω hfElig] at hLower
        exact hLower.trans_lt (hAbove _ hgE)
      · rw [← hEq (show eligibleBond hg ∈ (↑es : Set (SpreadBond d R))ᶜ from hgE)]
        have hMin := (ordinaryPrimNext_minimizes hf).2 g hg
        rw [eligibleBond_weight ω hfElig, eligibleBond_weight ω hg] at hMin
        exact lt_of_le_of_ne hMin (fun h => hNe (eligibleBond_eq hfElig hg
          (hDistinct hfOut hgE (Subtype.ext h))).symm)
  have hSites (j : ℕ) (hj : j ≤ n) : ordinaryPrimSites η {0} j = ordinaryPrimSites ω {0} j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [ordinaryPrimSites, ordinaryPrimSites, ih (Nat.le_of_succ_le hj), hNext j hj]
  funext j
  by_cases hj : j < n
  · simp only [takeWinners, ite_eq_left hj, winningHistory_eq_ordinaryWinner, ordinaryWinner,
      hSites j hj.le, hNext j hj]
    cases hf : ordinaryPrimNext ω (ordinaryPrimSites ω {0} j) with
    | none => simp [spreadWeight, spreadAdj]
    | some f =>
      simp only [Option.getD_some]
      have hfElig := (ordinaryPrimNext_minimizes hf).1
      rw [eligibleBond_weight ω hfElig, eligibleBond_weight η hfElig, hEq (hWinnerOutside hj hf)]
  · simp only [takeWinners, ite_eq_right hj]

/-- With the other labels fixed, the prefix determines a rectangle of allowed tested labels. -/
private theorem prefixSection {es : Finset (SpreadBond d R)} {n : ℕ} {H : Set (SpreadWgt d R)}
    (hH : MeasurableSet[historyFiltration d R n] H) (hUnused : ∀ ω ∈ H, ω ∈ unusedAt es n)
    (ω fresh : SpreadWgt d R)
    (hGood : Function.Injective (replaceLabels es ω fresh) ∧
      ∀ e, 0 < replaceLabels es ω fresh e ∧ replaceLabels es ω fresh e < 1) :
    let η := replaceLabels es ω fresh
    let top := replaceLabels es ω fun _ => 1
    (η ∈ H ↔ top ∈ H ∧ fresh ∈ Set.pi (↑es) (fun e => Ioi (prefixThreshold n top e))) ∧
      (η ∈ H → prefixThreshold n η = prefixThreshold n top) := by
  let η := replaceLabels es ω fresh
  let top := replaceLabels es ω fun _ => 1
  change (η ∈ H ↔ top ∈ H ∧ fresh ∈ Set.pi (↑es) (fun e => Ioi (prefixThreshold n top e))) ∧
    (η ∈ H → prefixThreshold n η = prefixThreshold n top)
  have hStable {a b : SpreadWgt d R} (hr : historyPrefix n a = historyPrefix n b) : a ∈ H ↔ b ∈ H := by
    change MeasurableSet[(inferInstance : MeasurableSpace (PrimHistory d)).comap (historyPrefix n)] H at hH
    obtain ⟨F, _, hF⟩ := MeasurableSpace.measurableSet_comap.mp hH
    rw [← hF]
    simp only [Set.mem_preimage, hr]
  have hCut {a b : SpreadWgt d R} (hr : historyPrefix n a = historyPrefix n b) :
      prefixThreshold n a = prefixThreshold n b := by
    funext e
    simp only [prefixThreshold, hr]
  have hEq : Set.EqOn η top (↑es : Set (SpreadBond d R))ᶜ := by
    intro e he
    have he' : e ∉ es := he
    simp only [η, top, replaceLabels, ite_eq_right he']
  have hFresh (e : SpreadBond d R) (he : e ∈ es) : η e = fresh e := by
    simp only [η, replaceLabels, ite_eq_left he]
  have hRaise (hη : η ∈ H) : historyPrefix n η = historyPrefix n top ∧
      ∀ e ∈ es, prefixThreshold n η e < η e := by
    have hLt e (he : e ∈ es) := prefixThreshold_lt_label hGood.1 (hGood.2 e).1 (hUnused η hη e he)
    refine ⟨historyPrefix_eq_of_above (hUnused η hη) hGood.1.injOn hEq (fun e he => ?_), hLt⟩
    simp only [top, replaceLabels, ite_eq_left he]
    exact (hLt e he).trans (hGood.2 e).2
  refine ⟨⟨?_, ?_⟩, fun hη => hCut (hRaise hη).1⟩
  · intro hη
    obtain ⟨hRecord, hAbove⟩ := hRaise hη
    refine ⟨(hStable hRecord).mp hη, fun e he => ?_⟩
    change prefixThreshold n top e < fresh e
    rw [← hCut hRecord, ← hFresh e he]
    exact hAbove e he
  · rintro ⟨hTop, hRect⟩
    have hDistinct : Set.InjOn top (↑es : Set (SpreadBond d R))ᶜ :=
      fun _ hx _ hy h => hGood.1 ((hEq hx).trans (h.trans (hEq hy).symm))
    have hAbove : ∀ e ∈ es, prefixThreshold n top e < η e := by
      intro e he
      rw [hFresh e he]
      exact hRect e he
    exact (hStable (historyPrefix_eq_of_above (hUnused top hTop) hDistinct hEq.symm hAbove)).mp hTop

/-- Integrate a rectangle over the tested coordinates with the complementary labels fixed. -/
private theorem prefixSection_mass {es : Finset (SpreadBond d R)} {n : ℕ}
    {B : SpreadBond d R → Set unitInterval} {H : Set (SpreadWgt d R)}
    (hB : ∀ e ∈ es, MeasurableSet (B e)) (hH : MeasurableSet[historyFiltration d R n] H)
    (hUnused : ∀ ω ∈ H, ω ∈ unusedAt es n) (ω : SpreadWgt d R)
    (hGood : ∀ᵐ fresh ∂spreadLaw d R, Function.Injective (replaceLabels es ω fresh) ∧
      ∀ e, 0 < replaceLabels es ω fresh e ∧ replaceLabels es ω fresh e < 1) :
    spreadLaw d R (replaceLabels es ω ⁻¹' (H ∩ Set.pi (↑es) B)) =
      ∫⁻ fresh, H.indicator (fun η => completionRectangleMass es B (prefixThreshold n η))
        (replaceLabels es ω fresh) ∂spreadLaw d R := by
  let μ := spreadLaw d R
  let top := replaceLabels es ω fun _ => 1
  let cut := prefixThreshold n top
  let A := Set.pi (↑es) (fun e => Ioi (cut e))
  let C := if top ∈ H then A else ∅
  have hA : MeasurableSet A := .pi es.countable_toSet fun _ _ => measurableSet_Ioi
  have hC : MeasurableSet C := by
    by_cases h : top ∈ H <;> simp [C, h, hA]
  have hClass : ∀ᵐ fresh ∂μ,
      (replaceLabels es ω fresh ∈ H ↔ top ∈ H ∧ fresh ∈ A) ∧
      (replaceLabels es ω fresh ∈ H → prefixThreshold n (replaceLabels es ω fresh) = cut) :=
    hGood.mono fun fresh h => prefixSection hH hUnused ω fresh h
  have hSection : replaceLabels es ω ⁻¹' H =ᵐ[μ] C := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hClass] with fresh hf
    change replaceLabels es ω fresh ∈ H ↔ fresh ∈ C
    rw [hf.1]
    by_cases h : top ∈ H <;> simp [C, h]
  have hPi : replaceLabels es ω ⁻¹' Set.pi (↑es) B = Set.pi (↑es) B := by
    ext fresh
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    exact forall_congr' fun e => forall_congr' fun he => by simp only [replaceLabels, ite_eq_left he]
  have hMass : (fun fresh => H.indicator (fun η => completionRectangleMass es B (prefixThreshold n η))
        (replaceLabels es ω fresh)) =ᵐ[μ] C.indicator (fun _ => completionRectangleMass es B cut) := by
    filter_upwards [hClass, eventuallyEqSet_iff.mp hSection] with fresh hf hMem
    by_cases h : replaceLabels es ω fresh ∈ H
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hMem.mp h), hf.2 h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hc => h (hMem.mpr hc))]
  change μ _ = ∫⁻ fresh, _ ∂μ
  rw [Set.preimage_inter, hPi, measure_congr (ae_eq_set_inter hSection .rfl),
    lintegral_congr_ae hMass, lintegral_indicator_const hC]
  by_cases h : top ∈ H
  · simp only [C, ite_eq_left h, A]
    rw [← Set.pi_inter_distrib]
    unfold μ spreadLaw
    rw [Measure.infinitePi_pi _ (fun e he => measurableSet_Ioi.inter (hB e he)),
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioi), completionRectangleMass,
      mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e he => volume_above_inter (hB e he) (cut e)
  · simp [C, h]

private theorem measurable_prefixMass {es : Finset (SpreadBond d R)} {n : ℕ}
    {B : SpreadBond d R → Set unitInterval} (hB : ∀ e ∈ es, MeasurableSet (B e)) :
    Measurable[historyFiltration d R n] (fun ω => completionRectangleMass es B (prefixThreshold n ω)) := by
  let _ : MeasurableSpace (SpreadWgt d R) := historyFiltration d R n
  exact Finset.measurable_prod es fun e he =>
    (measurable_truncatedLabelLaw (hB e he)).comp (measurable_prefixThreshold n e)

private theorem prefixLaw_lintegral {es : Finset (SpreadBond d R)} {n : ℕ}
    {B : SpreadBond d R → Set unitInterval} {H : Set (SpreadWgt d R)}
    (hB : ∀ e ∈ es, MeasurableSet (B e)) (hH : MeasurableSet[historyFiltration d R n] H)
    (hUnused : ∀ ω ∈ H, ω ∈ unusedAt es n) :
    spreadLaw d R (H ∩ Set.pi (↑es) B) =
      ∫⁻ ω in H, completionRectangleMass es B (prefixThreshold n ω) ∂spreadLaw d R := by
  let μ := spreadLaw d R
  let replace (z : SpreadWgt d R × SpreadWgt d R) := replaceLabels es z.1 z.2
  let mass (ω : SpreadWgt d R) := completionRectangleMass es B (prefixThreshold n ω)
  have hMass : Measurable mass :=
    (measurable_prefixMass hB).mono ((historyFiltration d R).le n) le_rfl
  have hHm := (historyFiltration d R).le n H hH
  have hTest : MeasurableSet (H ∩ Set.pi (↑es) B) := hHm.inter (.pi es.countable_toSet hB)
  have hReplace : MeasurePreserving replace (μ.prod μ) μ := replaceLabels_measurePreserving es
  have hSections : ∀ᵐ ω ∂μ, ∀ᵐ fresh ∂μ, Function.Injective (replaceLabels es ω fresh) ∧
      ∀ e, 0 < replaceLabels es ω fresh e ∧ replaceLabels es ω fresh e < 1 :=
    Measure.ae_ae_of_ae_prod (hReplace.quasiMeasurePreserving.tendsto_ae spreadLaw_ae_distinct_interior)
  calc
    μ (H ∩ Set.pi (↑es) B) = (μ.prod μ) (replace ⁻¹' (H ∩ Set.pi (↑es) B)) := by
      rw [← Measure.map_apply hReplace.measurable hTest, hReplace.map_eq]
    _ = ∫⁻ ω, μ (replaceLabels es ω ⁻¹' (H ∩ Set.pi (↑es) B)) ∂μ :=
      Measure.prod_apply (hReplace.measurable hTest)
    _ = ∫⁻ ω, ∫⁻ fresh, H.indicator mass (replace (ω, fresh)) ∂μ ∂μ :=
      lintegral_congr_ae (hSections.mono fun ω hω => prefixSection_mass hB hH hUnused ω hω)
    _ = ∫⁻ z, H.indicator mass (replace z) ∂μ.prod μ :=
      (lintegral_prod _ ((hMass.indicator hHm).comp hReplace.measurable).aemeasurable).symm
    _ = ∫⁻ ω in H, mass ω ∂μ := by
      rw [hReplace.lintegral_comp (hMass.indicator hHm), lintegral_indicator hHm]

private theorem prefixLaw_real {es : Finset (SpreadBond d R)} {n : ℕ}
    {B : SpreadBond d R → Set unitInterval} {H : Set (SpreadWgt d R)}
    (hB : ∀ e ∈ es, MeasurableSet (B e)) (hH : MeasurableSet[historyFiltration d R n] H)
    (hUnused : ∀ ω ∈ H, ω ∈ unusedAt es n) :
    (spreadLaw d R).real (H ∩ Set.pi (↑es) B) =
      ∫ ω in H, ∏ e ∈ es, (truncatedLabelLaw (prefixThreshold n ω e)).real (B e) ∂spreadLaw d R := by
  have hMass := (measurable_prefixMass hB).mono ((historyFiltration d R).le n) le_rfl
  have hFinite : ∀ᵐ ω ∂(spreadLaw d R).restrict H,
      completionRectangleMass es B (prefixThreshold n ω) < ∞ := by
    refine ae_of_all _ fun ω => lt_top_iff_ne_top.mpr ?_
    unfold completionRectangleMass
    exact ENNReal.prod_ne_top fun e _ => by unfold truncatedLabelLaw; exact measure_ne_top _ _
  change (spreadLaw d R (H ∩ Set.pi (↑es) B)).toReal = _
  rw [prefixLaw_lintegral hB hH hUnused, ← integral_toReal hMass.aemeasurable hFinite]
  simp only [completionRectangleMass, ENNReal.toReal_prod, Measure.real]

private theorem setIntegral_indicator_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H A : Set Ω} (hA : MeasurableSet A) :
    (∫ ω in H, A.indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real (H ∩ A) := by
  rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

/-- On the event that the rectangle's bonds remain unused, the prefix product is
the conditional expectation of its indicator given the prefix. -/
private theorem prefix_condExp {es : Finset (SpreadBond d R)}
    {B : SpreadBond d R → Set unitInterval} (hB : ∀ e ∈ es, MeasurableSet (B e)) (n : ℕ) :
    let A := Set.pi (↑es) B
    let f := A.indicator (fun _ => (1 : ℝ))
    ∀ᵐ ω ∂spreadLaw d R, ω ∈ unusedAt es n →
      ((spreadLaw d R)[f | historyFiltration d R n]) ω =
        ∏ e ∈ es, (truncatedLabelLaw (prefixThreshold n ω e)).real (B e) := by
  let μ := spreadLaw d R
  let ℱ := historyFiltration d R
  let A := Set.pi (↑es) B
  let f := A.indicator (fun _ => (1 : ℝ))
  let U := unusedAt es n
  let mass (ω : SpreadWgt d R) :=
    ∏ e ∈ es, (truncatedLabelLaw (prefixThreshold n ω e)).real (B e)
  have hA : MeasurableSet A := .pi es.countable_toSet hB
  have hf : Integrable f μ := (integrable_const _).indicator hA
  have hU : MeasurableSet[ℱ n] U := measurableSet_unusedAt es n
  have hUm : MeasurableSet U := ℱ.le n U hU
  have hMass : Measurable[ℱ n] mass := by
    have h := ENNReal.measurable_toReal.comp (measurable_prefixMass (n := n) hB)
    change Measurable[ℱ n] (fun ω => (completionRectangleMass es B (prefixThreshold n ω)).toReal) at h
    simpa only [mass, completionRectangleMass, ENNReal.toReal_prod, Measure.real] using h
  have hNonneg (ω : SpreadWgt d R) : 0 ≤ mass ω := Finset.prod_nonneg fun _ _ => measureReal_nonneg
  have hBound (ω : SpreadWgt d R) : mass ω ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun e _ => ?_
    have : IsProbabilityMeasure (truncatedLabelLaw (prefixThreshold n ω e)) := by
      unfold truncatedLabelLaw
      infer_instance
    exact measureReal_le_one
  have hInt : Integrable (U.indicator mass) μ :=
    ((integrable_const (1 : ℝ)).mono_nonneg ((hMass.mono (ℱ.le n) le_rfl).aestronglyMeasurable)
      (ae_of_all _ hNonneg) (ae_of_all _ hBound)).indicator hUm
  have hEq : U.indicator mass =ᵐ[μ] μ[U.indicator f | ℱ n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) (hf.indicator hUm)
      (fun _ _ _ => hInt.integrableOn) ?_ (hMass.indicator hU).stronglyMeasurable.aestronglyMeasurable
    intro H hH _
    rw [setIntegral_indicator hUm, setIntegral_indicator hUm, setIntegral_indicator_one hA]
    exact (prefixLaw_real hB (hH.inter hU) (fun _ hω => hω.2)).symm
  filter_upwards [hEq.trans (condExp_indicator hf hU)] with ω hω hωU
  have hMem : ω ∈ U := hωU
  rw [Set.indicator_of_mem hMem, Set.indicator_of_mem hMem] at hω
  exact hω.symm

/-- For a limit threshold below one, continuity from above gives convergence for
every measurable marginal test set. The limiting interval endpoint has zero volume. -/
private theorem tendsto_truncatedLabelLaw_real {B : Set unitInterval} (hB : MeasurableSet B)
    {cut : ℕ → unitInterval} (hMono : Monotone cut) (hBelow : (⨆ n, cut n) < 1) :
    Tendsto (fun n => (truncatedLabelLaw (cut n)).real B) atTop
      (𝓝 ((truncatedLabelLaw (⨆ n, cut n)).real B)) := by
  let s := ⨆ n, cut n
  let ν : Measure unitInterval := volume
  let A (t : unitInterval) := Ioi t ∩ B
  have hLe (n : ℕ) : cut n ≤ s := le_iSup cut n
  have hSets : (⋂ n, A (cut n)) =ᵐ[ν] A s := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [ν.ae_ne s] with x hx
    simp only [Set.mem_iInter, A, Set.mem_inter_iff, Set.mem_Ioi]
    refine ⟨fun h => ⟨lt_of_le_of_ne (iSup_le fun n => (h n).1.le) hx.symm, (h 0).2⟩, ?_⟩
    rintro ⟨hxs, hxB⟩ n
    exact ⟨(hLe n).trans_lt hxs, hxB⟩
  have hDecr : Antitone (fun n => A (cut n)) := fun _ _ hij _ hx =>
    ⟨(hMono hij).trans_lt hx.1, hx.2⟩
  have hMeasure := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => A (cut n))
    (fun _ => (measurableSet_Ioi.inter hB).nullMeasurableSet) hDecr ⟨0, measure_ne_top _ _⟩
  rw [measure_congr hSets] at hMeasure
  have hNumerator : Tendsto (fun n => ν.real (A (cut n))) atTop (𝓝 (ν.real (A s))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top ν (A s))).tendsto.comp hMeasure
  have hDenominator : Tendsto (fun n => 1 - (cut n : ℝ)) atTop (𝓝 (1 - (s : ℝ))) :=
    tendsto_const_nhds.sub (continuous_subtype_val.continuousAt.tendsto.comp (tendsto_atTop_iSup hMono))
  have hRatio (t : unitInterval) (ht : t < 1) :
      (truncatedLabelLaw t).real B = ν.real (A t) / (1 - (t : ℝ)) := by
    have hPos : 0 < 1 - (t : ℝ) := sub_pos.mpr ht
    apply (eq_div_iff hPos.ne').mpr
    have h := congrArg ENNReal.toReal (volume_above_inter hB t)
    rw [ENNReal.toReal_mul, unitInterval.volume_Ioi, ENNReal.toReal_ofReal hPos.le] at h
    exact (mul_comm _ _).trans h.symm
  change Tendsto _ _ (𝓝 ((truncatedLabelLaw s).real B))
  rw [hRatio s hBelow]
  have hPos : 0 < 1 - (s : ℝ) := sub_pos.mpr hBelow
  exact (hNumerator.div hDenominator hPos.ne').congr
    (fun n => (hRatio (cut n) ((hLe n).trans_lt hBelow)).symm)

/-- Lévy's upward theorem identifies the full-history conditional expectation from
the finite-prefix laws. -/
private theorem unusedLabels_on_history {es : Finset (SpreadBond d R)}
    {B : SpreadBond d R → Set unitInterval} {H : Set (SpreadWgt d R)}
    (hB : ∀ e ∈ es, MeasurableSet (B e)) (hH : MeasurableSet[winningHistoryInfo d R] H)
    (hUnused : ∀ ω ∈ H, ∀ e ∈ es, ∃ x ∈ e.val, x ∉ invasionSites ω 0) :
    (spreadLaw d R).real (H ∩ Set.pi (↑es) B) =
      ∫ ω in H, ∏ e ∈ es, (truncatedLabelLaw (unusedThreshold ω e)).real (B e) ∂spreadLaw d R := by
  let μ := spreadLaw d R
  let A := Set.pi (↑es) B
  let f := A.indicator (fun _ => (1 : ℝ))
  have hA : MeasurableSet A := .pi es.countable_toSet hB
  have hf : Integrable f μ := (integrable_const _).indicator hA
  have hPrefix := ae_all_iff.mpr (fun n => prefix_condExp hB n)
  have hLimit := tendsto_ae_condExp (μ := μ) (ℱ := historyFiltration d R) f
  rw [iSup_historyFiltration] at hLimit
  have hEq : ∀ᵐ ω ∂μ, ω ∈ H → (μ[f | winningHistoryInfo d R]) ω =
      ∏ e ∈ es, (truncatedLabelLaw (unusedThreshold ω e)).real (B e) := by
    filter_upwards [hPrefix, hLimit, spreadLaw_ae_distinct_interior] with ω hω hlim hGood hωH
    have hU (n : ℕ) : ω ∈ unusedAt es n := by
      intro e he
      obtain ⟨x, hx, hOut⟩ := hUnused ω hωH e he
      exact ⟨x, hx, fun hx' => hOut (visited_mem_invasion hx')⟩
    have hTendsto : Tendsto (fun n => ∏ e ∈ es, (truncatedLabelLaw (prefixThreshold n ω e)).real (B e))
        atTop (𝓝 (∏ e ∈ es, (truncatedLabelLaw (unusedThreshold ω e)).real (B e))) := by
      refine tendsto_finsetProd es fun e he => ?_
      rw [← iSup_prefixThreshold ω e]
      have hBelow : (⨆ n, prefixThreshold n ω e) < 1 :=
        (iSup_le fun n => (prefixThreshold_lt_label hGood.1 (hGood.2 e).1 (hU n e he)).le).trans_lt
          (hGood.2 e).2
      exact tendsto_truncatedLabelLaw_real (hB e he) (prefixThreshold_mono ω e) hBelow
    exact tendsto_nhds_unique (hlim.congr fun n => hω n (hU n)) hTendsto
  have hLe := (measurable_winningHistory (d := d) (R := R)).comap_le
  calc
    μ.real (H ∩ A) = ∫ ω in H, f ω ∂μ := (setIntegral_indicator_one hA).symm
    _ = ∫ ω in H, (μ[f | winningHistoryInfo d R]) ω ∂μ := (setIntegral_condExp hLe hf hH).symm
    _ = _ := setIntegral_congr_ae (hLe H hH) hEq

/-- Both conclusions of Lemma 5 for the full-lattice Prim invasion. -/
theorem unusedLabels_proved : paperLemUnusedLabels := by
  intro d R _ _ hFinite
  refine ⟨unusedLabels_threshold hFinite, ?_⟩
  intro es B hB H hH hUnused
  exact unusedLabels_on_history hB hH hUnused

end MSF.Highdim
