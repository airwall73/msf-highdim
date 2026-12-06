import MSF.Highdim.Criterion
import MSF.Highdim.ProofCompeting
import MSF.Highdim.ProofCompletedPrefix
import MSF.Highdim.ProofExactMoment
import MSF.Highdim.ProofOneSoftSet
import MSF.Highdim.ProofPrefixTransfer
import MSF.Highdim.ProofTargetFewEdges

/-! Expected volumes of an invasion and its forest tree (paper lines 137–151). -/

noncomputable section

namespace MSF.Highdim

open MeasureTheory Set
open WP2 (Site box rad)
open WP2.FaceMass (card_finiteBox finiteBox mem_finiteBox)
open scoped BigOperators Classical

open private forestAdj invasionSites from MSF.Highdim.StatementsA
open private measurableSet_invasionSites_mem from MSF.Highdim.ProofPropUpper
open private measurableSet_forestEvent spreadLaw_probability from MSF.Highdim.ProofForestLower
open private eventCount integral_filter_card from MSF.Highdim.ProofClusterTests
open private count_layer shellCount shellRadius shellRadius_pos from MSF.Highdim.Vocabulary

attribute [local instance] spreadLaw_probability

variable {d R : ℕ}

private theorem integral_box_ncard {A : SpreadWgt d R → Set (Site d)}
    (hA : ∀ x, MeasurableSet {ω | x ∈ A ω}) (n : ℕ) :
    (∫ ω, ((A ω ∩ box 0 n).ncard : ℝ) ∂spreadLaw d R) =
      ∑ x ∈ finiteBox (0 : Site d) n, (spreadLaw d R).real {ω | x ∈ A ω} := by
  rw [← integral_filter_card (finiteBox (0 : Site d) n)
    (fun x => {ω | x ∈ A ω}) (fun x _ => hA x)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  have hSet : A ω ∩ box 0 n = ↑((finiteBox (0 : Site d) n).filter (· ∈ A ω)) := by
    ext x
    simp [and_comm]
  simp only [hSet, Set.ncard_coe_finset, eventCount, Set.mem_ofPred_eq]

private theorem rad_le_of_mem_centeredBox {n : ℕ} {x : Site d}
    (hx : x ∈ finiteBox 0 n) : rad x ≤ n := by
  have h := (mem_finiteBox ..).mp hx
  change rad (x - 0) ≤ n at h
  simpa only [sub_zero] using h

-- Grouping by `rad x + 1` includes the origin in the same shell estimate.
private theorem kernel_sum_box_le {j n : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d) :
    (∑ x ∈ finiteBox (0 : Site d) n, k j x) ≤ shellCount d * ((n : ℝ) + 1) ^ j := by
  let B := finiteBox (0 : Site d) n
  have hd : 1 ≤ d := hj.trans hjd
  have hMaps (x : Site d) (hx : x ∈ B) : shellRadius x ∈ Finset.Ioc 0 (n + 1) :=
    Finset.mem_Ioc.mpr ⟨shellRadius_pos x, Nat.succ_le_succ (rad_le_of_mem_centeredBox hx)⟩
  have hCount : 0 ≤ shellCount d := by unfold shellCount; positivity
  have hExp : (↑(d - 1) : ℝ) + ((j : ℝ) - d) = (↑(j - 1) : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_sub hj, Nat.cast_one]
    ring
  change (∑ x ∈ B, k j x) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hMaps]
  calc
    _ ≤ ∑ i ∈ Finset.Ioc 0 (n + 1), shellCount d * (i : ℝ) ^ (j - 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiPos := (Finset.mem_Ioc.mp hi).1
      calc
        _ = ((B.filter (fun x => shellRadius x = i)).card : ℝ) *
            (i : ℝ) ^ ((j : ℝ) - d) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxRad := congrArg (fun t : ℕ => (t : ℝ)) (Finset.mem_filter.mp hx).2
          simpa only [k, shellRadius, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using
            congrArg (fun t : ℝ => t ^ ((j : ℝ) - d)) hxRad
        _ ≤ (shellCount d * (i : ℝ) ^ (d - 1)) * (i : ℝ) ^ ((j : ℝ) - d) :=
          mul_le_mul_of_nonneg_right (count_layer hd B i hiPos) (by positivity)
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_natCast (i : ℝ) (d - 1),
            ← Real.rpow_add (Nat.cast_pos.mpr hiPos), hExp, Real.rpow_natCast]
    _ ≤ ∑ _i ∈ Finset.Ioc 0 (n + 1), shellCount d * ((n : ℝ) + 1) ^ (j - 1) := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg i) ?_ _) hCount
      exact_mod_cast (Finset.mem_Ioc.mp hi).2
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      have hPow : ((n : ℝ) + 1) ^ (j - 1) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ j := by
        rw [← pow_succ, Nat.sub_add_cancel hj]
      rw [mul_comm ((n : ℝ) + 1), mul_assoc, hPow]

-- The minimum kernel value in the cube and its exact cardinality give the lower bound.
private theorem kernel_sum_box_ge {j : ℕ} (hjd : j ≤ d) {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ ((j : ℝ) - d) * r ^ j ≤
      ∑ x ∈ finiteBox (0 : Site d) ⌊r⌋₊, k j x := by
  let n := ⌊r⌋₊
  let B := finiteBox (0 : Site d) n
  have hrPos : 0 < r := zero_lt_one.trans_le hr
  have hFloor : (n : ℝ) ≤ r := Nat.floor_le hrPos.le
  have hFloorLt : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
  have hCard : r ^ d ≤ (B.card : ℝ) := by
    dsimp only [B]
    rw [card_finiteBox, Nat.cast_pow]
    refine pow_le_pow_left₀ hrPos.le ?_ d
    push_cast
    linarith only [hFloorLt, Nat.cast_nonneg (α := ℝ) n]
  have hTerm (x : Site d) (hx : x ∈ B) : (2 * r) ^ ((j : ℝ) - d) ≤ k j x := by
    have hxRad : (rad x : ℝ) ≤ n := Nat.cast_le.mpr (rad_le_of_mem_centeredBox hx)
    unfold k
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hxRad, hFloor, hr])
      (sub_nonpos.mpr (Nat.cast_le.mpr hjd))
  change _ ≤ ∑ x ∈ B, k j x
  calc
    _ = r ^ d * (2 * r) ^ ((j : ℝ) - d) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hrPos.le,
        ← mul_assoc, mul_comm (r ^ d), mul_assoc,
        ← Real.rpow_natCast r d, ← Real.rpow_add hrPos,
        show (d : ℝ) + ((j : ℝ) - d) = j by ring, Real.rpow_natCast]
    _ ≤ (B.card : ℝ) * (2 * r) ^ ((j : ℝ) - d) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = ∑ _x ∈ B, (2 * r) ^ ((j : ℝ) - d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hTerm

private theorem volume_comparison {A : SpreadWgt d R → Set (Site d)}
    (hA : ∀ x, MeasurableSet {ω | x ∈ A ω}) {j : ℕ} (hj : 1 ≤ j) (hjd : j ≤ d)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ∀ x, c * k j x ≤ (spreadLaw d R).real {ω | x ∈ A ω} ∧
      (spreadLaw d R).real {ω | x ∈ A ω} ≤ C * k j x) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 1 ≤ r →
      let V := ∫ ω, ((A ω ∩ box 0 ⌊r⌋₊).ncard : ℝ) ∂spreadLaw d R
      a * r ^ j ≤ V ∧ V ≤ b * r ^ j := by
  have hShell : 0 < shellCount d := by
    have hd : 0 < d := hj.trans hjd
    unfold shellCount
    positivity
  refine ⟨c * (2 : ℝ) ^ ((j : ℝ) - d), by positivity,
    C * (shellCount d * (2 : ℝ) ^ j), by positivity, fun r hr => ?_⟩
  dsimp only
  rw [integral_box_ncard hA]
  constructor
  · rw [mul_assoc]
    calc
      _ ≤ c * ∑ x ∈ finiteBox (0 : Site d) ⌊r⌋₊, k j x :=
        mul_le_mul_of_nonneg_left (kernel_sum_box_ge hjd hr) hc.le
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => (bounds x).1
  · have hFloor := Nat.floor_le (zero_le_one.trans hr)
    calc
      _ ≤ C * ∑ x ∈ finiteBox (0 : Site d) ⌊r⌋₊, k j x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => (bounds x).2
      _ ≤ C * (shellCount d * ((⌊r⌋₊ : ℝ) + 1) ^ j) :=
        mul_le_mul_of_nonneg_left (kernel_sum_box_le hj hjd) hC.le
      _ ≤ C * (shellCount d * (2 * r) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith only [hFloor, hr]) j) hShell.le) hC.le
      _ = _ := by rw [mul_pow, ← mul_assoc (shellCount d), ← mul_assoc C]

/-- Summing the two-point comparisons gives both volume comparisons under the criterion. -/
theorem corVolume_proved :
    paperLemPercolationInputs → paperLemUnusedLabels → ForestMeetingInput → paperCorVolume := by
  intro percolation unusedLabels meeting
  have transfer := prefixTransfer_of_inputs (weakEscape_proved referenceExits_proved)
    targetManyEdges_proved targetFewEdges_proved
  have moments := exactMoment_of_lemmas transfer (prefixEnergy_of_inputs percolation flaggedCubes_proved)
    (targetDensity_proved percolation (localTests_proved percolation))
  have point := propPoint_of_inputs moments exploration_proved
    (prefixRadius_of_inputs percolation (clusterTests_of_inputs percolation moments))
    (dyadicDensity_of_exploration_and_radius exploration_proved moments) (local_proved percolation)
  have criterion := criterion_of_all_inputs point unusedLabels percolation meeting
    completedLaw_proved (completedLocation_proved percolation moments)
    (completedPrefix_proved percolation moments) twoSoftSets_proved oneSoftSet_proved
    (competing_of_percolationInputs percolation)
  intro d R mf
  have hd := mf.dim_gt_six
  obtain ⟨⟨c, hc, C, hC, bounds⟩, _⟩ := criterion d R mf
  obtain ⟨ci, hci, Ci, hCi, invasion⟩ := volume_comparison (d := d) (R := R) (j := 4)
    (A := fun ω => invasionSites ω 0) (measurableSet_invasionSites_mem 0)
    (by decide) (by omega) hc hC (fun x => (bounds x).1)
  obtain ⟨cf, hcf, Cf, _, forest⟩ := volume_comparison (d := d) (R := R) (j := 6)
    (A := fun ω => {x | Relation.ReflTransGen (forestAdj ω) 0 x})
    (fun x => measurableSet_forestEvent 0 x) (by decide) (by omega) hc hC (fun x => (bounds x).2)
  refine ⟨min ci cf, lt_min hci hcf, max Ci Cf, hCi.trans_le (le_max_left ..), fun r hr => ?_⟩
  have hi := invasion r hr
  have hf := forest r hr
  exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans hi.1,
      hi.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))⟩,
    ⟨(mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans hf.1,
      hf.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩⟩

end MSF.Highdim
