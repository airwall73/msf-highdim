module

public import Insertion.Losses
public import Insertion.TailBudget

@[expose] public section


/-! A11, lines 861–896. Exact certificates for both long-time terms
in all nine entries. The numerical bounds are in trillionths. -/

namespace C710.BallCount.Grid
open Finset

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Dimension 9, radius 3, time 540. -/
theorem heat9 (n : ℕ) (hn : n < 3) :
    errors 8 3 n (3) 540 ≤
      gaussianBudget 9 n (4169237/100000000) 540 + (1158:ℝ)⁻¹ * exponentialBudget n (68503/2000000) 540 107802344 := by
  have hm : degree (ballSteps (8+1) 3) = 1158 := degrees.2.2
  have hcounts : variance 8 3 0 = 74/193 ∧ pairs 8 3 = 162 := by
    have s0 : size 8 0 = 1 := by rw [size_formula]; decide
    have s1 : size 8 1 = 17 := by rw [size_formula]; decide
    have s2 : size 8 2 = 145 := by rw [size_formula]; decide
    rw [variance_formula, hm, pairs]
    norm_num [sum_range_succ, s0, s1, s2]
  have hc : 8477803/100000000 ≤ curvature 8 3 (3) := by
    rw [curvature, hcounts.1, le_div_iff₀ (by norm_num)]
    linarith [CosInterval.inner9]
  have hg : 68503/2000000 ≤ gap 8 3 (3) := by
    rw [gap, hm, hcounts.2]
    norm_num
    linarith [CosInterval.outer9]
  have he : (107802344:ℝ) ≤ Real.exp ((68503/2000000)*540) := by
    apply exp_lower (v := 115545997956078/10^14) (by norm_num) (by norm_num)
    · norm_num [sum_range_succ, timeWeight, Nat.factorial]
    · norm_num
  exact errors_le (by omega) (by norm_num) hm (by norm_num) hc
    (by norm_num) (by norm_num) (by norm_num) hg (by norm_num) he

theorem tails9 :
    errors 8 3 0 (3) 540 ≤ 294/10^12 ∧
    errors 8 3 1 (3) 540 ≤ 177519/10^12 ∧
    errors 8 3 2 (3) 540 ≤ 57964321/10^12 := by
  refine ⟨(heat9 0 (by decide)).trans ?_, (heat9 1 (by decide)).trans ?_,
    (heat9 2 (by decide)).trans ?_⟩ <;>
    norm_num [gaussianBudget, exponentialBudget, sum_range_succ, timeWeight, Nat.factorial]

/-- Dimension 8, radius 3, time 775. -/
theorem heat8 (n : ℕ) (hn : n < 3) :
    errors 7 3 n (51/20) 775 ≤
      gaussianBudget 8 n (2887777/100000000) 775 + (832:ℝ)⁻¹ * exponentialBudget n (2737269/100000000) 775 1633245005 := by
  have hm : degree (ballSteps (7+1) 3) = 832 := degrees.2.1
  have hcounts : variance 7 3 0 = 7/16 ∧ pairs 7 3 = 128 := by
    have s0 : size 7 0 = 1 := by rw [size_formula]; decide
    have s1 : size 7 1 = 15 := by rw [size_formula]; decide
    have s2 : size 7 2 = 113 := by rw [size_formula]; decide
    rw [variance_formula, hm, pairs]
    norm_num [sum_range_succ, s0, s1, s2]
  have hc : 12312931/100000000 ≤ curvature 7 3 (51/20) := by
    rw [curvature, hcounts.1, le_div_iff₀ (by norm_num)]
    linarith [CosInterval.inner8]
  have hg : 2737269/100000000 ≤ gap 7 3 (51/20) := by
    rw [gap, hm, hcounts.2]
    norm_num
    linarith [CosInterval.outer8]
  have he : (1633245005:ℝ) ≤ Real.exp ((2737269/100000000)*775) := by
    apply exp_lower (v := 118025802920966/10^14) (by norm_num) (by norm_num)
    · norm_num [sum_range_succ, timeWeight, Nat.factorial]
    · norm_num
  exact errors_le (by omega) (by norm_num) hm (by norm_num) hc
    (by norm_num) (by norm_num) (by norm_num) hg (by norm_num) he

theorem tails8 :
    errors 7 3 0 (51/20) 775 ≤ 153/10^12 ∧
    errors 7 3 1 (51/20) 775 ≤ 167058/10^12 ∧
    errors 7 3 2 (51/20) 775 ≤ 121430998/10^12 := by
  refine ⟨(heat8 0 (by decide)).trans ?_, (heat8 1 (by decide)).trans ?_,
    (heat8 2 (by decide)).trans ?_⟩ <;>
    norm_num [gaussianBudget, exponentialBudget, sum_range_succ, timeWeight, Nat.factorial]

/-- Dimension 7, radius 4, time 1136. -/
theorem heat7 (n : ℕ) (hn : n < 3) :
    errors 6 4 n (231/100) 1136 ≤
      gaussianBudget 7 n (1715453/100000000) 1136 + (2240:ℝ)⁻¹ * exponentialBudget n (70379/4000000) 1136 479203518 := by
  have hm : degree (ballSteps (6+1) 4) = 2240 := degrees.1
  have hcounts : variance 6 4 0 = 85/112 ∧ pairs 6 4 = 476 := by
    have s0 : size 6 0 = 1 := by rw [size_formula]; decide
    have s1 : size 6 1 = 13 := by rw [size_formula]; decide
    have s2 : size 6 2 = 85 := by rw [size_formula]; decide
    have s3 : size 6 3 = 377 := by rw [size_formula]; decide
    rw [variance_formula, hm, pairs]
    norm_num [sum_range_succ, s0, s1, s2, s3]
  have hc : 23804239/100000000 ≤ curvature 6 4 (231/100) := by
    rw [curvature, hcounts.1, le_div_iff₀ (by norm_num)]
    linarith [CosInterval.inner7]
  have hg : 70379/4000000 ≤ gap 6 4 (231/100) := by
    rw [gap, hm, hcounts.2]
    norm_num
    linarith [CosInterval.outer7]
  have he : (479203518:ℝ) ≤ Real.exp ((70379/4000000)*1136) := by
    apply exp_lower (v := 116900552163042/10^14) (by norm_num) (by norm_num)
    · norm_num [sum_range_succ, timeWeight, Nat.factorial]
    · norm_num
  exact errors_le (by omega) (by norm_num) hm (by norm_num) hc
    (by norm_num) (by norm_num) (by norm_num) hg (by norm_num) he

theorem tails7 :
    errors 6 4 0 (231/100) 1136 ≤ 253/10^12 ∧
    errors 6 4 1 (231/100) 1136 ≤ 439272/10^12 ∧
    errors 6 4 2 (231/100) 1136 ≤ 678648959/10^12 := by
  refine ⟨(heat7 0 (by decide)).trans ?_, (heat7 1 (by decide)).trans ?_,
    (heat7 2 (by decide)).trans ?_⟩ <;>
    norm_num [gaussianBudget, exponentialBudget, sum_range_succ, timeWeight, Nat.factorial]

end C710.BallCount.Grid
