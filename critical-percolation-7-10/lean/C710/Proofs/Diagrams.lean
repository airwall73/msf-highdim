module

public import C710.Proofs.Coupling
public import C710.Proofs.Numeric

@[expose] public section


/-! Nonnegative convolution identities, with no summability assumption at criticality. -/

namespace C710.Diagrams

open Numeric Coupling
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q : unitInterval}

theorem conv_mono {f f' g g' : PositiveKernel d} (hf : f ≤ f') (hg : g ≤ g') :
    conv f g ≤ conv f' g' :=
  fun _ => ENNReal.tsum_le_tsum fun _ => mul_le_mul' (hf _) (hg _)

theorem pow_mono {f g : PositiveKernel d} (h : f ≤ g) (n : ℕ) : convPow f n ≤ convPow g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact conv_mono ih h

theorem conv_comm (f g : PositiveKernel d) : conv f g = conv g f := by
  funext x
  unfold conv
  rw [← (Equiv.subLeft x).tsum_eq (fun y => g y * f (x - y))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem conv_assoc (f g h : PositiveKernel d) : conv (conv f g) h = conv f (conv g h) := by
  funext x
  simp only [conv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro u
  rw [← (Equiv.addLeft u).tsum_eq (fun y => f u * g (y - u) * h (x - y))]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, ← sub_sub, mul_assoc]

theorem conv_scale (a : ℝ≥0∞) (f g : PositiveKernel d) :
    conv (fun x => a * f x) g = fun x => a * conv f g x := by
  funext x
  simp only [conv, mul_assoc, ENNReal.tsum_mul_left]

theorem tau_mono (hp : p ≤ q) : positiveTau S p ≤ positiveTau S q :=
  fun x => ENNReal.ofReal_le_ofReal (Coupling.tau_mono S hp x)

/-- Lines 108–112 and 820. Move the step to the left of the full triple convolution. -/
theorem v_eq (S : Set (Site d)) (p : unitInterval) :
    vDiagram S p = ENNReal.ofReal (z S p) *
      ⨆ x, conv (positiveStep S) (convPow (positiveTau S p) 3) x := by
  unfold vDiagram smeared
  rw [conv_scale, conv_assoc, conv_comm (positiveTau S p) (convPow (positiveTau S p) 2),
    ENNReal.mul_iSup]
  rfl

/-- NB7, line 846. Monotonicity of the actual two-point function bounds both diagrams
by their critical versions with the origin term restored. -/
theorem critical_comparison (p : unitInterval) (hp : p ≤ pc nnSteps) :
    vDiagram nnSteps p ≤ openTriangle ∧ tDiagram nnSteps p ≤ 1 + barTriangle := by
  have h3 := pow_mono (tau_mono (S := nnSteps) hp) 3
  constructor
  · rw [v_eq, openTriangle]
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      have hm : degree nnSteps = 20 := by
        rw [nnSteps, degree_eq_count, radius_one_count]
      rw [z, hm, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (show (p : ℝ) ≤ (pc nnSteps : ℝ) from hp)
        (by norm_num)
    exact iSup_mono fun x => conv_mono le_rfl h3 x
  · refine iSup_le fun x => (h3 x).trans ?_
    have hs : convPow (positiveTau nnSteps (pc nnSteps)) 3 x -
        (if x = 0 then 1 else 0 : ℝ≥0∞) ≤ barTriangle :=
      le_iSup (fun y => convPow (positiveTau nnSteps (pc nnSteps)) 3 y -
        (if y = 0 then 1 else 0 : ℝ≥0∞)) x
    exact (tsub_le_iff_left.mp hs).trans (add_le_add_left (by split <;> simp) _)

/-- NB, lines 846–850. With NB7 proved, NB6 suffices for the uniform 0.811 block bound. -/
theorem nn_block_of_critical
    (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000)) :
    ∀ p ≤ pc nnSteps, blockBound nnSteps p nnCeiling :=
  nn_blockBound hB hV critical_comparison

end C710.Diagrams
