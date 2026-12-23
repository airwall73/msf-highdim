module

public import C710.Proofs.Diagrams
public import C710.Proofs.Interval

@[expose] public section


/-! Starting estimates of §4.1 and the final endpoint in §4.4. -/

noncomputable section
namespace C710.StartingPoint

open Numeric Diagrams C710.Interval Filter
open scoped ENNReal Topology

/-- Lines 534 and 919. The two exact fractions as bond parameters. -/
def start : unitInterval := ⟨pTwo, by constructor <;> norm_num [pTwo]⟩
def earlier : unitInterval := ⟨pStar, by constructor <;> norm_num [pStar]⟩

/-- Lines 524 and 935. Keep the susceptibility in the extended nonnegative reals
until the upper bound in B04 has given finiteness. -/
def susceptibility (p : unitInterval) : ℝ≥0∞ := ∑' x, positiveTau nnSteps p x

/-- N10, line 554. B04, the upper-bound form of B11 and the B22 budget imply
p_* < p₂ < p_c and χ(p₂) ≥ χ(p_*) > 153.59 by B23 and the coupling. -/
theorem start_bounds (hpc : start < pc nnSteps) (hfin : susceptibility start ≠ ⊤)
    {budget : ℝ} (hB11 : ∀ b ≥ budget,
      20 * pStar - b ≤ rejectionCoeff b * ((susceptibility earlier).toReal - 1))
    (hB22 : budget < budgetCeiling) :
    earlier < start ∧ start < pc nnSteps ∧
      15359 / 100 < (susceptibility earlier).toReal ∧
      (susceptibility earlier).toReal ≤ (susceptibility start).toReal := by
  have h : earlier < start := pStar_lt_pTwo
  exact ⟨h, hpc, susceptibility_gt hB11 hB22, ENNReal.toReal_mono hfin
    (ENNReal.tsum_le_tsum (Diagrams.tau_mono h.le))⟩

/-- Line 557. C = G is the sum of all nearest-neighbour simple-walk kernels. -/
def walkGreen : PositiveKernel 10 :=
  fun x => ∑' n : ℕ, convPow (positiveStep nnSteps) n x

/-- Lines 557–561. Before evaluating the bridge sum, the first line alone carries |x|². -/
def walkDiagram (n l : ℕ) : PositiveKernel 10 :=
  conv (conv (fun x => ENNReal.ofReal (euclidean x ^ 2) * walkGreen x)
    (convPow walkGreen n)) (convPow (positiveStep nnSteps) l)

theorem conv_scale_both {d : ℕ} (a b : ℝ≥0∞) (f g : PositiveKernel d) :
    conv (fun x => a * f x) (fun x => b * g x) = fun x => (a * b) * conv f g x := by
  rw [conv_scale, conv_comm f, conv_scale, conv_comm g f]
  simp only [mul_assoc]

theorem pow_scale {d : ℕ} (a : ℝ≥0∞) (f : PositiveKernel d) (n : ℕ) :
    convPow (fun x => a * f x) n = fun x => a ^ n * convPow f n x := by
  induction n with
  | zero => simp [convPow]
  | succ n ih =>
    rw [convPow, ih, conv_scale_both]
    simp only [convPow, pow_succ]

/-- N11, lines 557–561. The N09 pointwise estimate supplies one α per τ-line,
including the distinguished line with a squared displacement. -/
theorem weighted_start
    (hN09 : ∀ x, positiveTau nnSteps start x ≤ ENNReal.ofReal alpha * walkGreen x)
    (n l : ℕ) (x : Site 10) :
    W start n l x ≤ (ENNReal.ofReal alpha) ^ (n + 1) * walkDiagram n l x := by
  let a := ENNReal.ofReal alpha
  let D : PositiveKernel 10 := fun y => ENNReal.ofReal (euclidean y ^ 2) * walkGreen y
  have hw : (fun y => ENNReal.ofReal (euclidean y ^ 2) * positiveTau nnSteps start y)
      ≤ (fun y => a * D y) := by
    intro y
    dsimp [D]
    rw [mul_left_comm a]
    exact mul_le_mul' le_rfl (hN09 y)
  have hp : convPow (positiveTau nnSteps start) n ≤ fun y => a ^ n * convPow walkGreen n y := by
    rw [← pow_scale]
    exact pow_mono hN09 n
  have h := conv_mono (conv_mono hw hp) (le_refl (convPow (positiveStep nnSteps) l)) x
  rw [conv_scale_both, conv_scale, ← pow_succ'] at h
  exact h

/-- P17, lines 805–808. The strict test also excludes equality at criticality.
The P16 Fourier bound and R20 supply the reciprocal estimate only below p_c. -/
theorem critical_window (hB04 : start < pc nnSteps)
    (hR19 : walkIntegral nnSteps 4 < 405 / 1000) {χ : ℝ → ℝ}
    (hsub : ∀ p ∈ Set.Icc pTwo (pTwo + width / 20), p < (pc nnSteps : ℝ) →
      ReciprocalEstimate χ (125 / 100) (walkIntegral nnSteps 4) p) :
    pTwo < (pc nnSteps : ℝ) ∧ (pc nnSteps : ℝ) < pTwo + width / 20 ∧
      pTwo + width / 20 < 53146 / 10 ^ 6 := by
  refine ⟨hB04, ?_, by norm_num [pTwo, width]⟩
  by_contra! hpc
  have hneg := lengthTest_125.2 (125 / 100) (405 / 1000) (by norm_num) le_rfl le_rfl
  have hcont : Continuous (reciprocalBound (125 / 100) (405 / 1000)) := by
    unfold reciprocalBound
    fun_prop
  have hlt : ∀ᶠ y in 𝓝[<] width, reciprocalBound (125 / 100) (405 / 1000) y < 0 :=
    (hcont.continuousWithinAt (x := width)).eventually (gt_mem_nhds hneg)
  have hpos : ∀ᶠ y in 𝓝[<] width, 0 < y :=
    (lt_mem_nhds (by norm_num [width] : 0 < width)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, htest, hy, hy'⟩ := (hlt.and (hpos.and self_mem_nhdsWithin)).exists
  change y < width at hy'
  let p := pTwo + y / 20
  have hb : p < pTwo + width / 20 := by unfold p; linarith
  have hl : pTwo ≤ p := by unfold p; linarith
  have hR20 := hsub p ⟨hl, hb.le⟩ (hb.trans_le hpc)
  have hu : y ≤ 20 * (p - pTwo) := by unfold p; linarith
  exact (length_lt hR20 (by norm_num) (le_refl (125 / 100 : ℝ)) hR19.le hy.le
    (lengthTest_of (hb.trans lengthTest_125.1) htest)).not_ge hu

end C710.StartingPoint
