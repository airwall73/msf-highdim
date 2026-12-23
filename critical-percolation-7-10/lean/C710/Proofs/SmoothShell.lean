module

public import C710.Proofs.InteriorInputs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section


/-! A concrete smooth cutoff and its first derivative for the endpoint argument. -/

noncomputable section
namespace C710.Deconvolution

open Real Set Filter
open scoped Topology

variable {d : ℕ} {L : ℝ} {k : Frequency d}

def param (L : ℝ) (k : Frequency d) := ((L * frequencyNorm k)^2 - 1) / 3

def shell (L : ℝ) : Set (Frequency d) := {k | param L k ∈ Icc (0 : ℝ) 1}

/-- D13, lines 401–404. This is the closed annulus of radii δ and 2δ,
written with inverse scale L=1/δ. -/
theorem mem_shell (hL : 0 < L) :
    k ∈ shell L ↔ 1/L ≤ frequencyNorm k ∧ frequencyNorm k ≤ 2/L := by
  have ht : 0 ≤ L * frequencyNorm k := mul_nonneg hL.le (Real.sqrt_nonneg _)
  rw [div_le_iff₀ hL,le_div_iff₀ hL,mul_comm (frequencyNorm k)]
  change 0 ≤ ((L * frequencyNorm k)^2 - 1) / 3 ∧
    ((L * frequencyNorm k)^2 - 1) / 3 ≤ 1 ↔ _
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> nlinarith

theorem continuous_param (L : ℝ) : Continuous (param (d := d) L) := by
  unfold param frequencyNorm
  fun_prop

theorem shell_measurable (d : ℕ) (L : ℝ) : MeasurableSet (shell (d := d) L) :=
  measurableSet_Icc.preimage (continuous_param L).measurable

/-- WEAK, lines 401–405. Smooth cutoff equal to one off the ball of
radius 2/L and zero on the ball of radius 1/L. -/
def smooth (d : ℕ) : Cutoff d where
  χ L k := smoothTransition (param L k)
  cont L := smoothTransition.continuous.comp (continuous_param L)
  bound _ _ _ _ := by rw [abs_of_nonneg (smoothTransition.nonneg _)]; exact smoothTransition.le_one _
  inner L hL k _ h := by
    have h₀ : 0 < L := by linarith
    have hx := (le_div_iff₀ h₀).mp h
    apply smoothTransition.zero_of_nonpos
    unfold param
    have ht := mul_nonneg h₀.le (show 0 ≤ frequencyNorm k from Real.sqrt_nonneg _)
    nlinarith [sq_le_sq₀ ht zero_le_one |>.mpr (by linarith)]
  outer L hL k _ h := by
    have h₀ : 0 < L := by linarith
    have hx := (div_le_iff₀ h₀).mp h
    apply smoothTransition.one_of_one_le
    unfold param
    nlinarith [show 2 ≤ L * frequencyNorm k by linarith]

def slope (i : Fin d) (L : ℝ) (k : Frequency d) :=
  deriv smoothTransition (param L k) * (L^2 * (2*k i) / 3)

theorem slope_continuous (i : Fin d) (L : ℝ) : Continuous (slope i L) := by
  have hc := (@smoothTransition.contDiff 1).continuous_deriv le_rfl
  exact (hc.comp (continuous_param L)).mul (by fun_prop)

/-- WEAK, lines 401–405. Only a first derivative of the cutoff is
needed in the successive first-order tests. -/
theorem slope_deriv (i : Fin d) (L : ℝ) (k : Frequency d) :
    HasDerivAt (fun t : ℝ => (smooth d).χ L (k + Pi.single i t)) (slope i L k) 0 := by
  let c := ∑ j, k j ^ 2
  have he (t : ℝ) : param L (k + Pi.single i t) =
      (L^2 * (c - k i ^ 2 + (k i + t)^2) - 1) / 3 := by
    unfold param frequencyNorm
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    unfold c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => k j ^ 2) (Finset.mem_univ i)]
    have h (j : Fin d) (hj : j ∈ Finset.univ.erase i) :
        (k + Pi.single i t : Frequency d) j ^ 2 = k j ^ 2 := by simp [(Finset.mem_erase.mp hj).1]
    rw [Finset.sum_congr rfl h,Pi.add_apply,Pi.single_eq_same]
    ring
  have hp : HasDerivAt (fun t : ℝ => param L (k + Pi.single i t)) (L^2 * (2*k i) / 3) 0 := by
    simp_rw [he]
    convert ((((((hasDerivAt_id' (0:ℝ)).const_add (k i)).pow 2).const_add
      (c-k i ^ 2)).const_mul (L^2)).sub_const 1).div_const 3 using 1
    norm_num
  have hh := (@smoothTransition.contDiff 1).differentiable (by decide)
  have ht := (hh _).hasDerivAt.comp 0 hp
  simpa only [Function.comp_def,Pi.single_zero,add_zero] using! ht

end C710.Deconvolution
