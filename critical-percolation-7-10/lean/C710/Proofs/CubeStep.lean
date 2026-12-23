module

public import C710.Proofs.Walk

@[expose] public section


/-! The two marked steps of §3, including the cube comparison at z = 1. -/

noncomputable section
namespace C710.CubeStep

open Diagrams Spread Inversion Numeric MeasureTheory
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- LEXP (lines 450–453 and 503–504) gives summability below criticality.
The other field is the pointwise form of the S02 bootstrap hypothesis
g₂ ≤ K on the regular frequencies of line 443. -/
structure Regular (S : Set (Site d)) (p : unitInterval) (K : ℝ) : Prop where
  summable : Summable (tau S p)
  g₂ : ∀ k ∈ torusBox d, k ≠ 0 →
    ‖((1 - stepSymbol S k : ℝ) : ℂ) * fourier (tau S p) k‖ ≤ K

/-- Lines 450–453 and 485. The absolute g₂ bound suffices for the unscaled
two-step estimate, without requiring any sign of the Fourier transform. -/
theorem unscaled {n : ℕ} (hd : 2 * n < d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) {K : ℝ} (hr : Regular S p K) (x : Site d) :
    conv (convPow (positiveStep S) 2) (convPow (positiveTau S p) n) x ≤
      ENNReal.ofReal (K ^ n * walkIntegral S n) := by
  rw [pow_two, (represents_walk h hr.summable n).coeff]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  unfold inverseCoeff walkIntegral
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((Torus.walk_integrable h.finite hu hd).const_mul _)
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have hg := Symbol.gap_pos h.finite hu hk.1 hk.2
  have hb := hr.g₂ k hk.1 hk.2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg, mul_comm] at hb
  have ht := (le_div_iff₀ hg).mpr hb
  have hc : ‖character (-k) x‖ = 1 := by simp [character, Complex.norm_exp]
  rw [norm_mul, hc, mul_one, norm_mul, norm_pow, norm_pow, ← Walk.real_step h,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht n)
    (sq_nonneg _)).trans (le_of_eq (by rw [div_eq_mul_inv, mul_pow]; ring))

/-- Line 485. The supremum is restricted to the step set. -/
def neighbourCost (S : Set (Site d)) (p : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal (z S p) * ⨆ x ∈ S, smeared S p x

/-- S09, line 485. Two iterations cost z²η + z³ K e₁ for the outer z
times the neighbour supremum. -/
theorem iterate (h : Admissible S) (hne : S.Nonempty) (p : unitInterval)
    {K : ℝ} (hk : 0 ≤ K) (hb : ∀ x,
      conv (convPow (positiveStep S) 2) (positiveTau S p) x ≤
        ENNReal.ofReal (K * walkIntegral S 1)) :
    neighbourCost S p ≤ ENNReal.ofReal (z S p ^ 2 * (1 / degree S : ℝ) +
      z S p ^ 3 * K * walkIntegral S 1) := by
  have hz : 0 ≤ z S p := mul_nonneg (Nat.cast_nonneg _) p.property.1
  have hi := integral_nonneg h.finite hne 1
  unfold neighbourCost
  rw [ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun _ => ?_
  have hh := Walk.iterate_once h p 1 x
  rw [Spread.pow_one] at hh
  have ht := hh.trans (add_le_add (step_le S x) (mul_le_mul' le_rfl (hb x)))
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl ht)).trans ?_
  rw [← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_mul hz]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- S09, line 485. The general two-step inequality on the bootstrap interval. -/
theorem bootstrap (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S) (hd : 2 < d)
    {K : ℝ} (hk : 0 ≤ K) (hr : Regular S p K) :
    neighbourCost S p ≤ ENNReal.ofReal (z S p ^ 2 * (1 / degree S : ℝ) +
      z S p ^ 3 * K * walkIntegral S 1) := by
  apply iterate h ⟨_, hu ⟨0, by omega⟩⟩ p hk
  intro x
  simpa only [Spread.pow_one, _root_.pow_one] using unscaled (n := 1) hd h hu hr x

theorem cube_units (i : Fin d) : Pi.single i 1 ∈ cubeSteps d := by
  refine ⟨fun he => by simpa using congrFun he i, fun j => ?_⟩
  by_cases hj : j = i <;> simp [hj]

/-- S09, line 485. At z = 1 the cube comparison is n₀ = η + e₁. -/
theorem initial (hd : 7 ≤ d) (hz : z (cubeSteps d) p = 1) :
    neighbourCost (cubeSteps d) p ≤ ENNReal.ofReal
      (1 / (degree (cubeSteps d) : ℝ) + walkIntegral (cubeSteps d) 1) := by
  have h := Geometry.cube_admissible d
  have hh (x) := Walk.at_one h cube_units (by omega) hz x
  simpa [hz] using iterate h ⟨_, cube_units ⟨0, by omega⟩⟩ p
    (zero_le_one : (0 : ℝ) ≤ 1) (by simpa using hh)

/-- S09, line 485. With K₁ = 1.01 and K₂ = 1.09 the same cost is at most
K₁²K₂ n₁, with n₁ = η/K₂ + K₁ e₁ exactly as used in COMP. -/
theorem continuation (hd : 7 ≤ d) (hz : z (cubeSteps d) p ≤ 101 / 100)
    (hr : Regular (cubeSteps d) p (109 / 100)) :
    neighbourCost (cubeSteps d) p ≤ ENNReal.ofReal
      ((101 / 100) ^ 2 * (109 / 100) * ((1 / (degree (cubeSteps d) : ℝ)) / (109 / 100) +
        (101 / 100) * walkIntegral (cubeSteps d) 1)) := by
  have h := Geometry.cube_admissible d
  have hi := integral_nonneg h.finite ⟨_, cube_units ⟨0, by omega⟩⟩ 1
  have hz' : 0 ≤ z (cubeSteps d) p := mul_nonneg (Nat.cast_nonneg _) p.property.1
  refine (bootstrap h cube_units (by omega) (by norm_num) hr).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (101 / 100) ^ 2 * (1 / (degree (cubeSteps d) : ℝ)) +
        (101 / 100) ^ 3 * (109 / 100) * walkIntegral (cubeSteps d) 1 := by gcongr
    _ = _ := by ring

end C710.CubeStep
