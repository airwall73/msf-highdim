module

public import C710.Proofs.LowGain

@[expose] public section

/-! Estimates on the scaled numerator and denominator. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}

def second (f : Site d → ℝ) := ∑' x, bracket x ^ 2 * |f x|

theorem raw_bound (hm : Moment f (9/4) 1) (hj : j ≤ 2) (i : Fin d) (k : Frequency d) :
    ‖raw f i k j‖ ≤ second f := by
  have h := raw_sum hm hj i k
  rw [← h.tsum_eq]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  apply h.summable.norm.tsum_le_tsum _ (second_mass hm)
  intro x
  rw [norm_mul,HY.unit_mode,mul_one,mult_norm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
    (coordinate_bound x i) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)) (abs_nonneg _)

theorem zero_error (hm : Moment f (9/4) 1) (k : Frequency d) :
    ‖fourier f k - fourier f 0‖ ≤ (d:ℝ) * frequencyNorm k * second f := by
  have h := (Lace.summable_series (finite_mass hm) k).hasSum.sub
    (Lace.summable_series (finite_mass hm) 0).hasSum
  have hr : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
  change ‖(∑' x, (f x:ℂ)*character k x) - (∑' x, (f x:ℂ)*character 0 x)‖ ≤ _
  rw [← h.tsum_eq,second,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans
    (h.summable.norm.tsum_le_tsum ?_ ((second_mass hm).mul_left _))
  intro x
  have hc : character 0 x = 1 := by simp [character]
  have ht : ‖character k x - 1‖ ≤ d * (frequencyNorm k * bracket x) :=
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := Symbol.phase k x)).trans
      ((Real.norm_eq_abs _).le.trans (phase_bound k x))
  rw [hc,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hu := pow_le_pow_right₀ (show 1 ≤ bracket x from le_add_of_nonneg_right (norm_nonneg _))
    (by decide : 1 ≤ 2)
  rw [pow_one] at hu
  apply (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans
  rw [← mul_assoc (d:ℝ),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

/-- D11, lines 395–397. The numerator contributes at least one power
at low orders. At high orders use the single-factor D08 bound. -/
theorem num_gain (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k P V, Point N F i L k (W k) P V → ∀ j ≤ d-2,
      ‖rel (frequencyNorm k) j (P j) - numModel a j‖ ≤ A * gain k (W k) := by
  have hn : 0 ≤ second N := tsum_nonneg fun x => by positivity
  let R := (d:ℝ)*Real.pi
  have hd' : (7:ℝ) ≤ d := by exact_mod_cast hd
  let A := d * second N + second N + R^2
  refine ⟨A,by unfold A; positivity,?_⟩
  intro k P V hp j hj
  have hr := hp.pos
  have hw := (hp.control 0).one
  have hg : 0 ≤ gain k (W k) := by unfold gain; positivity
  by_cases hz : j = 0
  · subst j
    rw [hp.nlow 0 (by omega),raw_zero]
    simp only [numModel,rel,pow_zero,one_mul,↓reduceIte,← h.mass]
    have hx := hp.power (x := 1) (by norm_num) (by linarith)
    rw [Real.rpow_one] at hx
    refine (zero_error h.mn k).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (by unfold A; linarith [sq_nonneg R]) hx hr.le
      (by unfold A; positivity)
  simp only [numModel,hz,↓reduceIte,sub_zero,rel,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr]
  by_cases hl : j ≤ 2
  · rw [hp.nlow j hl,mul_comm]
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hx := hp.power (x := j) (by linarith) (by exact_mod_cast (show j ≤ d by omega))
    rw [Real.rpow_natCast] at hx
    exact mul_le_mul ((raw_bound h.mn hl i k).trans
      (by unfold A; linarith [sq_nonneg R,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hn]))
      hx (by positivity) (by unfold A; positivity)
  have hx := hp.high hd ht (by omega) hj
  have hu : frequencyNorm k ≤ R := (frequency_le (by omega) _).trans
    (mul_le_mul_of_nonneg_left (radius hp.box) (by positivity))
  have ha : frequencyNorm k ^ 2 ≤ A := (pow_le_pow_left₀ hr.le hu _).trans
    (by unfold A; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hn])
  have hh := mul_le_mul ha hx (by positivity) (by unfold A; positivity)
  rw [← mul_assoc,Real.rpow_sub hr,Real.rpow_natCast,Real.rpow_two,
    mul_div_cancel₀ _ (by positivity)] at hh
  exact (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)).trans hh

end C710.Deconvolution.Endpt
