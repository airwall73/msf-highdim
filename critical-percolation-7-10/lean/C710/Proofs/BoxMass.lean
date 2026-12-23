module

public import C710.Proofs.BoxKernel
public import C710.Proofs.Reduction

@[expose] public section


/-! Integrating the subcritical infrared majorant against a finite tent. -/

noncomputable section
namespace C710.Tails

open MeasureTheory Finset
open scoped ENNReal

variable {d : ℕ} {L C : ℝ} {S : Set (Site d)} {p : unitInterval}

/-- T02, lines 132–135. The singular part localized to the unit ball. -/
def localPower (k : Frequency d) : ℝ :=
  (Metric.ball 0 1).indicator (fun t => (‖t‖^2)⁻¹) k

/-- T02, lines 132–135. Nonnegativity of the localized singularity. -/
theorem local_nonneg (k : Frequency d) : 0 ≤ localPower k :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

/-- T02, lines 132–135. Local integrability at the origin. -/
theorem local_integrable (hd : 7 ≤ d) : Integrable (localPower (d := d)) volume := by
  have hi : IntegrableOn (fun k : Frequency d => (‖k‖^2)⁻¹) (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (2 : ℝ))
      (by simp [Frequency]; omega) ?_ ?_ ?_
    · rw [show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]; exact_mod_cast (show 2 < d by omega)
    · exact Filter.Eventually.of_forall fun k => by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, one_mul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  exact hi.integrable_indicator measurableSet_ball

/-- T02, line 135. Normalized integral of the unit singularity. -/
def localMass (d : ℕ) : ℝ :=
  ((ENNReal.ofReal ((2 * Real.pi)^d))⁻¹).toReal * ∫ k : Frequency d, localPower k

/-- T02, line 135. The local singularity at scale 1/L has volume factor L⁻ᵈ. -/
theorem scale (hd : 7 ≤ d) (hl : 0 < L) :
    Integrable (fun k => localPower (L • k)) (torusMeasure d) ∧
    (∫ k, localPower (L • k) ∂torusMeasure d) ≤ localMass d / L^d := by
  have hi := (local_integrable hd).comp_smul hl.ne'
  constructor
  · exact hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  rw [torusMeasure, integral_smul_measure, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => local_nonneg _))
    ENNReal.toReal_nonneg).trans ?_
  rw [Measure.integral_comp_smul_of_nonneg volume localPower L (hR := hl.le), smul_eq_mul, localMass,
    show Module.finrank ℝ (Frequency d) = d by simp [Frequency]]
  exact le_of_eq (by ring)

/-- T02, line 135. Split the integrand at 1/L. On the small ball use
the volume ceiling, and elsewhere keep the exact squared Fourier weight. -/
theorem split_scale (hl : 0 < L) (hC : 0 < C) {k : Frequency d}
    {t w V : ℝ} (ht : t ≤ C / ‖k‖^2) (hw : 0 ≤ w) (hv : w ≤ V) :
    t*w^2 ≤ C * L^2 * (w^2 + V^2 * localPower (L • k)) := by
  by_cases hh : L • k ∈ Metric.ball (0 : Frequency d) 1
  · rw [localPower, Set.indicator_of_mem hh, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
    refine le_trans (mul_le_mul ht (pow_le_pow_left₀ hw hv 2) (sq_nonneg _) (by positivity)) ?_
    rw [mul_pow, mul_inv]
    have he : C/‖k‖^2 * V^2 = C*L^2 * (V^2 * ((L^2)⁻¹*(‖k‖^2)⁻¹)) := by
      rw [show C*L^2 * (V^2 * ((L^2)⁻¹*(‖k‖^2)⁻¹)) =
        (C/‖k‖^2 * V^2) * (L^2 * (L^2)⁻¹) by ring,
        mul_inv_cancel₀ (pow_ne_zero _ hl.ne'), mul_one]
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg w)) (by positivity)
  rw [localPower, Set.indicator_of_notMem hh, mul_zero, add_zero]
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hl, not_lt] at hh
  have hk : 0 < ‖k‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hh) hl.le
  apply mul_le_mul_of_nonneg_right (ht.trans _) (sq_nonneg _)
  rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_right hC.le (one_le_pow₀ hh)

/-- T02, line 135. Integrate the two regions using the exact energy in
the outer region and the scaled unit-ball integral at the origin. -/
theorem tent_integral (hd : 7 ≤ d) (hl : 0 < L) (hC : 0 < C)
    (hf : fourierBound S p C) (hs : Summable (tau S p)) (m : ℕ) :
    let V := (2*(m : ℝ)+1)^d
    (∫ k, ‖fourier (tau S p) k‖ * ‖fourier (window m) k‖^2 ∂torusMeasure d) ≤
      C*L^2 * (V + V^2 * (localMass d / L^d)) := by
  intro V
  obtain ⟨hi,hb⟩ := scale hd hl
  have ht := Inversion.continuous_fourier hs
  have hw := Inversion.continuous_fourier (window_sum d m)
  have hn := Torus.integrable_continuous (show Continuous fun k : Frequency d => ‖fourier (window m) k‖^2
    from hw.norm.pow 2)
  have hh := ((hn.add (hi.const_mul (V^2))).const_mul (C*L^2))
  refine (integral_mono_ae (Torus.integrable_continuous (ht.norm.mul (hw.norm.pow 2)))
    hh ?_).trans ?_
  · filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
    exact split_scale hl hC (Marked.zeroth hd hC hf hk.1 hk.2) (norm_nonneg _) (window_max m k)
  simp only [Pi.add_apply, integral_const_mul, integral_add hn (hi.const_mul (V^2)), window_energy]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) (by positivity)

/-- T02, lines 132–135. Cancel the volume of the inner cube. The
integer rounding and both powers of the outer volume are explicit. -/
theorem volume_cancel (hd : ℕ) (hL : 8 ≤ L) (hC : 0 < C) (m : ℕ)
    (hm : (m : ℝ) ≤ L+1) {A J : ℝ}
    (hA : A * (2*(m : ℝ)+1)^hd ≤ C*L^2 * ((2*↑(2*m : ℕ)+1 : ℝ)^hd +
      ((2*↑(2*m : ℕ)+1 : ℝ)^hd)^2 * (J / L^hd))) :
    A ≤ C * (2:ℝ)^hd * (1 + 9^hd * |J|) * L^2 := by
  let V := (2*↑(2*m : ℕ)+1 : ℝ)^hd
  let U := (2*(m : ℝ)+1)^hd
  have hl : 0 < L := by linarith
  have hv : 0 ≤ V := by unfold V; positivity
  have hu : 0 < U := by unfold U; positivity
  have he : V ≤ 2^hd * U := by
    unfold V U
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hf : V ≤ 9^hd * L^hd := by
    unfold V
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hi : V * (J / L^hd) ≤ 9^hd * |J| := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_right_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self J) hv).trans
      (mul_le_mul_of_nonneg_right hf (abs_nonneg _))
  apply (mul_le_mul_iff_left₀ hu).mp
  refine hA.trans ?_
  change C*L^2 * (V + V^2 * (J / L^hd)) ≤ _
  rw [show V + V^2 * (J / L^hd) = V * (1 + V * (J/L^hd)) by ring]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) hv) (by positivity : 0 ≤ C*L^2)) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 1 + 9^hd * |J|)) (by positivity)) (le_of_eq (by ring))

/-- T02, lines 132–135. The exact O(L²) box estimate under IF and
LEXP. The finite tent replaces Poisson summation in this derivation. -/
theorem box_mass (hd : 7 ≤ d) (h : Admissible S) (hs : Marked.SubcriticalSum S)
    {a : unitInterval} {ρ : ℝ≥0∞} (hw : Criterion.Window S a C ρ) : Criterion.BoxMass S a := by
  refine ⟨C * (2:ℝ)^d * (1 + 9^d * |localMass d|), fun q hq hq' L hL s hsite => ?_⟩
  have hm := Symbol.card_pos h.finite (Criterion.steps_exist (by omega) h)
  have ht := hs q (mul_lt_mul_of_pos_left hq' hm)
  have hl : 0 < L := by linarith
  let m := ⌈L⌉₊
  have h₁ : (m : ℝ) ≤ L+1 := (Nat.ceil_lt_add_one hl.le).le
  apply volume_cancel d hL hw.positive m h₁
  exact (mass_integral ht (fun _ => measureReal_nonneg) m s
    (fun _ hx => (hsite _ hx).trans (Nat.le_ceil _))).trans
      (tent_integral hd hl hw.positive (hw.bounds _ hq hq').1 ht (2*m))

end C710.Tails
