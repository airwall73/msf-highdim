module

public import C710.Proofs.Samples

@[expose] public section


/-! Low Fourier derivatives without truncation. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}

def raw (f : Site d → ℝ) (i : Fin d) (k : Frequency d) (j : ℕ) :=
  ∑' x, multiplier i j f x * character k x

theorem raw_zero (f : Site d → ℝ) (i : Fin d) (k : Frequency d) :
    raw f i k 0 = fourier f k := by simp [raw,multiplier,fourier]

theorem mult_norm (f : Site d → ℝ) (i : Fin d) (j : ℕ) (x : Site d) :
    ‖multiplier i j f x‖ = |(x i:ℝ)|^j * |f x| := by
  rw [multiplier,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
    ← Complex.ofReal_intCast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_comm]

theorem raw_sum (hm : Moment f (9/4) 1) (hj : j ≤ 2) (i : Fin d) (k : Frequency d) :
    HasSum (fun x => multiplier i j f x * character k x) (raw f i k j) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (second_mass hm)
  intro x
  rw [norm_mul,HY.unit_mode,mul_one,mult_norm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
    (coordinate_bound x i) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)) (abs_nonneg _)

/-- D11–D12, lines 393–401. The three absolute series are the limits
of the low truncation derivatives everywhere, including the origin. -/
theorem low_limit (hm : Moment f (9/4) 1) (hj : j ≤ 2) (i : Fin d) (k : Frequency d) :
    Tendsto (fun L => poly f i j L k) atTop (𝓝 (raw f i k j)) :=
  (show Tendsto _ atTop _ from raw_sum hm hj i k).comp (box_limit d)

theorem zero_first (hm : Moment f (9/4) 1) (he : ∀ x, f (-x) = f x) (i : Fin d) :
    raw f i 0 1 = 0 := by
  apply tendsto_nhds_unique (low_limit hm (by decide : 1 ≤ 2) i 0)
  have hh (L) : poly f i 1 L 0 = 0 := by
    simpa [poly,series,character] using first_zero he i L
  simp [hh]

end C710.Deconvolution.Endpt
