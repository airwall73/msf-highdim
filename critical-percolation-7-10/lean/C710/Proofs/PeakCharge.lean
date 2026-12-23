module

public import C710.Proofs.LevelSplit

@[expose] public section


/-! A summable family of majorants of the weighted transform, d ≥ 7. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

open Tails

/-- D03, lines 342–346. The scaled peak from T03 contains the full
fourth-order singularity up to a fixed multiple of the inverse scale. -/
theorem peak_four {k : Frequency d} (ht : 0 < t) (hk : t*‖k‖ ≤ 4) :
    (‖k‖^4)⁻¹ ≤ peak t 0 k := by
  have hb : t • k ∈ Metric.ball (0 : Frequency d) 6 := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    linarith
  rw [peak,add_zero,profile,Set.indicator_of_mem hb,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht,mul_pow,mul_inv,mul_add,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_mul]
  apply le_add_of_nonneg_right
  split <;> positivity

def charge (f : Site d → ℝ) (M t : ℝ) (k : Frequency d) :=
  ((M+1)*t^17) * peak (t^6) 0 k +
    (16^4*t^7) * ‖fourier (small f t) k‖^2

theorem charge_pos (f : Site d → ℝ) (hM : 0 ≤ M) (ht : 1 ≤ t) (k : Frequency d) :
    0 ≤ charge f M t k := by
  have h0 := zero_le_one.trans ht
  exact add_nonneg (mul_nonneg (by positivity) (peak_nonneg _ _ _)) (by positivity)

/-- D03, lines 344–346. The small part costs one power of 1/t after
Parseval. The large part has exactly the same summable upper rate. -/
theorem charge_integral (hd : 7 ≤ d) (hf : Summable f) (hm : Mass f M) (hM : 0 ≤ M) (ht : 1 ≤ t) :
    Integrable (charge f M t) (torusMeasure d) ∧
    (∫ k, charge f M t k ∂torusMeasure d) ≤ ((M+1)*peakMass d + 16^4*M)/t := by
  have h0 := zero_lt_one.trans_le ht
  obtain ⟨hp,hh⟩ := peak_integral hd (show 1 ≤ t^6 from one_le_pow₀ ht) (0 : Frequency d)
  obtain ⟨hg,hg'⟩ := small_integral hf hm h0
  have h1 := hp.const_mul ((M+1)*t^17)
  have h2 := hg.const_mul (16^4*t^7)
  refine ⟨h1.add h2,?_⟩
  unfold charge
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left hg' (by positivity))).trans
  exact le_of_eq (by field_simp)

/-- D03, lines 344–346. Pointwise completion of the square on
1/(16 t⁶) ≤ ‖k‖ ≤ 4/t⁶. -/
theorem charge_bound (hf : Summable f) (hm : Mass f M) (hM : 0 ≤ M) (ht : 1 ≤ t)
    {k : Frequency d} (hu : t^6 * ‖k‖ ≤ 4) (hl : 1 ≤ 16*t^6*‖k‖) :
    ‖fourier f k‖ * (‖k‖^4)⁻¹ ≤ charge f M t k := by
  have ht' := zero_lt_one.trans_le ht
  have hk : 0 < ‖k‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hl) (by positivity)
  let z := ‖fourier (small f t) k‖
  have hz : z ≤ t^17 + z^2/t^17 := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z-t^17),mul_nonneg (show 0 ≤ z from norm_nonneg _) (pow_nonneg ht'.le 17)]
  have h1 : ‖fourier f k‖ ≤ (M+1)*t^17 + z^2/t^17 := by
    apply (split_bound hf hm ht' k).trans
    rw [add_mul,one_mul,add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) hM) hz
  have h2 : (‖k‖^4)⁻¹ ≤ (16*t^6)^4 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ hk).mpr hl) _
  apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (‖k‖^4)⁻¹)).trans
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (peak_four (by positivity) hu) (by positivity)) ?_
  apply (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ z^2/t^17)).trans
  change _ ≤ 16^4*t^7*z^2
  exact le_of_eq (by field_simp)

end C710.TailError
