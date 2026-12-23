module

public import C710.Proofs.InteriorInputs

@[expose] public section


/-! A direct proof of the weighted Fourier tail estimate needed for D03.
Split the coefficients at a threshold depending on the frequency shell. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

/-- D03, lines 344–346. Truncate in amplitude at t⁻²⁴.
The small coefficients will be estimated in mean square. -/
def small (f : Site d → ℝ) (t : ℝ) :=
  {x | |f x| ≤ (t^24)⁻¹}.indicator f

/-- D03, lines 344–346. Each small coefficient gains t⁻⁸ in its square. -/
theorem small_sq {a : ℝ} (ht : 0 < t) (ha : |a| ≤ (t^24)⁻¹) :
    a^2 ≤ |a| ^ (5/3 : ℝ) / t^8 := by
  have he : ((t^24)⁻¹ : ℝ) ^ (1/3 : ℝ) = (t^8)⁻¹ := by
    rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul ht.le]
    norm_num
  have hb := Real.rpow_le_rpow (abs_nonneg _) ha (by norm_num : (0:ℝ) ≤ 1/3)
  rw [he] at hb
  have hh := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (abs_nonneg a) (5/3))
  rw [← Real.rpow_add' (abs_nonneg a) (by norm_num),
    show (5:ℝ)/3+1/3 = 2 by norm_num,Real.rpow_two,sq_abs] at hh
  exact hh

/-- D03, lines 344–346. The complementary coefficients cost t¹⁶
in absolute mass. -/
theorem large_abs {a : ℝ} (ht : 0 < t) (ha : (t^24)⁻¹ ≤ |a|) :
    |a| ≤ |a| ^ (5/3 : ℝ) * t^16 := by
  have he : ((t^24)⁻¹ : ℝ) ^ (2/3 : ℝ) = (t^16)⁻¹ := by
    rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul ht.le]
    norm_num
  have hb := Real.rpow_le_rpow (by positivity) ha (by norm_num : (0:ℝ) ≤ 2/3)
  rw [he] at hb
  rw [← div_le_iff₀ (by positivity),div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg a)).trans
  rw [show (5:ℝ)/3 = 1+2/3 by norm_num,Real.rpow_add' (abs_nonneg a) (by norm_num),Real.rpow_one]

def Mass (f : Site d → ℝ) (M : ℝ) :=
  Summable (fun x => |f x| ^ (5/3 : ℝ)) ∧ (∑' x, |f x| ^ (5/3 : ℝ)) ≤ M

/-- D03, lines 344–346. Parseval gives the exact normalized small part. -/
theorem small_integral (hf : Summable f) (hm : Mass f M) (ht : 0 < t) :
    Integrable (fun k => ‖fourier (small f t) k‖^2) (torusMeasure d) ∧
    (∫ k, ‖fourier (small f t) k‖^2 ∂torusMeasure d) ≤ M / t^8 := by
  have hg : Summable (small f t) := hf.indicator _
  refine ⟨Torus.integrable_continuous ((Inversion.continuous_fourier hg).norm.pow 2),?_⟩
  rw [← (Tails.parseval hg).tsum_eq]
  apply le_trans _ (div_le_div_of_nonneg_right hm.2 (by positivity))
  rw [← tsum_div_const]
  apply (Tails.parseval hg).summable.tsum_le_tsum _ (hm.1.div_const _)
  intro x
  by_cases hh : |f x| ≤ (t^24)⁻¹
  · simpa [small,hh] using small_sq ht hh
  simp [small,hh]
  positivity

/-- D03, lines 344–346. Ordinary absolute summation controls the
difference, uniformly over the torus. -/
theorem split_bound (hf : Summable f) (hm : Mass f M) (ht : 0 < t) (k : Frequency d) :
    ‖fourier f k‖ ≤ M*t^16 + ‖fourier (small f t) k‖ := by
  have hg : Summable (small f t) := hf.indicator _
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add_left _ _
  apply (Lace.difference hf hg k).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hm.2 (pow_nonneg ht.le _))
  rw [← tsum_mul_right]
  apply (hf.sub hg).abs.tsum_le_tsum _ (hm.1.mul_right _)
  intro x
  by_cases hh : |f x| ≤ (t^24)⁻¹
  · simp [small,hh]
    positivity
  simpa [small,hh] using large_abs ht (not_le.mp hh).le

end C710.TailError
