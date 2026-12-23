module

public import C710.Proofs.ErrorIntegral

@[expose] public section


/-! Combined estimate D03 for the exact cutoff quotient. -/

noncomputable section
namespace C710.TailError

open Criterion MeasureTheory Filter Deconvolution

variable {d : ℕ} {N F T : Site d → ℝ} {s c : ℝ}

/-- D03, lines 341–346. For any one cutoff use the same inner and
outer weights. No evenness or analytic inequality is an extra input. -/
theorem approximation (hd : 7 ≤ d) (hs : 9/2 ≤ s) (hsd : s ≤ (d:ℝ)-2)
    (h : Data T N F c s) (b : Cutoff d) : Approx N F s b := by
  obtain ⟨D,hD,hb⟩ := inner_error hd h (window b)
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hb,outer_error hd (by linarith : 0 ≤ s) h (window b) zero_lt_one]
    with L hL hi ho
  have he (k : Frequency d) : Deconvolution.ratio N F k - clipped N F b L k =
      inside N F (window b) L k + beyond N F (window b) L k := by
    simp only [clipped,inside,beyond,window]
    ring
  simp_rw [he]
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.1.norm.add ho.1.norm) (Eventually.of_forall fun _ => norm_add_le _ _)).trans
  simp only [Pi.add_apply]
  rw [integral_add hi.1.norm ho.1.norm,add_mul]
  exact add_le_add (hi.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hD)) ho.2

/-- D03 and D08, lines 341–346 and 379–388. The derivative estimate
alone supplies a cutoff. Its approximation error follows from the data. -/
theorem estimates (hd : 7 ≤ d) (hs : 9/2 ≤ s) (hsd : s < (d:ℝ)-2)
    (h : Data T N F c s) (ht : ∃ b : Cutoff d, Deconvolution.Top N F s b) :
    InteriorEstimates N F s := by
  obtain ⟨b,hb⟩ := ht
  exact ⟨b,approximation hd hs hsd.le h b,hb⟩

end C710.TailError
