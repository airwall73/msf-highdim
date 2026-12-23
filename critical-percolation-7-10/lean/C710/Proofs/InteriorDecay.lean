module

public import C710.Proofs.Approximation

@[expose] public section


/-! Interior branch of the deconvolution lemma. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Criterion Asymptotics

variable {d : ℕ} {N F T : Site d → ℝ} {c s : ℝ}

/-- D10, lines 379–389. Integrate by parts exactly m₀ times along
a maximal coordinate. D03, D06 and D08 supply the two multiplier
bounds. D09, Fourier testing and the scale comparison are proved. -/
theorem interior (hd : 7 ≤ d) (hs : 9/2 ≤ s) (hsd : s < (d:ℝ)-2)
    (h : Data T N F c s) (he : InteriorEstimates N F s) :
    IsBigO (atInfinity d) T (fun x => bracket x ^ (-s)) := by
  obtain ⟨b,⟨A,hA,ha⟩,ht⟩ := he
  obtain ⟨B,hB,hb⟩ := top_cost hd hs hsd ht
  have hm : 0 < ⌈s⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hf : Integrable (ratio N F) (torusMeasure d) := h.ir.2.2.2.1
  apply to_bracket hd (by linarith : 0 ≤ s) (add_nonneg hA hB)
  have hL := scale_escape hd
  filter_upwards [hL.eventually ha,hL.eventually hb,hL.eventually (eventually_gt_atTop 0)]
    with x hx hU h₀
  obtain ⟨i,hi⟩ := maximal hd x
  obtain ⟨U,hu,hd',ht'⟩ := hU i
  have hi' := cutoff_coeff U hd' x hi h₀ ht'
  have hg := Torus.integrable_continuous (hd' 0 hm).continuous
  have hk := mode_bound (fun k => ratio N F k - U 0 k) x
  rw [← hu] at hx
  rw [mode_sub hf hg,show inverseCoeff (ratio N F) x = (T x : ℂ) from h.ir.2.2.2.2 x] at hk
  rw [add_mul,← Complex.norm_real]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hk.trans hx) hi')

/-- D06 and D08, lines 357–364 and 379–388. The remaining derivative
estimate restricted to the actual critical kernels. The D02 symmetry
and gap are already available from CriticalKernel.truncation. -/
def CriticalInterior (S : Set (Site d)) : Prop :=
  ∀ f, CriticalKernel S f → ∀ s, 9/2 ≤ s → s < (d:ℝ)-2 →
    Data (tau S (pc S)) (Lace.numerator f) (Lace.denominator S (zc S) f)
      (curvature S f) s →
    ∃ b : Cutoff d, Top (Lace.numerator f) (Lace.denominator S (zc S) f) s b

/-- D10, lines 379–389 and 413–415. The interior half-step used in IT1. -/
theorem interior_step {S : Set (Site d)} (h : CriticalInterior S) : InteriorStep S :=
  fun f hf s hd hs hsd hu => interior hd hs hsd hu
    (TailError.estimates hd hs hsd hu (h f hf s hs hsd hu))

end C710.Deconvolution
