module

public import C710.Proofs.EndpointShells
public import C710.Proofs.WalkData

@[expose] public section


/-! Discharge the two endpoint inputs in the critical application. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {S : Set (Site d)}

/-- K08 and D11, lines 312–316 and 391–396. The critical denominator
has zero mass and the trace matching its prescribed curvature. -/
theorem critical_data (hd : 7 ≤ d) (h : Admissible S) (hf : CriticalKernel S f)
    (hu : Data (tau S (pc S)) (numerator f) (denominator S (zc S) f)
      (curvature S f) ((d:ℝ)-2)) :
    Input (numerator f) (denominator S (zc S) f) (fourier (numerator f) 0).re
      (curvature S f) := by
  obtain ⟨u,h₀,hg⟩ := hu.ir.2.1
  refine Input.of_iso (numerator_moment hf.mass) (denominator_moment h.finite _ (by norm_num)
    (by norm_num) hf.mass) (by rw [order_eq hd]; exact hu.numerator)
    (by rw [order_eq hd]; exact hu.denominator) hf.denominatorSymmetry ?_ ?_ ?_
    ⟨u,h₀,fun k hk => (hg k hk).2⟩
  · simp [fourier_zero]
  · have hh := (hu.ir.2.2.1.bound (by norm_num : (0:ℝ) < 1)).self_of_nhds
    simpa [frequencyNorm] using hh
  · rw [curvature_trace]
    ring

/-- D12–D13, lines 391–405. The critical and walk data have the same
mass and curvature. Rewriting the comparison quotient gives exactly
the multiplier difference used in the weak extension. -/
theorem critical_endpoint (hd : 7 ≤ d) (h : Admissible S) : CriticalEndpoint S := by
  intro f hf hu
  have hn := critical_data hd h hf hu
  have hw := walk_data hd h hu.ir.1 (fourier (numerator f) 0).re
  have he : ratio (numerator f) (denominator S (zc S) f) -
      ratio (pointMass d (fourier (numerator f) 0).re) (walkDen S (curvature S f)) =
      Deconvolution.difference S (numerator f) (denominator S (zc S) f) (curvature S f) := by
    funext k
    simp only [Pi.sub_apply,Deconvolution.difference,ratio,point_fourier,walk_fourier h,
      walkMultiplier,Complex.ofReal_inv,div_eq_mul_inv]
  rw [← he]
  exact shells hd hn hw

end C710.Deconvolution.Endpt
