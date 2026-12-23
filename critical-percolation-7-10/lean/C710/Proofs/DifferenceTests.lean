module

public import C710.Proofs.WeightedDifference
public import C710.Proofs.PuncturedLimit

@[expose] public section


/-! Subtraction of the two matched weak quotient derivatives. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}
variable {N' F' : Site d → ℝ} {L' : ℕ → ℝ} {W' : Frequency d → ℝ} {b' : ℝ}

theorem weighted_int (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W)
    (hj : j ≤ d-2) {φ : Frequency d → ℝ} (hφ : Continuous φ)
    (hz : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ torusBox d, frequencyNorm k ≤ ε → φ k = 0) (x : Site d) :
    Integrable (fun k => weight φ (limit N F i L j) k * mode x k) (torusMeasure d) := by
  obtain ⟨Z,hi,hZ⟩ := domination hd h ht hj hφ hz x
  refine hi.mono' ((((Complex.continuous_ofReal.comp hφ).aestronglyMeasurable).mul
    (meas ht hj)).mul (mode_continuous x).aestronglyMeasurable) ?_
  filter_upwards [ht.points,ae_all_iff.2 hZ] with k hk hk'
  obtain ⟨p,v,hp⟩ := hk
  exact le_of_tendsto (((hp.converges ht j hj).1.const_mul (φ k:ℂ)).mul_const
    (mode x k)).norm (.of_forall hk')

theorem subtract (hd : 7 ≤ d) (h : Input N F a c) (h' : Input N' F' a c)
    (ht : Sequence N F i b L W) (ht' : Sequence N' F' i b' L' W')
    {φ : Frequency d → ℝ} (hφ : Continuous φ)
    (hz : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ torusBox d, frequencyNorm k ≤ ε → φ k = 0)
    (x : Site d) (hj : j ≤ d-2) :
    inverseCoeff (weight φ (delta N F N' F' i L L' j)) x =
      inverseCoeff (weight φ (limit N F i L j)) x -
      inverseCoeff (weight φ (limit N' F' i L' j)) x := by
  have he := integral_sub (weighted_int hd h ht hj hφ hz x) (weighted_int hd h' ht' hj hφ hz x)
  simpa only [inverseCoeff,delta,Pi.sub_apply,weight,mul_sub,sub_mul,mode] using he

/-- D12, lines 395–401. Subtract after testing on the punctured box. -/
theorem delta_test (hd : 7 ≤ d) (h : Input N F a c) (h' : Input N' F' a c)
    (ht : Sequence N F i b L W) (ht' : Sequence N' F' i b' L' W') (hj : j < d-2) :
    Punctured i (delta N F N' F' i L L' j) (delta N F N' F' i L L' (j+1)) := by
  intro φ ψ hφ hψ hf hd' hz x
  rw [subtract hd h h' ht ht' hφ hz x hj,subtract hd h h' ht ht' hφ hz x hj.le,
    subtract hd h h' ht ht' hψ (away_derivative hd' hz) x hj.le,
    punctured hd h ht hj φ ψ hφ hψ hf hd' hz x,punctured hd h' ht' hj φ ψ hφ hψ hf hd' hz x]
  ring

end C710.Deconvolution.Endpt
