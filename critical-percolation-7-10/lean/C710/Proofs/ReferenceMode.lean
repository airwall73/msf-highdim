module

public import C710.Proofs.InteriorInputs

@[expose] public section


/-! Use the very same walk as in D15 in the endpoint weak derivatives. -/

noncomputable section
namespace C710.Deconvolution

open MeasureTheory Criterion
open scoped ComplexConjugate

variable {d : ℕ} {S : Set (Site d)} {N F T : Site d → ℝ} {c : ℝ}

def walkMultiplier (S : Set (Site d)) (c : ℝ) (k : Frequency d) :=
  (((2*c / variance S * (1-stepSymbol S k))⁻¹ : ℝ) : ℂ)

def difference (S : Set (Site d)) (N F : Site d → ℝ) (c : ℝ) (k : Frequency d) :=
  ratio N F k - ((fourier N 0).re : ℂ) * walkMultiplier S c k

/-- D11 and D15, lines 391–395 and 407–410. Reflection of the torus
preserves normalized measure, including the exact choice of box. -/
theorem reflect_integral (g : Frequency d → ℂ) :
    (∫ k, g (-k) ∂torusMeasure d) = ∫ k, g k ∂torusMeasure d := by
  have he (k : Frequency d) : -k ∈ torusBox d ↔ k ∈ torusBox d := by
    change (∀ i, -Real.pi ≤ -k i) ∧ (∀ i, -k i ≤ Real.pi) ↔
      (∀ i, -Real.pi ≤ k i) ∧ (∀ i, k i ≤ Real.pi)
    simp only [neg_le_neg_iff, show ∀ r : ℝ, -r ≤ Real.pi ↔ -Real.pi ≤ r from fun r => by constructor <;> intro <;> linarith, and_comm]
  have hm : MeasurableSet (torusBox d) := measurableSet_Icc
  rw [torusMeasure,integral_smul_measure,integral_smul_measure,
    ← integral_indicator hm,← integral_indicator hm,
    ← integral_neg_eq_self ((torusBox d).indicator g) volume]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  change (torusBox d).indicator (fun y => g (-y)) k = (torusBox d).indicator g (-k)
  by_cases hk : k ∈ torusBox d
  · rw [Set.indicator_of_mem hk,Set.indicator_of_mem ((he k).mpr hk)]
  rw [Set.indicator_of_notMem hk,Set.indicator_of_notMem (mt (he k).mp hk)]

/-- D11 and D15, lines 391–395 and 407–410. The inverse walk coefficient
has zero imaginary part, justifying the real reference used downstream. -/
theorem walk_real (h : Admissible S) (c : ℝ) (x : Site d) :
    inverseCoeff (walkMultiplier S c) x = (reference S c x : ℂ) := by
  symm
  apply (Complex.conj_eq_iff_re (z := inverseCoeff (walkMultiplier S c) x)).mp
  unfold inverseCoeff
  rw [← integral_conj,← reflect_integral (fun k => walkMultiplier S c k * character (-k) x)]
  apply integral_congr_ae
  filter_upwards with k
  have he : stepSymbol S (-k) = stepSymbol S k := by
    simp [Symbol.step_eq h.finite,Symbol.phase,Finset.sum_neg_distrib]
  simp [map_ofNat,walkMultiplier,he,character,← Complex.exp_conj,Finset.sum_neg_distrib]

/-- D11 and WEAK, lines 391–405. The difference tested on the
punctured torus has precisely the requested full inverse coefficients. -/
theorem difference_coeff (hd : 7 ≤ d) (h : Admissible S) (hir : infrared T N F c)
    (x : Site d) : inverseCoeff (difference S N F c) x =
      ((T x - (fourier N 0).re * reference S c x : ℝ) : ℂ) := by
  have hg : Integrable (walkMultiplier S c) (torusMeasure d) := by
    unfold walkMultiplier
    simp only [mul_inv,Complex.ofReal_mul]
    exact (walk_input hd h).integrable.ofReal.const_mul _
  have hn : Integrable (ratio N F) (torusMeasure d) := hir.2.2.2.1
  have hi := hg.const_mul ((fourier N 0).re : ℂ)
  unfold difference
  rw [mode_sub hn hi,show inverseCoeff (ratio N F) x = (T x : ℂ) from hir.2.2.2.2 x,
    Complex.ofReal_sub,Complex.ofReal_mul,← walk_real h]
  simp only [inverseCoeff,mul_assoc,integral_const_mul]

end C710.Deconvolution
