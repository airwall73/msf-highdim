module

public import Insertion.LoopMode

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. An integral upper bound for each quadratic sum. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}


instance pair_finite : IsFiniteMeasure (pairμ d) := by unfold pairμ; infer_instance

theorem pair_integrable (hd : 7 ≤ d) {E : Type*} [NormedAddCommGroup E]
    {F : Frequency d × Frequency d → E} (hc : Continuous F) : Integrable F (pairμ d) := by
  let K := (torusBox d) ×ˢ (torusBox d)
  have hk : IsCompact K := IsCompact.prod isCompact_Icc isCompact_Icc
  have ha : ∀ᵐ x ∂pairμ d, x ∈ K := by
    apply (Measure.ae_prod_iff_ae_ae hk.measurableSet).mpr
    filter_upwards [almost_everywhere_box d (by omega)] with p hp
    filter_upwards [almost_everywhere_box d (by omega)] with q hq
    exact ⟨hp.1,hq.1⟩
  have hh : IntegrableOn F K (pairμ d) := hc.continuousOn.integrableOn_compact hk
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem ha] at hh

def moment (v : Frequency d → ℂ) (f : Site d → ℝ) (p : Frequency d × Frequency d) :=
  ‖v p.1‖ * ‖v p.2‖ * ‖fourier f (p.2-p.1)‖^2

theorem mode_bound (hf : Summable f) (hp : ∀ i, 0 ≤ f i)
    (hr : Represents T v) (a : Site d) :
    energy (fun i => ENNReal.ofReal (f i)) T a ≤
      ENNReal.ofReal (∫ p, moment v f p ∂pairμ d) := by
  obtain ⟨hi,hs⟩ := term_ok hf hr.continuous a
  have hh := Complex.hasSum_re (hasSum_integral_of_summable_integral_norm hi hs)
  simp only [term_integral,Complex.ofReal_re,term_sum hf] at hh
  let U := fun p : Frequency d × Frequency d => factor v a p * fourier f (p.2-p.1)^2
  have hu : (∫ p, U p ∂pairμ d).re ≤ ∫ p, moment v f p ∂pairμ d := by
    apply (Complex.re_le_norm _).trans
    apply (norm_integral_le_integral_norm U).trans_eq
    simp only [U,norm_mul,factor_norm,norm_pow,moment]
  apply le_trans _ (ENNReal.ofReal_le_ofReal hu)
  rw [← show (∑' i : Pair d, f i.1 * f i.2 * ‖inverseCoeff v (a+i.1+i.2)‖^2) =
      (∫ p, U p ∂pairμ d).re from hh.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (mul_nonneg (hp _) (hp _))
      (sq_nonneg _)) hh.summable, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (hp _) (hp _)),ENNReal.ofReal_mul (hp _),hr.coeff,
    ENNReal.ofReal_pow (norm_nonneg _)]
  exact mul_le_mul_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)) _) _

end C710.HKS.Gap
