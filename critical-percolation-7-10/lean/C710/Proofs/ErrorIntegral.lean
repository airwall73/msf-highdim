module

public import C710.Proofs.ErrorBounds
public import C710.Proofs.SmallOuter

@[expose] public section


/-! Integrating both errors of the cutoff argument. -/

noncomputable section
namespace C710.TailError

open MeasureTheory Filter Lace Deconvolution Finset
open scoped ENNReal Topology

variable {d : ℕ} {f : Site d → ℝ} {t s L M : ℝ}

open Criterion Tails Asymptotics
variable {T N F : Site d → ℝ} {c : ℝ}

/-- D03, lines 342–346. The two real-valued errors are measurable
even at zeros of the truncated denominator. -/
theorem measurable_errors (h : Data T N F c s) (b : ErrorWeight d) (L : ℝ) :
    Measurable (inside N F b L) ∧ Measurable (beyond N F b L) := by
  have hn := Inversion.continuous_fourier (masses h).1
  have hf := Inversion.continuous_fourier (finite_mass (masses h).2)
  have hb := b.meas L
  have ht (f : Site d → ℝ) : Continuous (truncated f L) := by
    unfold truncated series character
    fun_prop
  have hu := ht N
  have hv := ht F
  unfold inside beyond Deconvolution.ratio
  constructor <;> fun_prop

/-- D03, lines 342–343. The L¹ cost of removing the inner frequencies
is O(L^(2-d)), including the smooth transition. -/
theorem inner_error (hd : 7 ≤ d) (h : Data T N F c s) (b : ErrorWeight d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ L : ℝ in atTop,
      Integrable (inside N F b L) (torusMeasure d) ∧
      (∫ k, ‖inside N F b L k‖ ∂torusMeasure d) ≤ D * L^(2-(d:ℝ)) := by
  obtain ⟨A,_,_,ha,_,_,hb⟩ := error_bounds h b
  have hp : 0 ≤ peakMass d := mul_nonneg ENNReal.toReal_nonneg (integral_nonneg profile_nonneg)
  refine ⟨A*peakMass d,by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with L hL h₀
  obtain ⟨hi,hu⟩ := inner_integral hd h₀
  have he := (Torus.almost_everywhere_box d (by omega)).mono fun k hk => (hL k hk.1 hk.2).1
  have hm := (hi.const_mul A).mono' (measurable_errors h b L).1.aestronglyMeasurable he
  refine ⟨hm,(integral_mono_ae hm.norm (hi.const_mul A) he).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu ha

/-- D03, lines 343–346. Given ε, take both normalized tails small
enough to pay the two constants from the quotient estimate. -/
theorem outer_error (hd : 7 ≤ d) (hs : 0 ≤ s) (h : Data T N F c s)
    (b : ErrorWeight d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Integrable (beyond N F b L) (torusMeasure d) ∧
      (∫ k, ‖beyond N F b L k‖ ∂torusMeasure d) ≤ ε * L^(-s) := by
  obtain ⟨_,B,C,_,hb,hc,hr⟩ := error_bounds h b
  obtain ⟨hn,hf⟩ := masses h
  let δ := ε/(B+C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hpay : (B+C)*δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_ge_atTop 1,hr,outer_small hd hs hn h.numerator hδ,
    outer_small hd hs (finite_mass hf) h.denominator hδ] with L hL hh hN hF
  obtain ⟨u,hi,hu,hu',ha⟩ := hN
  obtain ⟨v,hj,hv,hv',ha'⟩ := hF
  have hp : 0 ≤ L^(-s) := Real.rpow_nonneg (zero_le_one.trans hL) _
  let g := fun k => (B*u k+C*v k) * L^(-s)
  have hg : Integrable g (torusMeasure d) :=
    ((hi.const_mul B).add (hj.const_mul C)).mul_const _
  have hle : ∀ᵐ k ∂torusMeasure d, ‖beyond N F b L k‖ ≤ g k := by
    filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
    unfold g
    by_cases ht : 1/L ≤ frequencyNorm k
    · apply ((hh k hk.1 hk.2).2 ht).trans
      rw [add_mul,mul_assoc B,mul_assoc C]
      exact add_le_add (mul_le_mul_of_nonneg_left (hu' k hk.1 ht) hb)
        (mul_le_mul_of_nonneg_left (hv' k hk.1 ht) hc)
    rw [beyond,b.inner L hL k hk.1 (not_le.mp ht),Complex.ofReal_zero,zero_mul,norm_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hb (hu _)) (mul_nonneg hc (hv _))) hp
  have hm := hg.mono' (measurable_errors h b L).2.aestronglyMeasurable hle
  refine ⟨hm,(integral_mono_ae hm.norm hg hle).trans ?_⟩
  unfold g
  rw [integral_mul_const,integral_add (hi.const_mul B) (hj.const_mul C),
    integral_const_mul,integral_const_mul]
  apply mul_le_mul_of_nonneg_right _ hp
  rw [add_mul] at hpay
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hb) (mul_le_mul_of_nonneg_left ha' hc)).trans hpay

/-- D03, lines 343–346. The outer error is little-o in the L¹ norm. -/
theorem outer_little (hd : 7 ≤ d) (hs : 0 ≤ s) (h : Data T N F c s) (b : ErrorWeight d) :
    IsLittleO atTop (fun L : ℝ => ∫ k, ‖beyond N F b L k‖ ∂torusMeasure d)
      (fun L => L^(-s)) := by
  rw [isLittleO_iff]
  intro ε he
  filter_upwards [outer_error hd hs h b he,eventually_ge_atTop 0] with L hl hL
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
    abs_of_nonneg (Real.rpow_nonneg hL _)]
  exact hl.2

end C710.TailError
