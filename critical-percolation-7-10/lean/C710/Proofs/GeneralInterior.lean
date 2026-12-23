module

public import C710.Proofs.DerivativeBound
public import C710.Proofs.LiteralCut

@[expose] public section


/-! The interior estimate with the precise hypotheses of Lemma 2.3. -/
noncomputable section
namespace C710.Deconvolution

open MeasureTheory Filter Topology Finset Lace Criterion
open scoped ComplexConjugate

variable {d : ℕ} {T N F : Site d → ℝ} {c s : ℝ}

theorem numerator_mass (h : Data T N F c s) : Moment N (9/4) 1 :=
  moment_one.mpr (h.mass.of_nonneg_of_le
    (fun _ => mul_nonneg (weight_nonneg _ _) (abs_nonneg _))
    (fun _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (weight_nonneg _ _)))

/-- D02 and X07, lines 337–341. The denominator is even by Fourier
inversion because (9) makes its symbol real on the whole box. -/
theorem even_denominator (hd : 7 ≤ d) (h : Data T N F c s) (x : Site d) : F (-x) = F x := by
  have hs := finite_mass (TailError.masses h).2
  obtain ⟨_,_,hg⟩ := h.ir.2.1
  apply Complex.ofReal_injective
  rw [← invert hs,← Complex.conj_ofReal (F x),← invert hs]
  unfold inverseCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have hr : conj (fourier F k) = fourier F k := by
    apply Complex.ext <;> simp [(hg k hk.1).1]
  simp [hr,character,← Complex.exp_conj,sum_neg_distrib]

/-- D06 and D08, lines 357–389. General interior estimate. The first
numerator derivative need only be bounded, which follows from the moment. -/
theorem general_interior : GeneralInterior := by
  intro d T N F s c hd hs hsd h
  have hm := (TailError.masses h).2
  obtain ⟨b,hb,hg⟩ := h.ir.2.1
  refine ⟨Wrap.cutoff d,derivative_bound hd hs hsd.le (numerator_mass h)
    hm h.numerator h.denominator (low_derivatives hm (even_denominator hd h))
    (half_pos hb) ?_⟩
  filter_upwards [truncated_gap hm hb (fun k hk => (hg k hk).2)] with L hL
  exact ⟨half_pos hb,hL⟩

end C710.Deconvolution
