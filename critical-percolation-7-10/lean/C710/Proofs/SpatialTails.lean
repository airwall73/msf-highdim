module

public import C710.Proofs.TailDifference
public import C710.Proofs.DifferenceMean

@[expose] public section


/-! Completing the coordinate tails and the three uniform estimates of (4). -/

noncomputable section
namespace C710.Tails

open MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {C L h : ℝ}

/-- T03, line 142. The shifted singular points form a null set. -/
theorem ae_shift (hd : 7 ≤ d) (v : Frequency d) :
    ∀ᵐ k ∂torusMeasure d, k + v ≠ 0 := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hh : ∀ᵐ k : Frequency d, k + v ≠ 0 := by
    rw [ae_iff]
    simp [← eq_neg_iff_add_eq_zero]
  exact Measure.ae_smul_measure (ae_restrict_of_ae hh) _

/-- T03, lines 136–142. The integral of the full majorant is uniform
in the direction and magnitude of the displacement. -/
theorem major_integral (hd : 7 ≤ d) (hL : 8 ≤ L) (v : Frequency d) :
    Integrable (major L v) (torusMeasure d) ∧
    (∫ k, major L v k ∂torusMeasure d) ≤
      (3*peakMass d + ∫ k : Frequency d, outer k ∂torusMeasure d) / L^3 := by
  have hp : 1 ≤ L := by linarith
  obtain ⟨ha,ha'⟩ := peak_integral hd hp v
  obtain ⟨hb,hb'⟩ := peak_integral hd hp (0 : Frequency d)
  obtain ⟨hc,hc'⟩ := peak_integral hd hp (-v)
  have ho := (outer_integrable hd).div_const (L^3)
  refine ⟨((ha.add hb).add hc).add ho, ?_⟩
  unfold major
  have hab : Integrable (fun k => peak L v k + peak L 0 k) (torusMeasure d) := ha.add hb
  have habc : Integrable (fun k => peak L v k + peak L 0 k + peak L (-v) k)
      (torusMeasure d) := hab.add hc
  rw [integral_add habc ho, integral_add hab hc,
    integral_add ha hb, integral_div]
  refine le_trans (add_le_add (add_le_add (add_le_add ha' hb') hc') le_rfl) ?_
  exact le_of_eq (by ring)

/-- T03, lines 136–142. The normalized squared second difference is
O(L⁻³) uniformly on 0 ≤ h ≤ 1/L from IF and subcritical summability. -/
theorem second_bound (hd : 7 ≤ d) (hL : 8 ≤ L) (hC : 0 < C)
    (hf : fourierBound S p C) (hs : Summable (tau S p))
    (i : Fin d) (hh : 0 ≤ h) (hh' : h ≤ 1/L) :
    squaredDifference (tau S p) i h ≤ 65536*C^2 *
      (3*peakMass d + ∫ k : Frequency d, outer k ∂torusMeasure d) / L^3 := by
  let v : Frequency d := Pi.single i h
  obtain ⟨hi,hb⟩ := major_integral hd hL v
  have hc : Continuous (fun k => ‖diff (tau S p) i h k‖^2) := by
    have ht := Inversion.continuous_fourier hs
    unfold diff forward
    fun_prop
  refine (integral_mono_ae (Torus.integrable_continuous hc)
    (hi.const_mul (65536*C^2)) ?_).trans ?_
  · filter_upwards [Torus.almost_everywhere_box d (by omega), ae_shift hd v, ae_shift hd (-v)]
      with k hk hp hm
    rcases lt_or_ge (L*‖k‖) 4 with hr|hr
    · exact near_bound hd hL hC hf hr i hh hh' hk.2 hp hm
    exact far_bound hL hC hf hk.1 hr i hh hh'
  rw [integral_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- T03 and T05, lines 135–145. Coordinate tail estimates throughout
the window of Proposition 1.2, with a single constant B. -/
theorem coordinate_tails (hd : 7 ≤ d) (h : Admissible S) (hs : Marked.SubcriticalSum S)
    {a : unitInterval} {ρ : ℝ≥0∞} (hw : Criterion.Window S a C ρ) :
    Criterion.CoordinateTails S a := by
  obtain ⟨c,hc,hm⟩ := chord_average
  let B := 65536*C^2 * (3*peakMass d + ∫ k : Frequency d, outer k ∂torusMeasure d)
  refine ⟨|B|/c, by positivity, fun q hq hq' L hL => ?_⟩
  have hz := Symbol.card_pos h.finite (Criterion.steps_exist (by omega) h)
  have ht := hs q (mul_lt_mul_of_pos_left hq' hz)
  apply coordinates_of_difference ht (by linarith : 0 < L) _ hc hm
  intro i t ht₀ ht'
  exact (second_bound hd hL hw.positive (hw.bounds _ hq hq').1 ht i ht₀ ht').trans
    (div_le_div_of_nonneg_right (le_abs_self B) (pow_nonneg (by linarith) _))

/-- TAIL, lines 126–153. All of equation (4) from the actual subcritical
Fourier bounds, LEXP and the critical instance of LBK. -/
theorem all_bounds (hd : 7 ≤ d) (h : Admissible S) (hs : Marked.SubcriticalSum S)
    {a : unitInterval} {ρ : ℝ≥0∞} (hw : Criterion.Window S a C ρ)
    (hb : ConnectionBK S (pc S)) : ∃ B, Bounds (tau S (pc S)) B :=
  Criterion.spatial_bounds h hw.below (box_mass hd h hs hw)
    (coordinate_tails hd h hs hw) hb

end C710.Tails
