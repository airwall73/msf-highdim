module

public import C710.Proofs.CubeBinomial

@[expose] public section


/-! Justification of the cube series by dominated convergence. -/
noncomputable section
namespace C710.Cube

open Geometry Numeric Symbol MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d j : ℕ}

variable {k : Frequency d}

def control (j : ℕ) (k : Frequency d) :=
  4 * (((2*a d)⁻¹)^j + ((1-a d)⁻¹)^j * ((1-stepSymbol (cubeSteps d) k)⁻¹)^j)

theorem control_integrable (h : 2*j < d) :
    Integrable (control (d := d) j) (torusMeasure d) :=
  ((integrable_const _).add ((Torus.green_integrable (cube_admissible d).finite
    has_unit h).const_mul _)).const_mul _

/-- A17, line 916. On the negative part of the full symbol use
1 + r ≥ 2a. On the positive part the required bound is the jth Green power. -/
theorem domination (hd : 7 ≤ d) (hj : 1 ≤ j) (hk : k ∈ torusBox d) (hn : k ≠ 0)
    (s : Finset ℕ) : ‖∑ n ∈ s, term j n k‖ ≤ control j k := by
  obtain ⟨hw,hb⟩ := abs_strict hd hk hn
  have hs := binomial hj (show abs |fullSymbol k| < 1 by rwa [abs_abs])
  have hv : 0 < a d := by unfold a; positivity
  have ha := puncture_pos hd
  have hg := gap_pos (cube_admissible d).finite has_unit hk hn
  have hq : (fullSymbol k - a d)^2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_le.mpr (show -2 ≤ fullSymbol k-a d ∧ fullSymbol k-a d ≤ 2 by
      constructor <;> linarith [(abs_lt.mp hw).1,(abs_lt.mp hw).2]),
      abs_nonneg (fullSymbol k-a d)]
  rw [Real.norm_eq_abs]
  apply (abs_sum_le_sum_abs _ _).trans
  have hc (n : ℕ) : 0 ≤ coeff j n := Nat.cast_nonneg _
  simp only [term,abs_mul,sq_abs,abs_of_nonneg (hc _),abs_pow,
    ← mul_sum]
  have hu := hs.summable.sum_le_tsum s (fun i _ => mul_nonneg (hc i) (by positivity))
  rw [hs.tsum_eq] at hu
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  have hv' := sub_pos.mpr hw
  unfold control
  apply mul_le_mul hq _ (by positivity) (by norm_num)
  rcases le_total 0 (fullSymbol k) with hl|hl
  · rw [abs_of_nonneg hl,symbol_gap hd,mul_inv,mul_pow]
    exact le_add_of_nonneg_left (by positivity)
  rw [abs_of_nonpos hl,sub_neg_eq_add]
  have hp : 0 < 1+fullSymbol k := lt_of_lt_of_le (by positivity) hb
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by positivity) hb) _)
    (by positivity)

/-- A17, lines 910–916. Integrate the net of all finite subsums. -/
theorem signed_sum (hd : 7 ≤ d) (hj : 1 ≤ j) (hu : 2*j < d) :
    HasSum (signedTerm d j) (∫ k : Frequency d, resummed j k ∂torusMeasure d) := by
  have h : Tendsto (fun s : Finset ℕ =>
      ∫ k : Frequency d, ∑ i ∈ s, term j i k ∂torusMeasure d)
      atTop (𝓝 (∫ k : Frequency d, resummed j k ∂torusMeasure d)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (control_integrable hu) ?_
    · exact .of_forall fun s =>
        (integrable_finsetSum _ (fun n _ => term_integrable j n)).aestronglyMeasurable
    · refine .of_forall fun s => ?_
      filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
      exact domination hd hj hk.1 hk.2 s
    filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
    exact term_sum hd hj hk.1 hk.2
  refine h.congr' (.of_forall fun s => ?_)
  rw [integral_finsetSum _ (fun i _ => term_integrable _ _)]
  exact sum_congr rfl fun i _ => term_integral d j i

/-- A17, lines 910–916. Put back the exact puncturing factor, including j = 1. -/
theorem expansion (hd : 7 ≤ d) (hj : 1 ≤ j) (hu : 2*j < d) : Expansion d j := by
  refine ⟨_,signed_sum hd hj hu,?_⟩
  rw [walkIntegral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  have ha := (puncture_pos hd).ne'
  rw [resummed,symbol_scale hd,symbol_gap hd,mul_inv,mul_pow,mul_pow,
    zpow_sub₀ ha,zpow_natCast,zpow_ofNat,inv_pow]
  field_simp
  rw [mul_assoc _ ((1-a d)^j),← mul_pow,mul_one_div_cancel ha,one_pow,mul_one]

end C710.Cube
