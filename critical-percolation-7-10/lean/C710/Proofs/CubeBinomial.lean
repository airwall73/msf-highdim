module

public import C710.Proofs.CubeMoments

@[expose] public section


/-! The binomial series before integrating over the torus. -/
noncomputable section
namespace C710.Cube

open Geometry Numeric Symbol MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d j : ℕ}

variable {k : Frequency d}

theorem has_unit (i : Fin d) : Pi.single i 1 ∈ cubeSteps d := by
  refine ⟨fun he => by simpa using congrFun he i, fun t => ?_⟩
  by_cases ht : t = i <;> simp [ht]

theorem puncture_pos (hd : 7 ≤ d) : 0 < 1-a d :=
  lt_of_lt_of_le (by norm_num [a] : 0 < 1-a 7) (sub_le_sub_left (a_le hd) _)

theorem symbol_scale (hd : 7 ≤ d) (k : Frequency d) :
    fullSymbol k - a d = stepSymbol (cubeSteps d) k * (1-a d) :=
  (div_eq_iff (puncture_pos hd).ne').mp (symbol_cube d (by omega) k).symm

theorem symbol_gap (hd : 7 ≤ d) (k : Frequency d) :
    1 - fullSymbol k = (1-a d) * (1-stepSymbol (cubeSteps d) k) := by
  linarith [symbol_scale hd k]

theorem abs_strict (hd : 7 ≤ d) (hk : k ∈ torusBox d) (hn : k ≠ 0) :
    |fullSymbol k| < 1 ∧ 2*a d ≤ 1 + fullSymbol k := by
  have hi := (cube_admissible d).finite
  have he := step_abs_le hi ⟨_,has_unit ⟨0,by omega⟩⟩ k
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp he).1 (puncture_pos hd).le
  rw [← symbol_scale hd] at hh
  have ha : 0 < a d := by unfold a; positivity
  have hg := mul_pos (puncture_pos hd) (gap_pos hi has_unit hk hn)
  rw [← symbol_gap hd] at hg
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by linarith⟩

def term (j n : ℕ) (k : Frequency d) :=
  (fullSymbol k - a d)^2 * (coeff j n * fullSymbol k^n)

theorem term_integrable (j n : ℕ) :
    Integrable (term (d := d) j n) (torusMeasure d) :=
  Torus.integrable_continuous (by unfold term; have := full_continuous (d := d); fun_prop)

/-- A17, lines 909–912. Integrate each polynomial term, retaining the
negative cross term for the removed zero step. -/
theorem term_integral (d j n : ℕ) :
    (∫ k : Frequency d, term j n k ∂torusMeasure d) = signedTerm d j n := by
  have hh (m : ℕ) : Integrable (fun k : Frequency d => fullSymbol k ^ m) (torusMeasure d) :=
    Torus.integrable_continuous (full_continuous.pow _)
  have hs : Integrable (fun k : Frequency d => fullSymbol k^(n+2) -
      2*a d * fullSymbol k^(n+1)) (torusMeasure d) :=
    (hh _).sub ((hh _).const_mul _)
  rw [signedTerm,← return_integral,← return_integral,← return_integral,
    ← integral_const_mul (2*a d),← integral_const_mul (a d^2),
    ← integral_sub (hh _) ((hh _).const_mul _),← integral_add hs ((hh _).const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  unfold term
  ring

theorem binomial (hj : 1 ≤ j) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n => coeff j n * r^n) (((1-r)⁻¹)^j) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (j-1) (r := r) (by rwa [Real.norm_eq_abs])
  simpa only [coeff,show ∀ n, n+(j-1) = n+j-1 from fun _ => by omega,
    Nat.sub_add_cancel hj,one_div,inv_pow] using h

def resummed (j : ℕ) (k : Frequency d) :=
  (fullSymbol k - a d)^2 * ((1-fullSymbol k)⁻¹)^j

/-- A17, lines 910–916. Sum at each regular frequency. -/
theorem term_sum (hd : 7 ≤ d) (hj : 1 ≤ j) (hk : k ∈ torusBox d) (hn : k ≠ 0) :
    HasSum (fun n => term j n k) (resummed j k) :=
  (binomial hj (abs_strict hd hk hn).1).mul_left _

end C710.Cube
