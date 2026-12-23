module

public import C710.Proofs.ReturnFlow

@[expose] public section


/-! Positive resolvent remainders for the moment tests at the origin. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

open Symbol

theorem advance (hk : k ≤ 4) (n : ℕ) (x : Point) :
    coeff k (n+1) x = Lace.average nnSteps (coeff k n) x := by
  have hu : Integrable (fun l => density k l * stepSymbol nnSteps l ^ n) (torusMeasure 10) :=
    density_mul (by omega) ((Torus.step_continuous nn.finite).pow _)
  change integralMode (fun l => density k l * stepSymbol nnSteps l ^ (n+1)) x =
    Lace.average nnSteps (integralMode (fun l => density k l * stepSymbol nnSteps l ^ n)) x
  rw [average_mode hu]
  simp only [pow_succ,mul_assoc]

theorem green_pos (hk : k ≤ 4) (n : ℕ) (x : Point) : 0 ≤ coeff k n x := by
  induction n generalizing x with
  | zero => exact (Triangle.order (by omega)).2 x
  | succ m ih =>
    rw [advance hk,Lace.average_sum nn.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ih _)

/-- NB5, lines 842–844. Average consecutive powers before dominated
convergence to dispose of the negative period-two frequency. -/
theorem decay (hk : k ≤ 4) (x : Point) :
    Tendsto (fun n => coeff k n x) atTop (𝓝 0) := by
  let F (n : ℕ) (l : Wave) := density k l * stepSymbol nnSteps l ^ n * Real.cos (phase l x)
  have hd := integrable (show 2*k < 10 by omega)
  have hh : Tendsto (fun n => coeff k n x + coeff k (n+1) x) atTop (𝓝 0) := by
    have hf (n) : Integrable (F n) (torusMeasure 10) := coeff_integrable (by omega) n x
    have he (n) : coeff k n x + coeff k (n+1) x =
        ∫ l, F n l + F (n+1) l ∂torusMeasure 10 := (integral_add (hf _) (hf _)).symm
    simp_rw [he]
    rw [← integral_zero (α := Wave) (μ := torusMeasure 10) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun l => ‖density k l‖ + ‖density k l‖)
    · exact fun n => ((hf n).add (hf (n+1))).aestronglyMeasurable
    · exact hd.norm.add hd.norm
    · intro n
      filter_upwards with l
      have hb (m : ℕ) : ‖F m l‖ ≤ ‖density k l‖ := by
        unfold F
        rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs (Real.cos _)]
        apply (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
        rw [Real.norm_eq_abs (stepSymbol _ _)]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _)
          (step_abs_le nn.finite ⟨_,unit_mem 0⟩ l))
      exact (norm_add_le _ _).trans (add_le_add (hb _) (hb _))
    filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with l hl
    by_cases hv : stepSymbol nnSteps l = -1
    · have he' (m : ℕ) : F m l + F (m+1) l = 0 := by simp [F,hv,pow_succ]
      simp [he']
    have hu : |stepSymbol nnSteps l| < 1 := by
      have ha := abs_le.mp (step_abs_le nn.finite ⟨_,unit_mem 0⟩ l)
      exact abs_lt.mpr ⟨lt_of_le_of_ne ha.1 (Ne.symm hv),sub_pos.mp (gap_pos nn.finite unit_mem hl.1 hl.2)⟩
    have ht : Tendsto (fun m => F m l) atTop (𝓝 0) := by
      simpa [F] using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hu).const_mul
        (density k l)).mul_const (Real.cos (phase l x))
    simpa [Function.comp_def] using ht.add (ht.comp (tendsto_add_atTop_nat 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => green_pos hk n x) (fun _ => le_add_of_nonneg_right (green_pos hk _ x))

/-- NB5, lines 842–844. Three elementary antidifferences for the return
weights. They are valid at every displacement. -/
def z2 (k n : ℕ) (x : Point) :=
  coeff (k+2) n x + (n:ℝ)*coeff (k+1) n x

def z3 (k n : ℕ) (x : Point) :=
  2*coeff (k+3) n x + 2*(n:ℝ)*coeff (k+2) n x + n*((n:ℝ)+1)*coeff (k+1) n x

def z4 (n : ℕ) (x : Point) :=
  6*coeff 4 n x + 6*(n:ℝ)*coeff 3 n x + 3*n*((n:ℝ)+1)*coeff 2 n x +
    n*((n:ℝ)+1)*(n+2)*coeff 1 n x

theorem step2 (hk : k ≤ 2) (n : ℕ) (x : Point) :
    z2 k n x - z2 k (n+1) x = ((n:ℝ)+1)*coeff k n x := by
  unfold z2
  rw [recursion (n := k+1) (by omega),recursion (n := k) (by omega)]
  push_cast
  ring

theorem step3 (hk : k ≤ 1) (n : ℕ) (x : Point) :
    z3 k n x - z3 k (n+1) x = ((n:ℝ)+1)*(n+2)*coeff k n x := by
  unfold z3
  rw [recursion (n := k+2) (by omega),recursion (n := k+1) (by omega),
    recursion (n := k) (by omega)]
  push_cast
  ring

theorem step4 (n : ℕ) (x : Point) :
    z4 n x - z4 (n+1) x = ((n:ℝ)+1)*(n+2)*(n+3)*coeff 0 n x := by
  unfold z4
  rw [recursion (n := 3) (by decide),recursion (n := 2) (by decide),
    recursion (n := 1) (by decide),recursion (n := 0) (by decide)]
  push_cast
  ring

end C710.ReturnCertificate
