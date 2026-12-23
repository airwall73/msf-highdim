module

public import C710.Proofs.LazyShape

@[expose] public section


/-! Monotone spatial coefficients from aperiodic Fourier approximations. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

def integralMode (u : Wave → ℝ) (x : Point) :=
  ∫ k, u k * Real.cos (phase k x) ∂torusMeasure 10

theorem integral_density (n : ℕ) : integralMode (density n) = coeff n 0 := by
  simp [integralMode,coeff,funext_iff]

theorem average_mode {u : Wave → ℝ} (hu : Integrable u (torusMeasure 10)) (x : Point) :
    Lace.average nnSteps (integralMode u) x =
      integralMode (fun k => u k * stepSymbol nnSteps k) x := by
  let e : Point := Pi.single 0 1
  have he : e ∈ nnSteps := unit_mem 0
  have hr : ∑ z ∈ sites e, integralMode u (x-z) = ∑ z ∈ sites e, integralMode u (x+z) := by
    have hm := orbit_map e (Equiv.refl _) (fun _ => true) (fun z => integralMode u (x+z))
    have ht (z : Point) : signedPerm (Equiv.refl _) (fun _ => true) z = -z := rfl
    simpa only [ht,sub_eq_add_neg] using hm
  rw [Lace.average_sum nn.finite,degree, Set.ncard_eq_toFinset_card _ nn.finite,
    ← sites_neighbour he,hr]
  have hi (z : Point) : Integrable (fun k => u k * Real.cos (phase k (x+z))) (torusMeasure 10) := by
    have hc : Continuous fun k => Real.cos (phase k (x+z)) := by unfold phase; fun_prop
    apply hu.norm.mono' (hu.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    filter_upwards with k
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  unfold integralMode
  rw [← integral_finsetSum _ (fun z _ => hi z),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  rw [← mul_sum,shift_mode,← mode_neighbour he,mode]
  ring

def hold (k : Wave) := (1+stepSymbol nnSteps k)/2
def cut (n m : ℕ) (k : Wave) := density n k * (1 - hold k ^ m)
def part (n m : ℕ) := integralMode (cut n m)

theorem hold_continuous : Continuous hold :=
  (continuous_const.add (Torus.step_continuous nn.finite)).div_const _

theorem hold_range {k : Wave} (hk : k ∈ torusBox 10) (hk0 : k ≠ 0) :
    0 ≤ hold k ∧ hold k < 1 := by
  have hh := abs_le.mp (step_abs_le nn.finite ⟨_,unit_mem 0⟩ k)
  unfold hold
  constructor <;> linarith [gap_pos nn.finite unit_mem hk hk0]

theorem cut_integrable (hn : 2*n < 10) (m : ℕ) : Integrable (cut n m) (torusMeasure 10) :=
  density_mul hn (continuous_const.sub (hold_continuous.pow m))

/-- AUX2 and NB3, lines 566 and 838–842. The holding probability 1/2
makes the approximating multiplier nonnegative even at period two. -/
theorem part_limit (hn : 2*n < 10) (x : Point) :
    Tendsto (fun m => part n m x) atTop (𝓝 (coeff n 0 x)) := by
  rw [← integral_density]
  unfold part integralMode
  have hc : Continuous fun k => Real.cos (phase k x) := by unfold phase; fun_prop
  apply tendsto_integral_of_dominated_convergence (density n)
  · intro m
    exact (cut_integrable hn m).aestronglyMeasurable.mul hc.aestronglyMeasurable
  · exact integrable hn
  · intro m
    filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
    obtain ⟨hl,hr⟩ := hold_range hk.1 hk.2
    have hh : 0 ≤ density n k := pow_nonneg (inv_nonneg.mpr (gap_pos nn.finite unit_mem hk.1 hk.2).le) _
    have hp := pow_le_one₀ hl hr.le (n := m)
    rw [cut,norm_mul,Real.norm_eq_abs (Real.cos _),Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hh (sub_nonneg.mpr hp))]
    exact (mul_le_of_le_one_right (mul_nonneg hh (sub_nonneg.mpr hp)) (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_right hh (sub_le_self _ (pow_nonneg hl _)))
  filter_upwards [Torus.almost_everywhere_box 10 (by decide)] with k hk
  obtain ⟨hl,hr⟩ := hold_range hk.1 hk.2
  simpa [cut] using (((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hl hr)).const_mul (density n k)).mul_const
      (Real.cos (phase k x))

end C710.Triangle
