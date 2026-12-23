module

public import C710.Proofs.CubeTail
public import C710.Proofs.Torus

@[expose] public section


/-! Product moments of the unpunctured ternary walk. -/
noncomputable section
namespace C710.Cube

open Geometry Numeric Symbol MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d j : ℕ}

def ternary (u : ℝ) := (1 + 2*Real.cos u)/3

def fullSymbol (k : Frequency d) := ∏ i, ternary (k i)

theorem full_continuous : Continuous (fullSymbol (d := d)) := by
  unfold fullSymbol ternary
  fun_prop

/-- A17, lines 906–912. The cosine moment of the one-dimensional
ternary polynomial follows the exact word recurrence at every displacement. -/
theorem words_integral (n : ℕ) (x : ℤ) :
    (∫ k : Frequency 1, (1+2*Real.cos (k 0))^n * Real.cos (k 0*x) ∂torusMeasure 1) =
      words n x := by
  induction n generalizing x with
  | zero =>
    rw [words_zero]
    by_cases hx : x = 0
    · simp [hx]
    have hne : (fun _ : Fin 1 => x) ≠ (0 : Site 1) := fun h => hx (congrFun h 0)
    have hi : Integrable (fun k => character k (fun _ : Fin 1 => x)) (torusMeasure 1) :=
      Torus.integrable_continuous (by unfold character; fun_prop)
    have he := integral_re hi
    rw [Torus.integral_character hne] at he
    change (∫ k, (character k (fun _ : Fin 1 => x)).re ∂torusMeasure 1) = (0:ℝ) at he
    simp only [character,Fin.sum_univ_one,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re] at he
    simpa [hx] using he
  | succ n ih =>
    let f (y : ℤ) (k : Frequency 1) := (1+2*Real.cos (k 0))^n * Real.cos (k 0*y)
    have hi (y) : Integrable (f y) (torusMeasure 1) :=
      Torus.integrable_continuous (by unfold f; fun_prop)
    have hi' : Integrable (fun k => f (x+1) k + f x k) (torusMeasure 1) :=
      (hi _).add (hi _)
    rw [words_step,← ih,← ih,← ih,← integral_add (hi _) (hi _),
      ← integral_add hi' (hi _)]
    apply integral_congr_ae
    filter_upwards with k
    unfold f
    rw [pow_succ,Int.cast_add,Int.cast_sub,Int.cast_one,mul_add (k 0),mul_sub (k 0),mul_one (k 0),
      Real.cos_add,Real.cos_sub]
    ring

theorem return_integral_one (n : ℕ) :
    (∫ k : Frequency 1, ternary (k 0)^n ∂torusMeasure 1) = returnProb n := by
  have h := words_integral n 0
  simp only [Int.cast_zero,mul_zero,Real.cos_zero,mul_one] at h
  simp only [ternary,div_pow,integral_div,return_eq,h]

/-- A17, lines 906–912. Normalized Haar measure factors, so the n-step
return probability of the full cube is the dth power of hₙ. -/
theorem return_integral (d n : ℕ) :
    (∫ k : Frequency d, fullSymbol k ^ n ∂torusMeasure d) = returnProb n ^ d := by
  have hp (m : ℕ) : (∫ k : Frequency m, fullSymbol k ^ n ∂torusMeasure m) =
      ((2*Real.pi)⁻¹ * ∫ u in Set.Icc (-Real.pi) Real.pi, ternary u ^ n)^m := by
    simp only [fullSymbol,← Finset.prod_pow]
    rw [torusMeasure,integral_smul_measure,torusBox,← Set.pi_univ_Icc,volume_pi,
      Measure.restrict_pi_pi,integral_fintype_prod_eq_pow (fun t => ternary t ^ n)]
    rw [smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
      Fintype.card_fin,← inv_pow,← mul_pow]
  have h := hp 1
  simp only [fullSymbol,Fin.prod_univ_one,pow_one,return_integral_one] at h
  rw [hp,← h]

end C710.Cube
