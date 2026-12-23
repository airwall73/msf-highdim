module

public import Insertion.Gaussian

@[expose] public section


/-! A06, lines 863–864. Integrate the Gaussian and exponential bounds
on the unbounded time interval. -/
noncomputable section
namespace C710.BallCount

open Finset MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {T g c : ℝ}

def nearError (d n : ℕ) (c T : ℝ) :=
  density d c / n.factorial * (T^((n:ℝ)+1-d/2) / (d/2-(n+1:ℝ)))

def farError (n : ℕ) (g T : ℝ) :=
  Real.exp (-(g*T)) * (g⁻¹)^(n+1) * ∑ j ∈ range (n+1), timeWeight j (g*T)

theorem shifted (f : ℝ → ℝ≥0∞) (T : ℝ) :
    (∫⁻ t in Set.Ioi T, f t) = ∫⁻ t in Set.Ioi 0, f (t+T) := by
  rw [← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self (Set.Ioi T |>.indicator f) T]
  exact lintegral_congr fun x => by simp [Set.indicator]

theorem binomial (n : ℕ) (x y : ℝ) :
    timeWeight n (x+y) = ∑ j ∈ range (n+1), timeWeight j x * timeWeight (n-j) y := by
  rw [timeWeight,add_pow,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have he : (n.choose j:ℝ)*j.factorial*(n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  unfold timeWeight
  field_simp
  linear_combination x^j*y^(n-j) * he

theorem unit_gamma (n : ℕ) (hg : 0 < g) :
    (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (timeWeight n t * Real.exp (-(g*t)))) =
      ENNReal.ofReal ((g⁻¹)^(n+1)) := by
  have hi := (time_integrable n hg).div_const (n.factorial:ℝ)
  simp only [timeWeight,div_mul_eq_mul_div]
  rw [← ofReal_integral_eq_lintegral_ofReal hi,integral_div,gamma n hg,
    mul_div_cancel_right₀ _ (by positivity)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  change 0 ≤ _ / (n.factorial:ℝ)
  positivity

theorem far_integral (n : ℕ) (hg : 0 < g) (ht : 0 < T) :
    (∫⁻ t in Set.Ioi T, ENNReal.ofReal (timeWeight n t * Real.exp (-(g*t)))) =
      ENNReal.ofReal (farError n g T) := by
  let E := Real.exp (-(g*T))
  let F := fun j t => ENNReal.ofReal (E * timeWeight j T) *
    ENNReal.ofReal (timeWeight (n-j) t * Real.exp (-(g*t)))
  have hF (j) : Measurable (F j) := by unfold F timeWeight; fun_prop
  rw [shifted]
  have he : (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (timeWeight n (t+T) * Real.exp (-(g*(t+T))))) =
      ∫⁻ t in Set.Ioi 0, ∑ j ∈ range (n+1), F j t := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    change 0 < t at ht'
    rw [add_comm t T,binomial,sum_mul,mul_add,neg_add,Real.exp_add,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by unfold timeWeight; positivity)]
    refine sum_congr rfl fun j _ => ?_
    unfold F E
    rw [← ENNReal.ofReal_mul (by unfold timeWeight; positivity)]
    congr 1
    ring
  rw [he,lintegral_finsetSum _ (fun j _ => hF j),farError,mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by unfold timeWeight; positivity)]
  refine sum_congr rfl fun j hj => ?_
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold F E
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,unit_gamma _ hg,
    ← ENNReal.ofReal_mul (by unfold timeWeight; positivity)]
  have hp : (g⁻¹)^(n+1) * g^j = (g⁻¹)^(n-j+1) := by
    rw [show n+1 = n-j+1+j by omega,pow_add, mul_assoc,← mul_pow,inv_mul_cancel₀ hg.ne',
      one_pow,mul_one]
  congr 1
  unfold timeWeight
  rw [mul_pow,← hp]
  ring

theorem near_integral (hd : 2*(n+1) < d) (hc : 0 < c) (ht : 0 < T) :
    (∫⁻ t in Set.Ioi T, ENNReal.ofReal
      (timeWeight n t * (density d c * t^(-(d:ℝ)/2)))) =
      ENNReal.ofReal (nearError d n c T) := by
  have hd' : 2*((n:ℝ)+1) < d := by exact_mod_cast hd
  have hs : (n:ℝ)-d/2 < -1 := by linarith
  have he : ∀ t ∈ Set.Ioi T, timeWeight n t * (density d c * t^(-(d:ℝ)/2)) =
      density d c / n.factorial * t^((n:ℝ)-d/2) := by
    intro t ht'
    have hp := ht.trans ht'
    rw [timeWeight, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_natCast,neg_div]
    ring
  have hi := (integrableOn_Ioi_rpow_of_lt hs ht).const_mul (density d c / n.factorial)
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioi T)] (fun t => density d c / n.factorial * t^((n:ℝ)-d/2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    have hp := ht.trans ht'
    change 0 ≤ density d c / n.factorial * t^((n:ℝ)-d/2)
    unfold density
    positivity
  calc
    _ = ∫⁻ t in Set.Ioi T, ENNReal.ofReal (density d c / n.factorial * t^((n:ℝ)-d/2)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      rw [he t ht']
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_const_mul,
        integral_Ioi_rpow_of_lt hs ht, nearError,
        show (n:ℝ)-d/2+1 = (n:ℝ)+1-d/2 by ring,
        show (d:ℝ)/2-(n+1:ℝ) = -((n:ℝ)+1-d/2) by ring, div_neg,neg_div]

end C710.BallCount
