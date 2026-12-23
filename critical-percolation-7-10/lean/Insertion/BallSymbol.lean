module

public import Insertion.Fibres
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section


/-! A09, lines 887–889. Sum precisely the positive degrees through R.
The same polynomial works with Fourier characters and sign-averaged factors. -/
noncomputable section
namespace C710.BallCount

open Numeric Geometry Symbol Finset Polynomial

variable {d R : ℕ}

def polynomial (R : ℕ) (u : ℕ → ℝ) : ℂ[X] :=
  1 + 2 * ∑ j ∈ range R, C (u (j+1) : ℂ) * X^(j+1)

def numerator (R : ℕ) (u : Fin d → ℕ → ℝ) : ℂ :=
  ∑ n ∈ Icc 1 R, (∏ i, polynomial R (u i)).coeff n

def estimate (R : ℕ) (u : Fin d → ℕ → ℝ) : ℝ :=
  (numerator R u).re / degree (ballSteps d R)

theorem factor (u : ℕ → ℝ) (w : ℤ → ℂ) (hz : w 0 = 1)
    (hp : ∀ j : ℕ, w (-↑(j+1)) + w ↑(j+1) = 2 * (u (j+1) : ℂ)) (R : ℕ) :
    polynomial R u = ∑ z ∈ Icc (-(R:ℤ)) R, C (w z) * X^z.natAbs := by
  induction R with
  | zero => simp [polynomial,hz]
  | succ R ih =>
    have he : Icc (-((R+1:ℕ):ℤ)) ((R+1:ℕ):ℤ) =
        insert (-((R+1:ℕ):ℤ)) (insert ((R+1:ℕ):ℤ) (Icc (-(R:ℤ)) R)) := by
      ext z
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp only [mem_insert,mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega),← ih,Int.natAbs_neg,Int.natAbs_natCast,
      ← add_assoc, ← add_mul, ← map_add, hp, map_mul, map_ofNat,polynomial,polynomial,
      sum_range_succ]
    ring

theorem expand (hr : 0 < R) (u : Fin d → ℕ → ℝ) (w : Fin d → ℤ → ℂ)
    (hz : ∀ i, w i 0 = 1)
    (hp : ∀ i (j : ℕ), w i (-↑(j+1)) + w i ↑(j+1) = 2 * (u i (j+1) : ℂ)) :
    numerator R u =
      ∑ x ∈ (ball_admissible d R hr).finite.toFinset, ∏ i, w i (x i) := by
  let t := fun _ : Fin d => Icc (-(R:ℤ)) R
  have he : (ball_admissible d R hr).finite.toFinset =
      (Fintype.piFinset t).filter (fun x => l1 x ∈ Icc 1 R) := by
    ext x
    rw [Set.Finite.mem_toFinset,mem_filter,mem_Icc,Fintype.mem_piFinset]
    refine ⟨fun h => ⟨?_,h⟩, And.right⟩
    intro i
    have := (coord_le_l1 x i).trans h.2
    simp only [t,mem_Icc]
    omega
  have hpoly : (∏ i, polynomial R (u i)) =
      ∑ x ∈ Fintype.piFinset t, C (∏ i, w i (x i)) * X^(l1 x) := by
    simp_rw [fun i => factor (u i) (w i) (hz i) (hp i) R]
    rw [prod_univ_sum t (fun i z => C (w i z) * X^z.natAbs)]
    exact sum_congr rfl fun x _ => by
      rw [prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum,l1]
  rw [numerator,hpoly,he,sum_filter]
  simp_rw [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_ite_eq' _ _ _

def angles (k : Frequency d) : Fin d → ℕ → ℝ := fun i n => Real.cos (k i * n)

/-- A09, lines 887–889. The coefficient formula at the true cosines. -/
theorem symbol_formula (hr : 0 < R) (k : Frequency d) :
    estimate R (angles k) = stepSymbol (ballSteps d R) k := by
  let w := fun i (z : ℤ) => Complex.exp (((k i * (z:ℝ) : ℝ) : ℂ) * Complex.I)
  have hp (i) (j : ℕ) : w i (-↑(j+1)) + w i ↑(j+1) = 2 * (angles k i (j+1) : ℂ) := by
    have he (n : ℕ) : w i (-(n:ℤ)) + w i n = 2 * (angles k i n : ℂ) := by
      simp only [w,angles, Int.cast_neg, Int.cast_natCast, mul_neg, Complex.ofReal_neg,
        Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
      ring
    exact he (j+1)
  rw [estimate,expand hr _ w (by simp [w]) hp,Complex.re_sum,step_eq (ball_admissible d R hr).finite]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [w,← Complex.exp_sum,← sum_mul, ← Complex.ofReal_sum,
    Complex.exp_ofReal_mul_I_re, phase]

/-- A10, lines 890–893. The polynomial averages signs exactly even
when the nonconstant factors are replaced by real approximants. -/
theorem product_formula (hr : 0 < R) (u : Fin d → ℕ → ℝ) (hz : ∀ i, u i 0 = 1) :
    estimate R u = (∑ x ∈ (ball_admissible d R hr).finite.toFinset,
      ∏ i, u i (x i).natAbs) / degree (ballSteps d R) := by
  let w := fun i (z : ℤ) => (u i z.natAbs : ℂ)
  have hp (i) (j : ℕ) : w i (-↑(j+1)) + w i ↑(j+1) = 2 * (u i (j+1) : ℂ) := by
    simp only [w,Int.natAbs_neg,Int.natAbs_natCast,two_mul]
  rw [estimate,expand hr _ w (by simp [w,hz]) hp]
  simp only [w,← Complex.ofReal_prod, ← Complex.ofReal_sum,Complex.ofReal_re]

end C710.BallCount
