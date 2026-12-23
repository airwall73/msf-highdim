module

public import Insertion.LoopTriangle

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Fourier coefficients of a squared translated kernel. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}


def pairμ (d : ℕ) := (torusMeasure d).prod (torusMeasure d)

def wave (v : Frequency d → ℂ) (x : Site d) (p : Frequency d) :=
  v p * character (-p) x

def factor (v : Frequency d → ℂ) (x : Site d) (p : Frequency d × Frequency d) :=
  wave v x p.1 * conj (wave v x p.2)

def term (v : Frequency d → ℂ) (f : Site d → ℝ) (a : Site d) (i : Pair d)
    (p : Frequency d × Frequency d) :=
  ((f i.1 * f i.2 : ℝ) : ℂ) * factor v (a+i.1+i.2) p

theorem factor_norm (a : Site d) (p : Frequency d × Frequency d) :
    ‖factor v a p‖ = ‖v p.1‖ * ‖v p.2‖ := by
  simp [factor,wave,character,Complex.norm_exp]

theorem factor_shift (v : Frequency d → ℂ) (a i : Site d) (p : Frequency d × Frequency d) :
    factor v (a+i) p = factor v a p * character (p.2-p.1) i := by
  have he (k : Frequency d) : character (-k) (a+i) = character (-k) a * character (-k) i := by
    simp only [character,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,Complex.ofReal_add,
      Complex.exp_add]
  have hh : character (-p.1) i * conj (character (-p.2) i) = character (p.2-p.1) i := by
    simp only [character,← Complex.exp_conj,← Complex.exp_add,Pi.neg_apply,Pi.sub_apply,
      neg_mul,sub_mul,sum_neg_distrib,sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_neg,
      map_mul,Complex.conj_I,Complex.conj_ofReal,map_neg]
    congr 1
    ring
  simp only [factor,wave,he,map_mul,← hh]
  ring

theorem term_sum (hf : Summable f) (a : Site d) (p : Frequency d × Frequency d) :
    ∑' i, term v f a i p = factor v a p * fourier f (p.2-p.1)^2 := by
  have ht := (Lace.summable_series hf (p.2-p.1)).norm
  rw [sq,fourier,tsum_mul_tsum_of_summable_norm ht ht,← tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [term,Complex.ofReal_mul,factor_shift]
  ring

theorem term_integral (v : Frequency d → ℂ) (f : Site d → ℝ) (a : Site d) (i : Pair d) :
    ∫ p, term v f a i p ∂pairμ d =
      ((f i.1 * f i.2 * ‖inverseCoeff v (a+i.1+i.2)‖^2 : ℝ) : ℂ) := by
  unfold term factor pairμ
  rw [integral_const_mul,integral_prod_mul _ (fun x => conj (wave v (a+i.1+i.2) x)),
    integral_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul]
  rfl

theorem term_ok (hf : Summable f) (hv : Continuous v) (a : Site d) :
    (∀ i, Integrable (term v f a i) (pairμ d)) ∧
    Summable (fun i => ∫ p, ‖term v f a i p‖ ∂pairμ d) := by
  constructor
  · intro i
    apply Integrable.const_mul
    unfold factor
    apply Integrable.mul_prod (μ := torusMeasure d) (ν := torusMeasure d)
      (f := wave v (a+i.1+i.2)) (g := fun x => conj (wave v (a+i.1+i.2) x)) <;> apply integrable_continuous <;> unfold wave character <;> fun_prop
  simp only [term,norm_mul,Complex.norm_real,factor_norm,integral_const_mul]
  simpa only [norm_mul] using (summable_mul_of_summable_norm hf.norm hf.norm).norm.mul_right
    (∫ p : Frequency d × Frequency d, ‖v p.1‖ * ‖v p.2‖ ∂pairμ d)

end C710.HKS.Gap
