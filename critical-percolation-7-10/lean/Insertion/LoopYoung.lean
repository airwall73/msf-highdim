module

public import Insertion.LoopBound

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. A normalized three-factor inequality on the torus. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}


theorem am_three (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*y*z ≤ ((x+y+z)/3)^3 := by
  linarith only [mul_nonneg (sq_nonneg (x+y-2*z)) (by positivity : 0 ≤ 4*(x+y)+z),
    mul_nonneg (sq_nonneg (x-y)) hz]

theorem young_point {u v w A B C L M H : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : u^3 ≤ L*A^2) (hv : v^3 ≤ L*B^2) (hw : w^3 ≤ M*C)
    (hu' : 0 ≤ u) (hv' : 0 ≤ v) (hw' : 0 ≤ w) (hh : 0 ≤ H)
    (hl : L^2*M^2 ≤ H^3) :
    u*v*w^2 ≤ H*((A*B+A*C+B*C)/3) := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow,mul_pow,pow_right_comm,mul_pow]
  apply (mul_le_mul (mul_le_mul hu hv (by positivity) (by linarith [pow_nonneg hu' 3]))
    (pow_le_pow_left₀ (by positivity) hw 2) (by positivity)
    (by apply mul_nonneg <;> linarith [pow_nonneg hu' 3,pow_nonneg hv' 3])).trans
  apply le_trans _ (mul_le_mul hl (am_three (A*B) (A*C) (B*C)
    (by positivity) (by positivity) (by positivity)) (by positivity) (by positivity))
  exact le_of_eq (by ring)

structure Control (v : Frequency d → ℂ) (L : ℝ) : Prop where
  cert : ∃ A : Frequency d → ℝ, Continuous A ∧ (∀ p, 0 ≤ A p) ∧
    (∫ p, A p ∂torusMeasure d) ≤ 1 ∧ ∀ p, ‖v p‖^3 ≤ L*(A p)^2

def linePrice : ℝ := 52/10000

structure ShiftControl (f : Site d → ℝ) : Prop where
  cert : ∃ B : Frequency d → ℝ, Continuous B ∧ (∀ p, 0 ≤ B p) ∧
    (∀ p, B (-p) = B p) ∧ (∀ a, (∫ p, B (p+a) ∂torusMeasure d) ≤ 1) ∧
    ∀ p, ‖fourier f p‖^3 ≤ linePrice * B p

theorem triple_average (hd : 7 ≤ d) {A B : Frequency d → ℝ}
    (ha : Continuous A) (hp : ∀ p, 0 ≤ A p)
    (hi : (∫ p, A p ∂torusMeasure d) ≤ 1)
    (hb : Continuous B) (he : ∀ p, B (-p) = B p)
    (hj : ∀ a, (∫ p, B (p+a) ∂torusMeasure d) ≤ 1) :
    (∫ p, (A p.1*A p.2+A p.1*B (p.2-p.1)+A p.2*B (p.2-p.1))/3 ∂pairμ d) ≤ 1 := by
  let D := fun p : Frequency d × Frequency d => A p.1*B (p.2-p.1)
  let E := fun p : Frequency d × Frequency d => A p.2*B (p.2-p.1)
  have hD : Integrable D (pairμ d) := pair_integrable hd (by unfold D; fun_prop)
  have hE : Integrable E (pairμ d) := pair_integrable hd (by unfold E; fun_prop)
  have h1 : (∫ p, D p ∂pairμ d) ≤ 1 := by
    rw [pairμ,integral_prod _ hD]
    apply le_trans _ hi
    apply integral_mono hD.integral_prod_left (integrable_continuous ha)
    intro p
    simp only [D,integral_const_mul,sub_eq_add_neg]
    exact mul_le_of_le_one_right (hp _) (hj _)
  have h2 : (∫ p, E p ∂pairμ d) ≤ 1 := by
    rw [pairμ,integral_prod_symm _ hE]
    apply le_trans _ hi
    apply integral_mono hE.integral_prod_right (integrable_continuous ha)
    intro p
    have hf (q) : B (p-q) = B (q+ -p) := by rw [← he,neg_sub,sub_eq_add_neg]
    simp only [E,integral_const_mul,hf]
    exact mul_le_of_le_one_right (hp _) (hj _)
  have h0 : (∫ p, A p.1*A p.2 ∂pairμ d) ≤ 1 := by
    rw [pairμ,integral_prod_mul]
    exact (mul_le_of_le_one_right (integral_nonneg hp) hi).trans hi
  have hA : Integrable (fun p => A p.1*A p.2) (pairμ d) :=
    (integrable_continuous ha).mul_prod (integrable_continuous ha)
  have hadd : Integrable (fun p => A p.1*A p.2 + D p) (pairμ d) := hA.add hD
  change (∫ p, (A p.1*A p.2+D p+E p)/3 ∂pairμ d) ≤ 1
  rw [integral_div,integral_add hadd hE,integral_add hA hD]
  linarith

end C710.HKS.Gap
