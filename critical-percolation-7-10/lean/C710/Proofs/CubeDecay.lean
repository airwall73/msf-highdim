module

public import C710.Proofs.CubeTail

@[expose] public section


/-! An elementary supersolution of the central trinomial recurrence. -/
noncomputable section
namespace C710.Cube

open Geometry Numeric Symbol MeasureTheory Filter Finset
open scoped ENNReal Topology

variable {d j : ℕ}

open Real

theorem cross {x : ℝ} (hx : 4 ≤ x) :
    2*(x+1)*(2*x+5)*sqrt (2*x+1)*sqrt (2*x+3) ≤ 16+50*x+36*x^2+8*x^3 := by
  have hx' : 0 < x := by linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (2*(x+1)*(2*x+5)),sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hh : 0 ≤ 48*x^4+192*x^3+184*x^2-40*x-44 := by
    nlinarith [show 0 ≤ x^3 by positivity,show 0 ≤ x^4 by positivity]
  linarith only [hh]

theorem radical {x : ℝ} (hx : 4 ≤ x) :
    sqrt (2*x+5)*(sqrt (2*x+3)*sqrt (2*x+1)+(x+1)) ≤
      3*(x+2)*sqrt (2*x+1) := by
  have hx' : 0 < x := by linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (3*(x+2)),add_sq,mul_pow (sqrt _),sq_sqrt (by positivity),
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [cross hx]

def upper (x : ℝ) := 1/(sqrt 2 * sqrt (2*x+1))

/-- A19, lines 914–916. The stronger bound 1/√(4n+2) propagates
through the recurrence, avoiding a Gaussian integral estimate. -/
theorem supersolution {x : ℝ} (hx : 4 ≤ x) :
    (2*x+3)*upper (x+1)+(x+1)*upper x ≤ 3*(x+2)*upper (x+2) := by
  have hx' : 0 < x := by linarith
  unfold upper
  rw [show 2*(x+1)+1 = 2*x+3 by ring, show 2*(x+2)+1 = 2*x+5 by ring]
  have he : 2*x+3 = sqrt (2*x+3)^2 := (sq_sqrt (by positivity)).symm
  conv_lhs => lhs; lhs; rw [he]
  field_simp
  linarith only [radical hx]

theorem first_two : returnProb 4 ≤ upper 4 ∧ returnProb 5 ≤ upper 5 := by
  have h0 := return_initial.1
  have h1 := return_initial.2
  have h2 := return_recurrence 0
  have h3 := return_recurrence 1
  have h4 := return_recurrence 2
  have h5 := return_recurrence 3
  norm_num at h2 h3 h4 h5
  rw [show returnProb 4 = 19/81 by linarith, show returnProb 5 = 17/81 by linarith]
  constructor <;> unfold upper <;> rw [le_div_iff₀ (by positivity)] <;>
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp <;>
    rw [mul_pow,mul_pow (sqrt _),sq_sqrt (by positivity),sq_sqrt (by positivity)] <;> norm_num

theorem shifted (n : ℕ) : returnProb (n+4) ≤ upper (n+4) ∧ returnProb (n+5) ≤ upper (n+5) := by
  induction n with
  | zero => simpa using first_two
  | succ n ih =>
    refine ⟨by norm_num [add_assoc]; exact ih.2,?_⟩
    have h := return_recurrence (n+4)
    push_cast at h
    have hs := supersolution (x := (n:ℝ)+4) (by simp)
    have h' := add_le_add (mul_le_mul_of_nonneg_left ih.2
      (show 0 ≤ 2*((n:ℝ)+4)+3 by positivity)) (mul_le_mul_of_nonneg_left ih.1
      (show 0 ≤ (n:ℝ)+4+1 by positivity))
    rw [show (n:ℝ)+4+1 = n+5 by ring,show (n:ℝ)+4+2 = n+6 by ring] at hs
    push_cast
    rw [show (n:ℝ)+1+5 = n+6 by ring]
    rw [show (n:ℝ)+4+1 = n+5 by ring] at h'
    rw [show (n:ℝ)+4+2 = n+6 by ring,show (n:ℝ)+4+1 = n+5 by ring] at h
    exact le_of_mul_le_mul_left ((le_of_eq h).trans (h'.trans hs)) (by positivity)

/-- A19, line 915. The bound 1/(2√n) for all n ≥ 4. -/
theorem decay : Decay := by
  rintro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  apply (shifted m).1.trans
  push_cast
  unfold upper
  refine one_div_le_one_div_of_le (by positivity) ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (sqrt _),sq_sqrt (by positivity),sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  linarith

end C710.Cube
