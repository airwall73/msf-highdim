module

public import C710.Proofs.CubeFixed

@[expose] public section


/-! Soundness of the fixed-point upper recurrence and its three accumulators. -/
noncomputable section
namespace C710.Cube.Certificate

open MeasureTheory Finset
open scoped ENNReal

variable {d n : ℕ}

theorem rounded (s : State) (n : ℕ) :
    (2*n+3)*s.hi + (n+1)*s.lo ≤ 3*(n+2) * update n s := by
  let a := (2*n+3)*s.hi + (n+1)*s.lo + (3*(n+2)-1)
  have h := Nat.mod_add_div a (3*(n+2))
  have hm := Nat.mod_lt a (show 0 < 3*(n+2) by omega)
  change _ ≤ 3*(n+2) * (a / (3*(n+2)))
  omega

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

/-- A21, line 916. Both successive return probabilities stay below
their integer enclosures. Round only the new upper endpoint. -/
theorem pair (d n : ℕ) :
    returnProb n * scale ≤ ((run d n).lo:ℝ) ∧
    returnProb (n+1) * scale ≤ ((run d n).hi:ℝ) := by
  induction n with
  | zero =>
    rw [run,return_initial.1,return_initial.2]
    norm_num [scale]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change returnProb (n+2) * scale ≤ (update n (run d n) : ℝ)
    have hh : (2*(n:ℝ)+3)*(run d n).hi+(n+1:ℝ)*(run d n).lo ≤
        3*(n+2:ℝ)*update n (run d n) := by exact_mod_cast rounded (run d n) n
    apply le_of_mul_le_mul_left _ (show 0 < 3*(n+2:ℝ) by positivity)
    rw [← mul_assoc,return_recurrence,add_mul,mul_assoc,mul_assoc ((n:ℝ)+1)]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left ih.2 (by positivity))
      (mul_le_mul_of_nonneg_left ih.1 (by positivity))) hh

def denom (d : ℕ) : ℝ := 9^d * (scale:ℝ)^d
def raw (d n : ℕ) : ℕ := 9^d * update n (run d n)^d + (run d n).lo^d

def total (j : ℕ) (s : State) : ℝ :=
  if j = 1 then s.one else if j = 2 then s.two else (s.twiceThree:ℝ)/2

theorem add_cost {j : ℕ} (hl : 1 ≤ j) (hu : j ≤ 3) (d n : ℕ) :
    total j (run d (n+1)) = total j (run d n) + coeff j n * raw d n := by
  rw [run]
  interval_cases j
  · simp [total,step,raw,coeff]
  · norm_num [total,step,raw,coeff,show n + 2 - 1 = n + 1 by omega]
  · norm_num [total,step,raw,coeff,show n + 3 - 1 = n + 2 by omega,Nat.cast_choose_two]
    ring

theorem endpoint (d n : ℕ) :
    (returnProb (n+2)^d + a d ^ 2 * returnProb n^d) * denom d ≤ (raw d n : ℝ) := by
  have he : a d ^ 2 * 9^d = 1 := by
    rw [a,inv_pow,← pow_mul,mul_comm d, pow_mul]
    norm_num
  have hw := (pair d (n+1)).2
  change returnProb (n+2)*scale ≤ (update n (run d n):ℝ) at hw
  have hs := scale_pos
  have hn := (return_bounds n).1
  have hm := (return_bounds (n+2)).1
  have hh := add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw d)
    (show (0:ℝ) ≤ 9^d by positivity)) (pow_le_pow_left₀ (by positivity) (pair d n).1 d)
  unfold raw denom
  push_cast
  apply le_trans _ hh
  rw [add_mul,mul_pow,mul_pow]
  exact le_of_eq (by linear_combination returnProb n ^ d * (scale:ℝ)^d * he)

/-- A21, line 916. All 4097 retained terms have the same denominator. -/
theorem accumulated {j : ℕ} (hl : 1 ≤ j) (hu : j ≤ 3) (d n : ℕ) :
    (∑ i ∈ range n, majorTerm d j i) * denom d ≤ total j (run d n) := by
  induction n with
  | zero => simp [run,total]
  | succ n ih =>
    rw [sum_range_succ,add_mul,add_cost hl hu]
    apply add_le_add ih
    rw [majorTerm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (endpoint d n) (Nat.cast_nonneg _)

end C710.Cube.Certificate
