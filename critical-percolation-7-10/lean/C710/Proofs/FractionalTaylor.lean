module

public import C710.Proofs.LowLimit

@[expose] public section


/-! The absolute 9/4 moment gives simultaneous low-order Taylor estimates. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
open Symbol

def taylorSum (j : ℕ) (z : ℂ) := ∑ l ∈ range (3-j), z^l / l.factorial

/-- D11, lines 393–396. Taylor remainder after deleting j derivatives,
uniform for small and large phase. -/
theorem fractional {z : ℂ} {X : ℝ} (hj : j ≤ 2) (hz : ‖Complex.exp z‖ = 1)
    (hx : ‖z‖ ≤ X) :
    X ^ j * ‖Complex.exp z - taylorSum j z‖ ≤ 4 * X ^ (9/4:ℝ) := by
  have h0 := (norm_nonneg _).trans hx
  let n := 3-j
  have he : j+n = 3 := by unfold n; omega
  have hn : 0 < n := by omega
  rcases le_total X 1 with h|h
  · have ha : (n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹ ≤ 4 := by
      rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with h'|h'|h' <;>
        norm_num [h',Nat.factorial]
    have hb : X ^ 3 ≤ X ^ (9/4:ℝ) := by
      rw [← Real.rpow_natCast]
      rcases h0.eq_or_lt with h'|h'
      · rw [← h']; norm_num
      exact Real.rpow_le_rpow_of_exponent_ge h' h (by norm_num)
    refine (mul_le_mul_of_nonneg_left ((Complex.exp_bound (hx.trans h) hn).trans
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) ha (by positivity) (by positivity)))
      (pow_nonneg h0 j)).trans ?_
    rw [← mul_assoc,← pow_add,he,mul_comm]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  · have hb : ‖taylorSum j z‖ ≤ 3 * X^(n-1) := by
      refine (norm_sum_le (range n) _).trans ?_
      have ht (l) (hl : l ∈ range n) : ‖z^l / l.factorial‖ ≤ X^(n-1) := by
        rw [norm_div,norm_pow,Complex.norm_natCast]
        exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos l)).trans
          ((pow_le_pow_left₀ (norm_nonneg _) hx _).trans
            (pow_le_pow_right₀ h (Nat.le_sub_one_of_lt (mem_range.mp hl))))
      refine (sum_le_sum ht).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ 3 by omega)) (by positivity)
    have ha := norm_sub_le (Complex.exp z) (taylorSum j z)
    rw [hz] at ha
    have hw : ‖Complex.exp z - taylorSum j z‖ ≤ 4 * X^(n-1) := by
      linarith [one_le_pow₀ (n := n-1) h]
    apply (mul_le_mul_of_nonneg_left hw (pow_nonneg h0 j)).trans
    rw [mul_left_comm,← pow_add,show j+(n-1) = 2 by omega,← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h (by norm_num))
      (by norm_num)

def expansion (f : Site d → ℝ) (i : Fin d) (k : Frequency d) (j : ℕ) (x : Site d) :=
  multiplier i j f x * taylorSum j (Complex.I * (phase k x : ℂ))

def remainderCost (f : Site d → ℝ) :=
  4 * (d:ℝ) ^ (9/4:ℝ) * ∑' x, bracket x ^ (9/4:ℝ) * |f x|

/-- D11, lines 393–396. Summing gives r^j times the remainder bounded
by a fixed constant times r^(9/4), for j = 0,1,2. -/
theorem raw_error (hd : 7 ≤ d) (hm : Moment f (9/4) 1) (hj : j ≤ 2)
    {z : ℂ} (hz : HasSum (expansion f i k j) z) :
    frequencyNorm k ^ j * ‖raw f i k j - z‖ ≤ remainderCost f * frequencyNorm k ^ (9/4:ℝ) := by
  have hr : 0 ≤ frequencyNorm k := Real.sqrt_nonneg _
  have hsum := (raw_sum hm hj i k).sub hz
  have hb := norm_tsum_le_tsum_norm hsum.summable.norm
  rw [hsum.tsum_eq] at hb
  apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hr j)).trans
  unfold remainderCost
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_right]
  refine (hsum.summable.norm.mul_left _).tsum_le_tsum ?_
    (((moment_one.mp hm).mul_left _).mul_right _)
  intro x
  let X := (d:ℝ)*(frequencyNorm k * bracket x)
  let Z := Complex.I * (phase k x : ℂ)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have ht : ‖Z‖ ≤ X := by simpa [Z,X] using phase_bound k x
  have hf := fractional hj (z := Z) (HY.unit_mode k x) ht
  have hy : frequencyNorm k * |(x i:ℝ)| ≤ X :=
    (mul_le_mul_of_nonneg_left (coordinate_bound x i) hr).trans
      (le_mul_of_one_le_left (mul_nonneg hr (bracket_pos _).le) hd')
  simp only [expansion,← mul_sub,norm_mul,mult_norm]
  change frequencyNorm k ^ j * (|(x i:ℝ)|^j * |f x| *
    ‖Complex.exp Z - taylorSum j Z‖) ≤ _
  calc
    _ = (frequencyNorm k * |(x i:ℝ)|)^j * ‖Complex.exp Z - taylorSum j Z‖ * |f x| := by
      rw [mul_pow]; ring
    _ ≤ 4 * X ^ (9/4:ℝ) * |f x| := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy _) (norm_nonneg _)).trans hf)
      (abs_nonneg _)
    _ = _ := by
      unfold X
      rw [Real.mul_rpow (by positivity) (mul_nonneg hr (bracket_pos _).le),
        Real.mul_rpow hr (bracket_pos _).le]
      ring

end C710.Deconvolution.Endpt
