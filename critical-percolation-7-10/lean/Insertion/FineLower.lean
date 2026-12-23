module

public import Insertion.FineRate

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Comparison of linear times geometric growth to the certified positive subrow. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

def threshold (j : Fin 6) : ℕ := ![146,127,113,100,91,82] j

theorem fine_factor (j : Fin 6) : 0 ≤ factor j ∧ factor j ≤ 96/100 ∧
    80 ≤ threshold j ∧ (Finite.Floor.base j:ℝ) ≤ 1/100 := by
  fin_cases j <;> norm_num [factor,threshold,Finite.Floor.base]

set_option maxHeartbeats 4000000 in
theorem start_ratio (j : Fin 6) :
    (800:ℝ)*((threshold j:ℝ)+1)*factor j ^ threshold j ≤ (207/200:ℝ)^threshold j := by
  fin_cases j <;> norm_num [threshold,factor]

theorem fine_ratio (j : Fin 6) {n : ℕ} (hn : threshold j ≤ n) :
    (800:ℝ)*((n:ℝ)+1)*factor j ^ n ≤ (207/200:ℝ)^n := by
  obtain ⟨hf,hg,ht,_⟩ := fine_factor j
  induction n,hn using Nat.le_induction with
  | base => exact start_ratio j
  | succ n hn ih =>
    have hh : (80:ℝ) ≤ n := by exact_mod_cast ht.trans hn
    have he : 800*((n:ℝ)+1+1)*factor j ≤ 800*((n:ℝ)+1)*(207/200) := by
      linarith only [hh,mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (n:ℝ)+1+1)]
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right he (pow_nonneg hf n)]

theorem fine_gain (j : Fin 6) {n : ℕ} (hn : threshold j ≤ n) :
    120*((n:ℝ)+1)*factor j ^ n + 1/100 ≤ Finite.Floor.gain n * (56/10000:ℝ) := by
  have hh : (12:ℝ) ≤ (207/200:ℝ)^n :=
    le_trans (by norm_num : (12:ℝ) ≤ (207/200:ℝ)^80)
      (pow_le_pow_right₀ (by norm_num) ((fine_factor j).2.2.1.trans hn))
  have he := gain_eq n
  rw [pow_succ] at he
  linarith only [he,hh,fine_ratio j hn]

def multiplier (j : Fin 6) (n : ℕ) := ((n:ℝ)+1)*rhythm j n
def provision (j : Fin 6) (n : ℕ) := 120*multiplier j n + decay j n/100


theorem fine_bounds (j : Fin 6) {n : ℕ} (hn : threshold j ≤ n) :
    ((n:ℝ)+3)*provision j n ≤ (Finite.atOrder (Finite.inputs j) n 2:ℝ) ∧
    ((n:ℝ)+3)*(37/500 * provision j n) ≤ (Finite.atOrder (Finite.inputs j) n 3:ℝ) := by
  obtain ⟨hu,hv,he⟩ := trace_gains j
  have ht := NNReal.coe_le_coe.mpr (faster (lower j) hu hv he n)
  push_cast at ht
  have hx : 0 ≤ decay j n := decay_nn j n
  have hy : 0 ≤ provision j n := by
    have := rhythm_nn j n
    unfold provision multiplier
    positivity
  have ha : ((n:ℝ)+4)*provision j n ≤ (Finite.atOrder (Finite.inputs j) n 2:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (fine_gain j hn)
      (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+4) hx)
    unfold decay at hh
    unfold provision multiplier rhythm tempo decay
    rw [mul_pow]
    linarith only [hh,ht]
  refine ⟨by linarith only [ha,hy],?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+4)
  linarith only [(Finite.Extra.costs j n).2,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (n:ℝ)+3)]

end C710.NoBLE.Directed.Spatial.Cut.Strip
