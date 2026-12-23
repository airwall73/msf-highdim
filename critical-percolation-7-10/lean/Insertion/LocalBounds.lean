module

public import Insertion.LocalRates

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Check the six transition indices, then use the monotone normalized envelope. -/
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

namespace Local

def supply (j : Fin 6) (n : ℕ) := envelope j*multiplier j n + decay j n/100

set_option maxHeartbeats 6000000 in
theorem at_limit (j : Fin 6) :
    envelope j*((finish j:ℝ)+1)*Strip.factor j ^ finish j + 1/100 ≤ (Finite.Floor.gain (finish j):ℝ) * (56/10000) := by
  have ht : envelope j*((finish j:ℝ)+1)*Strip.factor j ^ finish j + 1/100 ≤
      16/100*((207/200:ℝ)^(finish j+1)-1) := by
    fin_cases j <;> norm_num [finish,envelope,Strip.factor]
  linarith only [ht,gain_eq (finish j)]

theorem sufficient (j : Fin 6) {n : ℕ} (hn : finish j ≤ n) :
    envelope j*((n:ℝ)+1)*Strip.factor j ^ n + 1/100 ≤ (Finite.Floor.gain n:ℝ) * (56/10000) := by
  obtain ⟨hf,hg,_⟩ := fine_factor j
  induction n,hn using Nat.le_induction with
  | base => exact at_limit j
  | succ n hn ih =>
    have ht : (finish j:ℝ) ≤ n := by exact_mod_cast hn
    have h₀ : ((finish j:ℝ)+1+1)*Strip.factor j ≤ (finish j:ℝ)+1 := by
      fin_cases j <;> norm_num [finish,Strip.factor]
    have he : ((n:ℝ)+1+1)*Strip.factor j ≤ n+1 := by
      linarith only [ht,h₀,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht)]
    have hx := gain_eq (n+1)
    rw [pow_succ] at hx
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,hx,gain_eq n,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (show 0 ≤ envelope j by fin_cases j <;> norm_num [envelope])) (pow_nonneg hf n),
      NNReal.coe_nonneg (Finite.Floor.gain n)]

theorem bounds (j : Fin 6) {n : ℕ} (hn : finish j ≤ n) :
    ((n:ℝ)+3)*supply j n ≤ (Finite.atOrder (Finite.inputs j) n 2:ℝ) ∧
    ((n:ℝ)+3)*(37/500 * supply j n) ≤ (Finite.atOrder (Finite.inputs j) n 3:ℝ) := by
  obtain ⟨hu,hv,he⟩ := trace_gains j
  have ht := NNReal.coe_le_coe.mpr (faster (lower j) hu hv he n)
  push_cast at ht
  have hx : 0 ≤ decay j n := decay_nn j n
  have hy : 0 ≤ supply j n := by
    have := rhythm_nn j n
    have hf : 0 ≤ envelope j := by fin_cases j <;> norm_num [envelope]
    unfold supply multiplier
    positivity
  have ha : ((n:ℝ)+4)*supply j n ≤ (Finite.atOrder (Finite.inputs j) n 2:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (sufficient j hn)
      (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+4) hx)
    unfold decay at hh
    unfold supply multiplier rhythm tempo decay
    rw [mul_pow]
    linarith only [hh,ht]
  refine ⟨by linarith only [ha,hy],?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+4)
  linarith only [(Finite.Extra.costs j n).2,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (n:ℝ)+3)]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
