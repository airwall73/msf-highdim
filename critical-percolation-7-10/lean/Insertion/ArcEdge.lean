module

public import Insertion.ReserveEdge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Recheck the switch to the matrix bound after improving the charge estimates. -/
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

namespace Arc
open Finite.Floor.Reserve

def levelA (j : Fin 6) : ℝ := ![1390,1677,1890,2141,2444,2813] j / 10^5
def levelB (j : Fin 6) : ℝ := ![1534,2183,2392,2635,2911,3254] j / 10^5
def limit (j : Fin 6) : ℕ := ![10,12,11,9,8,7] j

def credit (j : Fin 6) (n : ℕ) := curve (levelA j) (levelB j) (Strip.factor j) n
def limitBill (j : Fin 6) (n : ℕ) := credit j n * decay j n

set_option maxHeartbeats 5000000 in
theorem checks (j : Fin 6) :
    credit j (limit j) ≤ accumulated j (limit j) ∧
    credit j (limit j+1) ≤ credit j (limit j) + influx j := by
  have hg : 0 < (growth j:ℝ)-1 := by fin_cases j <;> norm_num [growth]
  refine ⟨(mul_le_mul_iff_right₀ hg).mp ?_,?_⟩
  · rw [accumulated,mul_add,Reserve.geometric]
    fin_cases j <;> norm_num [limit,credit,curve,levelA,levelB,Strip.factor,growth,
      Finite.Floor.mark,influx]
  fin_cases j <;> norm_num [limit,credit,curve,levelA,levelB,Strip.factor,influx]

theorem bound (j : Fin 6) {n : ℕ} (hn : limit j ≤ n) :
    ((n:ℝ)+3)*limitBill j n ≤ (Finite.atOrder (Finite.inputs j) n 2:ℝ) ∧
    ((n:ℝ)+3)*(37/500 * limitBill j n) ≤ (Finite.atOrder (Finite.inputs j) n 3:ℝ) := by
  obtain ⟨hf,hg,_⟩ := fine_factor j
  have hh : 0 ≤ levelB j := by fin_cases j <;> norm_num [levelB]
  have hx : 0 ≤ levelA j := by fin_cases j <;> norm_num [levelA]
  have hd := decay_nn j n
  exact Reserve.bounds (by unfold limitBill credit curve; positivity)
    (mul_le_mul_of_nonneg_right (Reserve.extend hf (by linarith only [hg]) hh (checks j).1
      (checks j).2 hn) hd)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
