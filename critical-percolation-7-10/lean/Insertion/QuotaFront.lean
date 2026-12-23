module

public import Insertion.QuotaStep

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Entrance prices at orders two and three are compared directly. The remaining orders use the linear lower row. -/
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

def frontA (j : Fin 6) (n : ℕ) := principal j + (n:ℝ)*increment j
def frontR (j : Fin 6) (n : ℕ) := frontA j n + rootBill (frontA j n*(106/100)) (2/1000) (12/1000)
def frontD (j : Fin 6) (n : ℕ) := deletedBill (frontA j n*(106/100)) (2/1000) (12/1000) +
  (frontA j n + (Finite.Floor.base j:ℝ))/20

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem opening (j : Fin 6) {n : ℕ} (hn : n < 2) :
    ((n:ℝ)+3)*(frontR j n*decay j n) ≤ rate j n 2 ∧
    ((n:ℝ)+3)*(frontD j n*decay j n) ≤ rate j n 3 := by
  interval_cases n <;> fin_cases j <;>
    norm_num [frontR,frontD,frontA,principal,increment,rootBill,deletedBill,insideBill,bondBill,
      Finite.Floor.mark,Finite.Floor.base,decay,rho,rate,Finite.atOrder,Finite.exactTerm,
      Finite.inputs,Finite.m0,Finite.m1,Finite.m2,Finite.m3,Finite.m4,Finite.m5,
      Finite.exactState,Finite.step,Finite.start,Finite.vm,Finite.mv,Finite.dot,Finite.vector,
      Finite.units,Finite.scale,Fin.sum_univ_three,Finite.tr,Finite.Vec.atFin,Finite.Mat.atFin]

set_option maxHeartbeats 7000000 in
theorem front_linear (j : Fin 6) {n : ℕ} (hn : 2 ≤ n) :
    frontR j n ≤ ((n:ℝ)+2+1/2)*(Finite.Floor.mark j:ℝ) ∧
    frontD j n ≤ 37/500*((n:ℝ)+2)*(Finite.Floor.mark j:ℝ) := by
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  fin_cases j <;> norm_num [frontR,frontD,frontA,principal,increment,rootBill,deletedBill,
    insideBill,bondBill,Finite.Floor.mark,Finite.Floor.base] <;> constructor <;> linarith only [hh]

theorem front_rates (j : Fin 6) (n : ℕ) :
    ((n:ℝ)+3)*(frontR j n*decay j n) ≤ rate j n 2 ∧
    ((n:ℝ)+3)*(frontD j n*decay j n) ≤ rate j n 3 := by
  rcases lt_or_ge n 2 with hn|hn
  · exact opening j hn
  obtain ⟨ha,hb⟩ := front_linear j hn
  obtain ⟨_,_,hc,hd⟩ := Finite.Floor.allowance j n
  have hp : 0 ≤ ((n:ℝ)+3)*decay j n := mul_nonneg (by positivity) (decay_nn _ _)
  have hx := mul_nonneg (NNReal.coe_nonneg (Finite.Floor.mark j)) (decay_nn j n)
  unfold traceFloor at hc hd
  constructor
  · apply le_trans _ hc
    linarith only [mul_le_mul_of_nonneg_right ha hp,hx,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hx]
  apply le_trans _ hd
  linarith only [mul_le_mul_of_nonneg_right hb hp]

end C710.NoBLE.Directed.Spatial.Cut.Strip
