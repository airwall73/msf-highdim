module

public import Insertion.ArcPrices

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Check both moment entrances against the exact matrix recurrence at N = 2 and N = 3. -/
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
open Local (kTop lTop)

def nearS (j : Fin 6) (n : ℕ) := if n = 0 then s0 j else s1 j
def nearD (j : Fin 6) (n : ℕ) := if n = 0 then d0 j else d1 j
def nearC (j : Fin 6) (n : ℕ) := if n = 0 then c0 j else c1 j

set_option maxRecDepth 6000 in
set_option maxHeartbeats 45000000 in
theorem small_rows (j : Fin 6) {n : ℕ} (hn : n < 2) :
    ((n:ℝ)+3)*rootEstimate (nearS j n) (nearD j n) (rhythm j n*kTop j) (rhythm j n*lTop j) ≤ rate j n 2 ∧
    ((n:ℝ)+3)*directedEstimate (nearS j n) (nearD j n) (rhythm j n*kTop j) (rhythm j n*lTop j)
      (massFloor j n) ≤ rate j n 3 := by
  interval_cases n <;> fin_cases j <;>
    norm_num [nearS,nearD,s0,d0,s1,d1,kTop,lTop,rootEstimate,directedEstimate,massFloor,rhythm,tempo,factor,max_def,
      rootBill,deletedBill,insideBill,bondBill,
      Finite.Floor.base,decay,rho,rate,Finite.atOrder,Finite.exactTerm,
      Finite.inputs,Finite.m0,Finite.m1,Finite.m2,Finite.m3,Finite.m4,Finite.m5,
      Finite.exactState,Finite.step,Finite.start,Finite.vm,Finite.mv,Finite.dot,Finite.vector,
      Finite.units,Finite.scale,Fin.sum_univ_three,Finite.tr,Finite.Vec.atFin,Finite.Mat.atFin]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
