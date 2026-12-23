module

public import Insertion.RapidData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Certify the revised affine propagation constants. -/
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

namespace Rapid
open Factors
open Arc
theorem starts_fit (j : Fin 6) : d0 j ≤ originD j ∧ c0 j ≤ originC j := by
  fin_cases j <;> norm_num [d0,c0,originD,originC]

def baseline (j : Fin 6) := fine_fromPrices j (s0 j) (originD j) (originC j)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem next_table (j : Fin 6) :
    (baseline j).meet j + Arc.diag j (kTop j) (lTop j) ≤ tempo j*(s0 j + adder j/105*ss j) ∧
    (baseline j).apart j + Arc.away j (kTop j) (lTop j) ≤ tempo j*(originD j + adder j/105*dd j) ∧
    (baseline j).pastPrice j + Arc.away j (kTop j) (lTop j) ≤ tempo j*(originC j + adder j/105*cc j) := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  fin_cases j <;> norm_num [he,s0,originD,originC,adder,baseline,kTop,lTop,Arc.diag,Arc.away,Arc.amount,Arc.onPath,Arc.loadRate,Arc.regular,Arc.high,Arc.rareCost,Arc.size,Arc.previousBill,Arc.carried,Arc.branch,
    Arc.seed,Arc.first,Arc.second,Arc.extra,Local.front,Local.firstSum,Local.secondSum,adjBill,Arc.slim,
    avgCap,Continuation.initial,Continuation.limits,openCap,fullCap,tD,bandOne,bandTwo,
    bandPlus,bigQ,bigC,bigF,visitRate,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
