module

public import Insertion.LocalRates

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Check the constant term of each of the three affine moment recurrences. -/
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
open Factors


def baseline (j : Fin 6) := fine_fromPrices j (originS j) (originD j) (originC j)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem next_table (j : Fin 6) :
    (baseline j).meet j + diag j (kTop j) (lTop j) ≤ tempo j*(originS j + adder j/105*ss j) ∧
    (baseline j).apart j + away j (kTop j) (lTop j) ≤ tempo j*(originD j + adder j/105*dd j) ∧
    (baseline j).pastPrice j + away j (kTop j) (lTop j) ≤ tempo j*(originC j + adder j/105*cc j) := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  fin_cases j <;> norm_num [he,originS,originD,originC,adder,baseline,kTop,lTop,diag,away,bound,basis,oldPrice,total,base1,base2,front,firstSum,secondSum,adjBill,
    avgCap,Continuation.initial,Continuation.limits,openCap,fullCap,tD,bandOne,bandTwo,
    bandPlus,bigQ,bigC,bigF,visitRate,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
