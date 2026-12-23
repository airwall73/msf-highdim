module

public import Insertion.ClearData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Check the three affine inequalities for the first update. -/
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

namespace Clear
open Factors
open Rapid (kTop lTop)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem second_table (j : Fin 6) :
    (entering j).meet j + Arc.diag j (kTop j) (lTop j) ≤ tempo j*(baseS j + adder j/105*ss j) ∧
    (entering j).apart j + bothSides j (kTop j) (lTop j) ≤ tempo j*(baseD j + adder j/105*dd j) ∧
    (entering j).pastPrice j + bothSides j (kTop j) (lTop j) ≤ tempo j*(baseC j + adder j/105*cc j) := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  fin_cases j <;> norm_num [he,bothSides,homeBill,homeOld,homeSplit,remoteBill,remoteLoad,remotePath,baseS,baseD,baseC,adder,entering,Arc.s0,entryD,entryC,kTop,lTop,Arc.diag,Arc.amount,Arc.onPath,Arc.loadRate,Arc.regular,Arc.high,Arc.rareCost,Arc.size,Arc.previousBill,Arc.carried,Arc.branch,
    Arc.seed,Arc.first,Arc.second,Arc.extra,Local.front,Local.firstSum,Local.secondSum,adjBill,Arc.slim,
    avgCap,Continuation.initial,Continuation.limits,openCap,fullCap,tD,bandOne,bandTwo,
    bandPlus,bigQ,bigC,bigF,visitRate,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]


end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
