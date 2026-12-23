module

public import Insertion.ClearData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Charge each endpoint separately at the Arc.first step. -/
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
open Arc
open Factors


set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem begin_table (j : Fin 6) :
    (Arc.opening j).meet j + diag j (closePrice j 0) (gapPrice j 0) ≤ Arc.s0 j ∧
    (Arc.opening j).apart j + bothSides j (closePrice j 0) (gapPrice j 0) ≤ entryD j ∧
    (Arc.opening j).pastPrice j + bothSides j (closePrice j 0) (gapPrice j 0) ≤ entryC j := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  fin_cases j <;> norm_num [he,bothSides,homeBill,homeOld,homeSplit,remoteBill,remoteLoad,remotePath,Arc.s0,entryD,entryC,Arc.opening,closePrice,gapPrice,pinEnd,
    coreSquare,Arc.offEnd,endFee,endBand,pAverage,pairRise,neighborPair,fSame,fAverage,nearPrice,
    farPrice,Arc.diag,Arc.amount,Arc.onPath,Arc.loadRate,Arc.regular,Arc.high,Arc.rareCost,Arc.size,Arc.previousBill,Arc.carried,Arc.branch,
    Arc.seed,Arc.first,Arc.second,Arc.extra,Local.front,Local.firstSum,Local.secondSum,adjBill,Arc.slim,
    avgCap,Continuation.initial,Continuation.limits,openCap,fullCap,tD,bandOne,bandTwo,
    bandPlus,bigQ,bigC,bigF,visitRate,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]


end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
