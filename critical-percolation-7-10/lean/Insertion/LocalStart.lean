module

public import Insertion.LocalRates

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Place the first weighted step inside each initial vector. The three prices are kept separate. -/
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

set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem entry_table (j : Fin 6) :
    (entry j).meet j + diag j (closePrice j 0) (gapPrice j 0) ≤ originS j ∧
    (entry j).apart j + away j (closePrice j 0) (gapPrice j 0) ≤ originD j ∧
    (entry j).pastPrice j + away j (closePrice j 0) (gapPrice j 0) ≤ originC j := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  fin_cases j <;> norm_num [he,originS,originD,originC,entry,closePrice,gapPrice,pinEnd,
    coreSquare,offEnd,endFee,endBand,pAverage,pairRise,neighborPair,fSame,fAverage,nearPrice,
    farPrice,diag,away,bound,basis,oldPrice,total,base1,base2,front,firstSum,secondSum,adjBill,
    avgCap,Continuation.initial,Continuation.limits,openCap,fullCap,tD,bandOne,bandTwo,
    bandPlus,bigQ,bigC,bigF,visitRate,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
