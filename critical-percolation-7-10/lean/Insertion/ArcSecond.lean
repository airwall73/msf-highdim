module

public import Insertion.ArcPrices
public import Insertion.ArcCharge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Charge the next step without merging the three prices. -/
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
open Factors
open Local (kTop lTop)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem second_prices (j : Fin 6) :
    (roundOne j).meet j + diag j (kTop j) (lTop j) ≤ s1 j ∧
    (roundOne j).apart j + away j (kTop j) (lTop j) ≤ d1 j ∧
    (roundOne j).pastPrice j + away j (kTop j) (lTop j) ≤ c1 j := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  fin_cases j <;> norm_num [he,s0,d0,c0,s1,d1,c1,roundOne,kTop,lTop,Arc.diag,Arc.away,amount,onPath,loadRate,regular,high,rareCost,size,previousBill,carried,branch,
    seed,first,second,extra,Local.front,Local.firstSum,Local.secondSum,adjBill,slim,
    avgCap,Continuation.initial,Continuation.limits,openCap,fullCap,tD,bandOne,bandTwo,
    bandPlus,bigQ,bigC,bigF,visitRate,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
