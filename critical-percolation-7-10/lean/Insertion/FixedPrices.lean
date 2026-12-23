module

public import Insertion.FixedBox

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Exact small-set thresholds for the original two profiles. -/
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

namespace Fixed
open Factors
variable {A : Finset Point} {H : Feed} {s d c : ℝ} {n : ℕ}

def lastN (j : Fin 6) : ℕ := ![3,2,2,2,1,0] j
def steadyN (j : Fin 6) : ℕ := ![5,5,5,6,6,6] j
def budget (j : Fin 6) (n : ℕ) (c : ℝ) :=
  max (Arc.diag j (peak n c) (band n c)) (Clear.bothSides j (peak n c) (band n c))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 65000000 in
theorem prices (j : Fin 6) :
    budget j (lastN j) ((last j).pastPrice j) ≤ 3/1000 ∧
    budget j (steadyN j) ((Factors.initial j).pastPrice j) ≤ recurring j := by
  have he : (0:Point) ≠ east := Ne.symm (Plaquette.ne_zero _)
  fin_cases j <;> norm_num [he,budget,peak,band,lastN,steadyN,recurring,Factors.initial,Factors.advance,
    Clear.bothSides,Clear.homeBill,Clear.homeOld,Clear.homeSplit,Clear.remoteBill,Clear.remoteLoad,Clear.remotePath,
    Arc.diag,Arc.amount,Arc.onPath,Arc.loadRate,Arc.regular,Arc.high,Arc.rareCost,Arc.size,Arc.previousBill,Arc.carried,Arc.branch,
    Arc.seed,Arc.first,Arc.second,Arc.extra,Local.front,Local.firstSum,Local.secondSum,adjBill,Arc.slim,
    avgCap,Continuation.initial,Continuation.limits,openCap,fullCap,tD,bandOne,bandTwo,
    bandPlus,bigQ,bigC,bigF,visitRate,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Fixed

end C710.NoBLE.Directed.Spatial.Cut.Strip
