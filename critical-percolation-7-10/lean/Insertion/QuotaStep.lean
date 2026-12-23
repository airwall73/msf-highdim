module

public import Insertion.FineDepth

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Exact numerical prices for a short-order induction with two distinct charges. -/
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

open Factors

def unitRow (j : Fin 6) := fine_fromPrices j 1 (106/100) (58/100)
def entry (j : Fin 6) := fine_fromPrices j (pinEnd j) (offEnd j) (max (pinEnd j) (offEnd j))
def principal (j : Fin 6) := 216/100 * (Finite.Floor.mark j:ℝ)
def increment (j : Fin 6) := 67/100 * (Finite.Floor.mark j:ℝ)
def recurring (j : Fin 6) : ℝ := ![27,34,40,49,59,73] j / 100000
def quota (j : Fin 6) (n : ℕ) := (principal j + (n:ℝ)*increment j)*decay j n

def fits (j : Fin 6) (a b : ℝ) :=
  a ≤ (rho j:ℝ)*b ∧ principal j*a + recurring j ≤ (principal j+increment j)*(rho j:ℝ)*b

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem unit_fits (j : Fin 6) :
    fits j ((unitRow j).meet j) 1 ∧ fits j ((unitRow j).apart j) (106/100) ∧
      fits j ((unitRow j).pastPrice j) (58/100) := by
  fin_cases j <;> norm_num [fits,unitRow,principal,increment,recurring,Finite.Floor.mark,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem entry_fits (j : Fin 6) :
    (entry j).meet j + 3/1000 ≤ principal j ∧
    (entry j).apart j + 3/1000 ≤ principal j*(106/100) ∧
    (entry j).pastPrice j + 3/1000 ≤ principal j*(58/100) := by
  fin_cases j <;> norm_num [entry,principal,Finite.Floor.mark,fine_fromPrices,fine_splitBase,pinEnd,coreSquare,offEnd,visitRate,max_def,endFee,endBand,
    bandOne,bandTwo,bigQ,bigC,bigF,avgCap,Continuation.initial,Continuation.limits,
    openCap,fullCap,pAverage,pairRise,tD,neighborPair,fSame,fAverage,nearPrice,farPrice,rho,Factors.initial,advance,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end C710.NoBLE.Directed.Spatial.Cut.Strip
