module

public import Insertion.LocalVisit

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Exact rational prices for the initial affine vector, the increment and the two gap parameters. -/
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

def kTop (j : Fin 6) : ℝ := ![121,128,132,138,144,151] j / 10^5
def lTop (j : Fin 6) : ℝ := ![607,919,961,1011,1072,1149] j / 10^5
def originS (j : Fin 6) : ℝ := ![16258,19800,22684,26022,30046,34950] j / 10^6
def originD (j : Fin 6) : ℝ := ![25567,30692,33593,36560,39839,45360] j / 10^6
def originC (j : Fin 6) : ℝ := ![22917,29715,32302,35194,38420,42958] j / 10^6
def adder (j : Fin 6) : ℝ := ![204,291,316,347,384,426] j / 10^4
def envelope (j : Fin 6) : ℝ := ![234,334,362,397,438,486] j / 10^4
def finish (j : Fin 6) : ℕ := ![23,25,23,21,20,19] j

set_option maxRecDepth 6000 in
set_option maxHeartbeats 55000000 in
theorem spread_table (j : Fin 6) :
    visitRate j (coverRow j) ≤ kTop j ∧ feeAfter j (last j) ≤ lTop j ∧
    feeAfter j (coverRow j) ≤ tempo j * lTop j := by
  fin_cases j <;> norm_num [kTop,lTop,visitRate,feeAfter,stepBand,bandOne,bandTwo,bandPlus,
    bigQ,bigC,bigF,max_def,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
