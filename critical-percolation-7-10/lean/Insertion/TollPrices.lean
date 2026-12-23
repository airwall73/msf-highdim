module

public import Insertion.TollCharge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Prices for the initial step and each later insertion using the translated gaps for the actual unweighted profiles. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}

open Factors
set_option maxRecDepth 6000 in
set_option maxHeartbeats 35000000 in
theorem first_cost (j : Fin 6) :
    bill (closePrice j 0) (gapPrice j 0) ≤ 6/100 := by
  fin_cases j <;> norm_num [bill,rate,closePrice,gapPrice,visitRate,max_def,endFee,endBand,bandOne,bandTwo,bigQ,bigC,bigF,force,coverRow,refineStep,fine_fromPrices,fine_splitBase,ss,dd,cc,tempo,factor,rho,fromPrices,meet,apart,pastPrice,last,commonBase,splitBase,zMax,
    coreMass,costP,costU,costQ,costC,costPair,costCube,incU,incQ,incC,stepFee,mD,
    tripleOff,closedPrice,tripleRise,L,alpha,d,rowFourier,Continuation.outer,Numeric.endpoint,
    pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale,
    meanFour,shortFour]


theorem first (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) :
    Travel p A S 1 (23/10000*ss j) (23/10000*dd j) (23/10000*cc j) ∧
      atPivot p A S 1 (23/10000*ss j) := by
  have he : principal j ≤ 21/1000 := by
    fin_cases j <;> norm_num [principal,Finite.Floor.mark]
  obtain ⟨hs,hd,hc⟩ := entry_fits j
  unfold entry at hs hd hc
  obtain ⟨_,_,u₁,ad,ac,_⟩ := fine_ranges j
  obtain ⟨hf⟩ := spread_mass h hw hr A S 0
  apply (terminal_visit h hw ha A S).1.fine_push h hw hr (charges hf h ha (massAtEnd_nn h A S 0))
  · linarith only [hs,u₁,he,first_cost j]
  · linarith only [hd,ad,he,first_cost j]
  linarith only [hc,ac,he,first_cost j]

theorem repeated (j : Fin 6) (n : ℕ) :
    bill (nearRate j n) (farRate j n) ≤ rhythm j n * (69/10000) := by
  unfold bill rate zMax
  obtain ⟨a,b⟩ := fine_prices j n
  linarith only [a,b,rhythm_nn j n]

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
