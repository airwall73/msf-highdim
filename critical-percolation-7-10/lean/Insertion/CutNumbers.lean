module

public import Insertion.CutLedgers

@[expose] public section


/-! M24–M25 (1586–1592). Exact rational checks for the six numerical boxes. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Prices
open C710.NoBLE.Finite

set_option maxHeartbeats 6000000 in
theorem fits_start :
    Fits 0 1 1 (error startLimits) (val startLimits.trace) := by
  constructor <;> norm_num [error,startLimits,Finite.val,ceiling,rad,phi,absDen,signDen,first,tail,coeff,incr,oneCap,figures,sideCost,
      partialCap,combined,lowZero,lowOne,diagramBudget,matrixTotal,totals,values,Finite.units,Finite.scale,
      t0,t1,t2,t3,t4,t5,envelope]

set_option maxHeartbeats 18000000 in
theorem fits_row (i : Fin 5) :
    Fits i.succ (fine (budget i).B) (fine (budget i).r)
      (fine (budget i).e) (fine (budget i).S) := by
  fin_cases i <;> constructor <;> norm_num [fine,budget,ceiling,rad,phi,absDen,signDen,first,tail,coeff,incr,oneCap,figures,sideCost,
      partialCap,combined,lowZero,lowOne,diagramBudget,matrixTotal,totals,values,Finite.units,Finite.scale,
      t0,t1,t2,t3,t4,t5,envelope]

end Prices

end C710.NoBLE.Directed.Spatial.Cut
