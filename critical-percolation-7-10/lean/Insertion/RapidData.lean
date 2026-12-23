module

public import Insertion.ArcCut

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Smaller geometric upper bounds on the incoming mass and hence on the accumulated charge. -/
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

namespace Rapid

def weight0 (j : Fin 6) : ℝ := ![13920,14350,14642,14957,15303,15692] j / 16000

def kTop (j : Fin 6) : ℝ := ![1048,1143,1208,1282,1369,1472] j / 10^6
def lTop (j : Fin 6) : ℝ := ![5273,8241,8791,9444,10253,11263] j / 10^6
def originD (j : Fin 6) : ℝ := ![17383,21636,24145,27063,30569,34851] j / 10^6
def originC (j : Fin 6) : ℝ := ![14597,19475,21694,24287,27404,31224] j / 10^6
def adder (j : Fin 6) : ℝ := ![11980,17681,19762,22237,25184,28828] j / 10^6

theorem positive (j : Fin 6) : 0 ≤ weight0 j := by fin_cases j <;> norm_num [weight0]

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
