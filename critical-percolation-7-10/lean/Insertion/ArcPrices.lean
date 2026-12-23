module

public import Insertion.ArcEnd

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Initial and second weighted prices at the two entrances and at the previous site. -/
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

def s0 (j : Fin 6) : ℝ := ![11039,13265,15142,17313,19930,23119] j / 10^6
def d0 (j : Fin 6) : ℝ := ![16633,19308,21680,24415,27702,31698] j / 10^6
def c0 (j : Fin 6) : ℝ := ![13297,15258,17038,19077,21509,24446] j / 10^6
def s1 (j : Fin 6) : ℝ := ![1677,2289,2666,3122,3692,4421] j / 10^6
def d1 (j : Fin 6) : ℝ := ![2236,3045,3494,4039,4718,5586] j / 10^6
def c1 (j : Fin 6) : ℝ := ![1573,2184,2476,2828,3259,3803] j / 10^6

def opening (j : Fin 6) := fine_fromPrices j (pinEnd j) (offEnd j) (max (pinEnd j) (offEnd j))

def roundOne (j : Fin 6) := fine_fromPrices j (s0 j) (d0 j) (c0 j)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
