module

public import Insertion.RapidData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Separate the two locations of an off-diagonal arrival. Use an affine bound from the second update onward. -/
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
open Arc (slim seed first second size)
open Local
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}


def remoteLoad (j : Fin 6) (r w : Point) (k l : ℝ) :=
  avgCap j*(k+l)+(front j r w-avgCap j)*(7/100*k)

def remotePath (j : Fin 6) (r w : Point) (k l : ℝ) :=
  1018/1000 * remoteLoad j r w k l + 2*tD j*size r w*(k+l)

def homeOld (j : Fin 6) (r w : Point) (k l : ℝ) :=
  (k+l)*(91/1000)*front j r w + (k*fullCap j+l*slim j)*(28/1000)

def homeSplit (j : Fin 6) (r w : Point) (k l : ℝ) :=
  4*(k*seed j r w) + front j r w*l*(81/1000) +
    k*secondSum j r w*slim j + second j r w*k + 2*Arc.first j r w*l

def homeBill (j : Fin 6) (r w : Point) (k l : ℝ) :=
  zMax * (1009/1000*Arc.loadRate j r w k l + homeOld j r w k l + homeSplit j r w k l/2)

def remoteBill (j : Fin 6) (r w : Point) (k l : ℝ) :=
  zMax * (remotePath j r w k l + Arc.previousBill j r w k l + Arc.branch j r w k l/2)

def bothSides (j : Fin 6) (k l : ℝ) := max (homeBill j 0 east k l) (remoteBill j 0 east k l)

def baseS (j : Fin 6) : ℝ := ![10415,11312,13060,15065,17480,20411] j / 10^6
def baseD (j : Fin 6) : ℝ := ![15185,17475,19611,22075,25036,28639] j / 10^6
def baseC (j : Fin 6) : ℝ := ![12757,16468,18410,20672,23396,26733] j / 10^6
def adder (j : Fin 6) : ℝ := ![10605,15742,17607,19823,22467,25738] j / 10^6

def entryD (j : Fin 6) : ℝ := ![15239,17670,19850,22365,25389,29069] j / 10^6
def entryC (j : Fin 6) : ℝ := ![11903,13621,15208,17026,19196,21816] j / 10^6

def baseline (j : Fin 6) := fine_fromPrices j (baseS j) (baseD j) (baseC j)
def entering (j : Fin 6) := fine_fromPrices j (Arc.s0 j) (entryD j) (entryC j)

end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
