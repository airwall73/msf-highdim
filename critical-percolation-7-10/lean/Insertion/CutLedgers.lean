module

public import Insertion.CutDenOne

@[expose] public section


/-! M22–M25, lines 1577–1592. Explicit upper bounds for the four
conversion sums. The variables u, v, w denote the three positive
reciprocals for μ, μ² and the geometric ratio, respectively. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Prices

variable (j : Fin 6) (P m u v q w : ℝ)

def rad :=
  let d := figures j
  d.X - 676/10^5 + (m * (20*(v * (d.I-392/10^5+Finite.lowZero j 3 + m*d.I))) +
    P*d.X*(20*(d.I*u))) + (m+P*d.X)*(20*(d.I*u))*(q*w)

def phi :=
  let d := figures j
  let L := m+P*d.X
  let E := d.Ie+m*d.I₀
  let c := P*d.X'*(20*(d.I*u)) + L*(20*(E*v))
  d.X' - 676/10^5 + c + (c*(q*w) + L*(20*(E*v))*(q*w^2))

def first (a b : Figures) (P m v : ℝ) :=
  v*(m*(20*(P*a.X'))+P*(20*(b.X'+b.X)))-69/10^4

def coeff :=
  let d := figures j
  P*d.X'*(20*u)+(m+P*d.X)*(20*v)

def incr :=
  let d := figures j
  (m+P*d.X)*(20*(20*P*(d.Ie+m*d.I₀)*v*u))

def tail :=
  coeff j P m u v*(q^2*w) + incr j P m u v*(q*w^2+q*w)

def absDen :=
  first (figures j) (figures j) P m v + (coeff j P m u v*q + incr j P m u v) +
    tail j P m u v q w

def signDen :=
  let d := figures j
  let a := sideCost j true
  let b := sideCost j false
  let E := d.Ie+m*d.I₀
  first a b P m v + (m * (20 * (v*(v*(P*oneCap a b m)))) +
    (P*d.X'*(20*(u*q)) + P*d.X*(20*(v*q+20*P*E*v*u)))) + tail j P m u v q w

def ceiling (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :=
  f (5315/100000) (5315/100000) (10562/10000) (100284/100000) (68/10000) (1007/1000)

structure Fits (j : Fin 6) (M R e S : ℝ) : Prop where
  radius : ceiling (rad j) ≤ e
  numerator : ceiling (phi j) ≤ M
  absolute : ceiling (absDen j) ≤ R
  signed : ceiling (signDen j) ≤ S

end Prices

end C710.NoBLE.Directed.Spatial.Cut
