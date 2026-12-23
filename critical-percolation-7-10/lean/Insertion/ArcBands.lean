module

public import Insertion.ArcCell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the exact origin bound for the unshifted triangle and an explicit price for the exceptional site in each translated sum. -/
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
open Local
open Toll (slide small)
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def first (j : Fin 6) (o w : Point) :=
  2*front j o w*(81/1000) + 2*slim j*firstSum j o w + 7/100*extra j

def seed (j : Fin 6) (o w : Point) :=
  2*front j o w*closedPrice j + 2*slim j*firstSum j o w

def second (j : Fin 6) (o w : Point) :=
  2*front j o w*(42/100) + 2*slim j*secondSum j o w + 9/100*extra j

theorem starts (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (B C : Finset Point) (o w g : Point) :
    ∑ b ∈ B, ∑ c ∈ C, puncture p b * cell p j o w g b c 0 0 ≤ seed j o w := by
  have he : ∑ b ∈ B, puncture p b * reduced p 2 (b-((0:Point)-0)) ≤ closedPrice j := by
    simpa only [sub_zero] using paired_legs h B
  simpa only [zero_mul,add_zero,seed] using total h ha B C o w g 0 0 (puncture_nn p)
    (show puncture p (0-0) ≤ 0 by simp [puncture]) he (shell_one h hr B o w)

theorem coat (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (B C : Finset Point) (o w g r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, puncture p b * cell p j o w g b c r z ≤ first j o w :=
  total h ha B C o w g r z (puncture_nn p) (small h _).1
    ((fold_at h.sub 2 B (r-z)).trans (small h _).2.2) (shell_one h hr B o w)

theorem wide (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (B C : Finset Point) (o w g r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, reduced p 2 b * cell p j o w g b c r z ≤ second j o w :=
  total h ha B C o w g r z (reduced_nn p 2) (small h _).2.1 (slide h B (r-z)) (shell_two h hr B o w)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
