module

public import Insertion.LocalShell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The averaged pair bound keeps both the row and coincidence dependence in the price. -/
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
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def cap (p : unitInterval) (j : Fin 6) (r w g b d z : Point) :=
  2*front j r w + 2*chargeSide g w b d z * shell p r w b

theorem pair (h : Zone p j) (ha : avgBound p j) (hg : g = r ∨ g = w)
    (A : Finset Point) (b c v : Point) {d z : Point}
    (hd : d = c ∨ d = v) (hz : z = c ∨ z = v) :
    ∑ i, ∑ a ∈ active A r i, costAt p w (next i r) g a b c v ≤
      20*cap p j r w g b d z := by
  let M := chargeSide g w b d z
  have hm : 0 ≤ M := side_pos _ _ _ _ _
  have hb := flat h A r w b
  have ht := square h ha hg A b
  apply (sum_le_sum fun i _ => sum_le_sum (s:=active A r i) fun a _ =>
    mul_le_mul_of_nonneg_left (side_bound r w g a b c v hd hz) (joint_nn p w (next i r) a b)).trans
  change (∑ i, ∑ a ∈ active A r i, joint p w (next i r) a b *
    (2*R (a+lead r w g b-g)+2*M)) ≤ 20*(2*front j r w+2*M*shell p r w b)
  simp only [mul_add,sum_add_distrib,mul_left_comm (joint _ _ _ _ _) (2:ℝ),← mul_sum,← sum_mul]
  linarith only [ht,mul_le_mul_of_nonneg_left hb hm]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
