module

public import Insertion.ArcArms
public import Insertion.ArcColumn

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Reassemble the charge of every split line with the improved punctured estimate. -/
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
open Toll (exchange)
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable (q : SpreadCost p A H k l)

def branch (j : Fin 6) (r w : Point) (k l : ℝ) :=
  4*(k*seed j r w) + 2*front j r w*l*(81/1000) +
    2*k*secondSum j r w*slim j + second j r w*k + 2*first j r w*l

theorem insert_bound (h : Zone p j) (hr : Strong p j) (ha : avgBound p j) (r w g : Point) (B C V : Finset Point) :
    ∑ b ∈ B, ∑ c ∈ C, insertCost q j r w g b c V ≤ branch j r w k l := by
  have hh : ∑ b ∈ B, ∑ c ∈ C, 4*(k*(puncture p b*cell p j r w g b c 0 0)) ≤
      4*(k*seed j r w) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (starts h hr ha B C r w g) q.k0) (by norm_num : (0:ℝ) ≤ 4))
    simp only [mul_sum,le_refl]
  simp only [insertCost,extras,sum_add_distrib,branch]
  linarith only [hh,column q h hr ha B C V w g r,centered h hr ha q.k0 B C V r w g,
    arms q h hr ha B C V r w g id (fun _ => 0),arms q h hr ha B C V r w g (fun _ => 0) id]

theorem cover (hg : g = r ∨ g = w) (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (S B C V : Finset Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ b ∈ B, ∑ c ∈ C, Toll.ticket q w (next i r) g a b c V ≤
      20 * branch j r w k l := by
  have ht (b c) : ∑ i, ∑ a ∈ active S r i, Toll.ticket q w (next i r) g a b c V ≤
      20*insertCost q j r w g b c V := by
    simp only [Toll.ticket,insertCost,sum_add_distrib,← mul_sum,mul_add]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (original hg h ha q.k0 S b c)
        (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
    rw [exchange,mul_sum]
    exact sum_le_sum fun v _ => inserted q hg h ha S b c v
  apply le_trans _ (mul_le_mul_of_nonneg_left (insert_bound q h hr ha r w g B C V)
    (by norm_num : (0:ℝ) ≤ 20))
  rw [exchange,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [exchange,mul_sum]
  exact sum_le_sum fun c _ => ht b c

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
