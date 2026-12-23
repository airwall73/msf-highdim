module

public import Insertion.TollArray

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum the charge on all marked split lines, including the three vertex cases. -/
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
variable (q : SpreadCost p A H k l) {r w g : Point} {I : Finset Dir}

theorem exchange (S : Dir → Finset Point) (B : Finset Point) (f : Dir → Point → Point → ℝ) :
    (∑ i ∈ I, ∑ a ∈ S i, ∑ b ∈ B, f i a b) = ∑ b ∈ B, ∑ i ∈ I, ∑ a ∈ S i, f i a b := by
  rw [sum_comm (s:=B)]
  exact sum_congr rfl fun i _ => sum_comm

def insertCost (w g s b c : Point) (V : Finset Point) :=
  4*(k*(puncture p b*cell p w g s b c 0 0)) + ∑ v ∈ V, extras q w g s b c v

theorem insert_total (h : Zone p j) (w g s : Point) (B C V : Finset Point) :
    ∑ b ∈ B, ∑ c ∈ C, insertCost q w g s b c V ≤ 96/100*k + 255/1000*l := by
  have hh : ∑ b ∈ B, ∑ c ∈ C, 4*(k*(puncture p b*cell p w g s b c 0 0)) ≤ 4*(k*(116/1000)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (band1 h B C w g s 0 0) q.k0) (by norm_num : (0:ℝ) ≤ 4))
    simp only [mul_sum,le_refl]
  simp only [insertCost,extras,sum_add_distrib]
  linarith only [hh,axis_sum q h B C V w g s,center_sum h q.k0 B C V w g s,
    arm_sum q h B C V w g s id (fun _ => 0),
    arm_sum q h B C V w g s (fun _ => 0) id,q.k0,q.l0]

theorem enclosed (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (S : Dir → Finset Point) (B C V : Finset Point) :
    ∑ i ∈ I, ∑ a ∈ S i, ∑ b ∈ B, ∑ c ∈ C, ticket q w (next i r) g a b c V ≤
      (I.card:ℝ) * (96/100*k + 255/1000*l) := by
  have ht (b c) : ∑ i ∈ I, ∑ a ∈ S i, ticket q w (next i r) g a b c V ≤
      ∑ i ∈ I, insertCost q w g (next i r-w) b c V := by
    simp only [ticket,insertCost,sum_add_distrib,← mul_sum]
    have ho := original hv h ha q.k0 S b c
    simp only [← mul_sum] at ho
    refine add_le_add (mul_le_mul_of_nonneg_left ho (by norm_num)) ?_
    rw [exchange,sum_comm (s:=I)]
    exact sum_le_sum fun v _ => inserted q hv h ha S b c v
  have hh := sum_le_sum (s:=I) fun i _ => insert_total q h w g (next i r-w) B C V
  rw [sum_const,nsmul_eq_mul] at hh
  apply le_trans _ hh
  rw [exchange,sum_comm (s:=I)]
  refine sum_le_sum fun b _ => ?_
  rw [exchange,sum_comm (s:=I)]
  exact sum_le_sum fun c _ => ht b c

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
