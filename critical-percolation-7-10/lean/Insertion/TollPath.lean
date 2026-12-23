module

public import Insertion.TollLead
public import Insertion.TollSum

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The marked line ending at the double connection costs one translated gap and one ceiling. -/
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

def path (w x g a c v : Point) :=
  (X p root c * (T p v * q.slope (c-v))) * costAt p w x g a v c v

theorem path_nn (w x g a c v : Point) : 0 ≤ path q w x g a c v :=
  mul_nonneg (mul_nonneg measureReal_nonneg (mul_nonneg (T_nn _ _) (q.pos _)))
    (costAt_nn _ _ _ _ _ _ _ _)

theorem path_total (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (S C V : Finset Point) :
    ∑ i ∈ I, ∑ a ∈ S, ∑ c ∈ C, ∑ v ∈ V, path q w (next i r) g a c v ≤
      (I.card:ℝ) * (202/1000 * (k+l)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (price_sum h C) (add_nonneg q.k0 q.l0)) (Nat.cast_nonneg I.card))
  rw [sum_mul,mul_sum,exchange]
  refine sum_le_sum fun c _ => ?_
  have hh : ∑ v ∈ V, T p v*q.slope (c-v) ≤ k+l := by
    simpa only [sub_zero] using q.across V 0 c
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (mul_nonneg measureReal_nonneg (price_nn c))) (Nat.cast_nonneg I.card))
  rw [mul_sum,mul_sum,exchange]
  refine sum_le_sum fun v _ => ?_
  simp only [path,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (lead_total hv h ha S c v)
    (mul_nonneg measureReal_nonneg (mul_nonneg (T_nn _ _) (q.pos _)))).trans_eq (by ring)

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
