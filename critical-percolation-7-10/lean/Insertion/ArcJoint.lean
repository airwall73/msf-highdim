module

public import Insertion.ArcLoop

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A previous visit has zero shift if its site is the reference point. -/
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
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable (q : SpreadCost p A H k l)

theorem joint_mark (h : Zone p j) (hn : 0 ≤ H) (o : Node) (w g a u z : Point) :
    T p (a-w)*(pointPrice (commonLine p o a u) o.origin z * toll p A H g o.block u z) ≤
      path q w o.origin g a (u-a) (z-a) +
      (T p (a-w)*restricted p o.block o.origin a) * turn q g a u z := by
  have hd := mul_le_mul_of_nonneg_left (q.any o.block u z) (shiftFee_nn g u z)
  have hs : 0 ≤ straight p o.origin a u z :=
    mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) measureReal_nonneg
  have hx : 0 ≤ restricted p o.block o.origin a * leftOver p a u z :=
    mul_nonneg (res_nn _ _ _ _) (leftOver_nn _ _ _ _)
  have ht := mul_le_mul (twin_mark h o a u z) hd
    (mul_nonneg (shiftFee_nn _ _ _) (visit_nn hn _ _ _ _ _)) (add_nonneg hs hx)
  apply (mul_le_mul_of_nonneg_left ht (T_nn p (a-w))).trans
  rw [add_mul,mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [straight,path,costAt,show a+(z-a)=z by abel,show a+(u-a)=u by abel,
      sub_sub_sub_cancel_right]
    ring
  exact le_of_eq (by unfold turn leftOver; ring)

def owed (k : ℝ) (r g : Point) : ℝ := if g = r then 0 else k

def flatCost (j : Fin 6) (k l : ℝ) (r g a : Point) :=
  (1009/1000*owed k r g+(k+l)*(91/1000))*R (a-g) +
    (27/1000*owed k r g+k*fullCap j+l*slim j)

theorem flat_pos (j : Fin 6) (hk : 0 ≤ k) (hl : 0 ≤ l) (r g a : Point) :
    0 ≤ flatCost j k l r g a := by
  have hh : 0 ≤ owed k r g := ite_nonneg le_rfl hk
  have hx := full_nn j
  have hy := slim_nn j
  have hr : 0 ≤ R (a-g) := R_nn (a-g)
  unfold flatCost
  positivity

include q in
theorem old_costs (h : Zone p j) (hn : 0 ≤ H) (g r a : Point) :
    ∑ u ∈ A, X p root (u-a)*oldToll p A H g u r ≤
      (27/1000 + 1009/1000*R (a-g))*owed k r g := by
  rw [owed]
  split
  · subst g
    have hh (x : Point) : min (R (x-r)) (0:ℝ) = 0 := min_eq_right (R_nn _)
    simp [oldToll,shiftFee,R_zero,hh]
  exact old_total q h hn g r a

theorem joint (h : Zone p j) (hw : avgBound p j) (hn : 0 ≤ H) (o : Node) (w g r : Point)
    (Z : Finset Point) {a : Point} (ha : a ∈ A) (hx : a ≠ o.origin) :
    T p (a-w) * jointToll p A H g o r a Z ≤
      (∑ c ∈ differences A A, ∑ v ∈ differences Z A, path q w o.origin g a c v) +
      T p (a-w) * puncture p (a-o.origin) * flatCost j k l r g a := by
  let f := T p (a-w) * restricted p o.block o.origin a
  have hf : 0 ≤ f := mul_nonneg (T_nn _ _) (res_nn _ _ _ _)
  have ht := sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=Z) fun z _ =>
    joint_mark q h hn o w g a u z
  simp only [sum_add_distrib,← mul_sum] at ht
  have hp := path_place q o w g Z ha
  have hh := mul_le_mul_of_nonneg_left (turn_total q h hw Z g a) hf
  have he := mul_le_mul_of_nonneg_left (old_costs q h hn g r a) hf
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (restrict_open p o.block (Ne.symm hx)) (T_nn p (a-w))) (flat_pos j q.k0 q.l0 r g a)
  have hq (u) : (commonLine p o a u).plain = restricted p o.block o.origin a * X p root (u-a) := rfl
  simp only [jointToll,lineToll,hq,sum_add_distrib,mul_assoc (restricted _ _ _ _),← mul_sum]
  unfold flatCost at *
  unfold f loopPrice at *
  linarith only [ht,hp,hh,he,hs]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
