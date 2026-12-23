module

public import Insertion.PivotAverage

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Choose the end of the marked pair after locating the reference site. Only one displacement needs to be charged. -/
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

variable {r w g : Point} {I : Finset Dir}

theorem unitCost_upper (j : Fin 6) (g w : Point) : unitCost j g w ≤ 14/100 := by
  unfold unitCost
  split <;> fin_cases j <;> norm_num [fullCap,openCap,adjBill,avgCap,Continuation.initial,
    Continuation.limits]

theorem joint_total (h : Zone p j) (S : Finset Point) (w x l : Point) :
    ∑ a ∈ S, joint p w x a l ≤ fullBubble p (l-(x-w)) := by
  rw [show l-(x-w)= -(x-l-w) by abel,fb_flip]
  apply le_trans _ (fb_pair h S w (x-l))
  exact sum_le_sum fun a _ => le_of_eq (by rw [joint,show a+l-x=a-(x-l) by abel])

def chargeSide (g w l d z : Point) := if g = w then R d else R (z-l)

theorem side_pos (g w l d z : Point) : 0 ≤ chargeSide g w l d z :=
  ite_nonneg (R_nn _) (R_nn _)

theorem side_bound (r w g a l c v : Point) {d z : Point}
    (hd : d = c ∨ d = v) (hz : z = c ∨ z = v) :
    shiftFee g (a+c) (a+v) ≤ 2 * R (a + lead r w g l - g) + 2*chargeSide g w l d z := by
  by_cases he : g = w
  · simp only [lead,chargeSide,he,ite_true,add_zero]
    apply (fee_pick _ _ _ _ hd).trans
    rw [show a+d-w=a-w+d by abel]
    linarith only [R_twice (a-w) d]
  simp only [lead,chargeSide,ite_eq_right he]
  apply (fee_pick _ _ _ _ hz).trans
  rw [show a+z-g=a+l-g+(z-l) by abel]
  linarith only [R_twice (a+l-g) (z-l)]

def sideCap (p : unitInterval) (w g s l d z : Point) :=
  28/100 + 2*chargeSide g w l d z*fullBubble p (l-s)

theorem View.pair (hv : View I r w g) (h : Zone p j) (ha : avgBound p j)
    (S : Dir → Finset Point) (l c v : Point) {d z : Point}
    (hd : d = c ∨ d = v) (hz : z = c ∨ z = v) :
    ∑ i ∈ I, ∑ a ∈ S i, costAt p w (next i r) g a l c v ≤
      ∑ i ∈ I, sideCap p w g (next i r-w) l d z := by
  let M := chargeSide g w l d z
  have hm : 0 ≤ M := side_pos _ _ _ _ _
  have hb := sum_le_sum (s:=I) fun i _ => joint_total h (S i) w (next i r) l
  have ht := (hv.square h ha S l).trans (mul_le_mul_of_nonneg_left (unitCost_upper j _ _)
    (Nat.cast_nonneg _))
  apply (sum_le_sum fun i _ => sum_le_sum (s:=S i) fun a _ =>
    mul_le_mul_of_nonneg_left (side_bound r w g a l c v hd hz) (joint_nn p w (next i r) a l)).trans
  change (∑ i ∈ I, ∑ a ∈ S i, joint p w (next i r) a l *
    (2*R (a+lead r w g l-g)+2*M)) ≤ ∑ i ∈ I, (28/100+2*M*fullBubble p (l-(next i r-w)))
  simp only [mul_add,sum_add_distrib,mul_left_comm (joint _ _ _ _ _) (2:ℝ),← mul_sum,← sum_mul,
    sum_const,nsmul_eq_mul]
  linarith only [ht,mul_le_mul_of_nonneg_left hb hm]

end C710.NoBLE.Directed.Spatial.Cut.Strip
