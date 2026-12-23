module

public import Insertion.CostPair

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Integrate over the translate of a marked diagram, leaving the two internal displacements. -/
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

def costAt (p : unitInterval) (w x g a l c v : Point) :=
  T p (a-w) * T p (a+l-x) * shiftFee g (a+c) (a+v)

def swapCap (p : unitInterval) (s l r z : Point) :=
  9 + 3 * (R r + R (z-l)) * fullBubble p (l-s)

theorem costAt_nn (p : unitInterval) (w x g a l c v : Point) :
    0 ≤ costAt p w x g a l c v :=
  mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) (shiftFee_nn _ _ _)

theorem fee_pick (g a c v : Point) {r : Point} (hr : r = c ∨ r = v) :
    shiftFee g (a+c) (a+v) ≤ R (a+r-g) := by
  rcases hr with rfl|rfl
  · exact min_le_left _ _
  exact min_le_right _ _

theorem pair_flat (h : Zone p j) (A : Finset Point) (x y : Point) :
    ∑ a ∈ A, T p (a-x)*T p (a-y) ≤ 2 := by
  have ht (z : Point) : ∑ a ∈ A, T p (a-z)^2 ≤ 2 := by
    simp only [sq]
    apply (fb_pair h A z z).trans
    rw [sub_self,fullBubble,show T p 0 = 1 by simp [K_delta,atom,puncture],
      show puncture p 0 = 0 by simp [puncture]]
    linarith only [bubble_zero h]
  have he := sum_nonneg (s:=A) fun b _ => sq_nonneg (T p (b-x)-T p (b-y))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at he
  linarith only [he,ht x,ht y]

theorem costAt_sum (h : Zone p j) (A : Finset Point) {w x g : Point}
    (hg : g = w ∨ R (x-g) ≤ 1) (l c v : Point) {r z : Point}
    (hr : r = c ∨ r = v) (hz : z = c ∨ z = v) :
    ∑ a ∈ A, costAt p w x g a l c v ≤ swapCap p (x-w) l r z := by
  let y := x-l
  let f := fun a => T p (a-w)*T p (a-y)
  have hn (a) : 0 ≤ f a := mul_nonneg (T_nn _ _) (T_nn _ _)
  have hs : ∑ a ∈ A, f a ≤ fullBubble p (l-(x-w)) := by
    rw [show l-(x-w)= -(y-w) by dsimp [y]; abel,fb_flip]
    exact fb_pair h _ _ _
  have hw : ∑ a ∈ A, f a*R (a-w) ≤ 1 := weighted_join h A w y
  have hy : ∑ a ∈ A, f a*R (a-y) ≤ 1 := by
    apply le_trans _ (weighted_join h A y w)
    exact sum_le_sum fun a _ => le_of_eq (by dsimp [f]; ring)
  have hx : ∑ a ∈ A, f a ≤ 2 := pair_flat h A w y
  have hp := mul_le_mul_of_nonneg_left hs (add_nonneg (R_nn r) (R_nn (z-l)))
  simp only [costAt,show ∀ a, a+l-x = a-y from fun _ => by dsimp [y]; abel,swapCap]
  change ∑ a ∈ A, f a*shiftFee g (a+c) (a+v) ≤ _
  rcases hg with hg|hg
  · subst g
    have he (a : Point) : shiftFee w (a+c) (a+v) ≤ 3*R (a-w)+3*(R r + R (z-l)) := by
      apply (fee_pick _ _ _ _ hr).trans
      rw [show a+r-w=a-w+r by abel]
      linarith! only [R_twice (a-w) r,show 0 ≤ R (a-w) from R_nn _,show 0 ≤ R r from R_nn _,show 0 ≤ R (z-l) from R_nn _]
    apply (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he a) (hn a)).trans
    simp only [mul_add,mul_left_comm (f _) (3:ℝ),sum_add_distrib,← sum_mul,← mul_sum]
    linarith only [hw,hp]
  have he (a : Point) : shiftFee g (a+c) (a+v) ≤
      3*R (a-y) + 3*(R r+R (z-l)) + 3 := by
    apply (fee_pick _ _ _ _ hz).trans
    rw [show a+z-g=a-y+(z-l)+(x-g) by dsimp [y]; abel]
    linarith! only [three_vectors (a-y) (z-l) (x-g),hg,show 0 ≤ R r from R_nn _]
  apply (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he a) (hn a)).trans
  simp only [mul_add,mul_left_comm (f _) (3:ℝ),sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [hy,hp,hx]

end C710.NoBLE.Directed.Spatial.Cut.Strip
