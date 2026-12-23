module

public import Insertion.TrackPhysical

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Charge the two end legs of a split visit without multiplying a triple convolution by a squared distance. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}

theorem three_vectors (x y z : Point) : R (x+y+z) ≤ 3*(R x + R y + R z) := by
  simp only [R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Pi.add_apply,Int.cast_add,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg ((x i:ℝ)-y i),sq_nonneg ((x i:ℝ)-z i),sq_nonneg ((y i:ℝ)-z i)]

theorem legs_cap (h : Zone p j) (D : Finset Point) (g : Point) :
    ∑ w ∈ D, legs p g w * R w ≤ fullCap j := by
  apply le_trans _ (weighted_pair h.sub h.hi h.weight D g)
  refine sum_le_sum fun w _ => ?_
  rw [legs,mul_comm _ (R w),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (puncture_le _ _) (R_nn _))
    (puncture_le _ _) (puncture_nn _ _) (mul_nonneg (R_nn _) (T_nn _ _))

theorem arch_tip (h : Zone p j) (D : Finset Point) (g l e : Point) (he : R e ≤ 1) :
    arch p D (l+e) g ≤ 3*(fullCap j + (∑ w ∈ D, legs p g w) * (R l + 1)) := by
  have he' (w : Point) : R (l+e+w) ≤ 3*(R w+(R l+1)) := by
    linarith only [three_vectors l e w,he]
  have hh := sum_le_sum (s:=D) fun w _ =>
    mul_le_mul_of_nonneg_left (he' w) (legs_nn p g w)
  have hl := legs_cap h D g
  simp only [mul_left_comm (legs p g _) (3:ℝ),mul_add,sum_add_distrib,← sum_mul,← mul_sum] at hh
  unfold arch
  linarith only [hh,hl]

def tipCost (p : unitInterval) (j : Fin 6) (q g l : Point) :=
  3*(sides p q g l * (fullCap j+3/100) +
     R l * T p l * T p (q-g-l) * gapCost p g)

theorem tip_price (h : Zone p j) (D : Finset Point) (q g l e : Point) (he : R e ≤ 1) :
    sides p q g l * arch p D (l+e) g ≤ tipCost p j q g l := by
  apply (mul_le_mul_of_nonneg_left (arch_tip h D g l e he) (sides_nn p q g l)).trans
  have hh := mul_nonneg (T_nn p l) (T_nn p (q-g-l))
  have h₁ := mul_le_mul_of_nonneg_left (short_gap h g D) hh
  have h₂ := mul_le_mul_of_nonneg_left (gap_sum h.sub h.hi h.ir g D) (mul_nonneg (R_nn l) hh)
  change R l * _ * ((∑ t ∈ D, legs p g t) * puncture p g) ≤ _ at h₂
  unfold tipCost sides
  linarith only [h₁,h₂]

theorem tip_sum (h : Zone p j) (G A : Finset Point) (q : Point) :
    ∑ g ∈ G, ∑ l ∈ A, tipCost p j q g l ≤
      3*(sidesCost p q * (fullCap j+3/100) + fullCap j * closedPrice j) := by
  have ht (g : Point) := mul_le_mul_of_nonneg_right
    (weighted_pair h.sub h.hi h.weight A (q-g)) (gap_nn p g)
  have he := sum_le_sum (s:=G) fun g _ => ht g
  simp only [← mul_sum] at he
  simp only [tipCost,← mul_sum,sum_add_distrib,← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (sum_sides h.sub G A q)
    (add_nonneg (full_nn j) (by norm_num))) (he.trans
    (mul_le_mul_of_nonneg_left (sharp_gaps h G) (full_nn j)))) (by norm_num)

end C710.NoBLE.Directed.Spatial.Cut.Strip
