module

public import Insertion.SpanLegs

@[expose] public section


/-! M15–M16 (1569). Condition on the gap g between the marks.
Use the same symmetric endpoint set for both reflected pairs. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def sides (p : unitInterval) (q g l : Point) :=
  T p l * T p (q-g-l) * puncture p g

theorem sides_nn (p : unitInterval) (q g l : Point) : 0 ≤ sides p q g l :=
  mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) (puncture_nn _ _)

theorem sides_flip (p : unitInterval) (q g l : Point) :
    sides p q g (q-g-l) = sides p q g l := by simp [sides,mul_comm]

theorem short_gap (h : Zone p j) (g : Point) (D : Finset Point) :
    (∑ t ∈ D, legs p g t) * puncture p g ≤ 3/100 * puncture p g := by
  by_cases hg : g = 0
  · simp [hg,puncture]
  apply mul_le_mul_of_nonneg_right _ (puncture_nn _ _)
  have ht := bubble h.sub h.lo h.hi h.ir h.half (neg_ne_zero.mpr hg) D
  apply le_trans _ ht
  exact sum_le_sum fun t _ => by
    rw [legs,← neg_sub t g,puncture_neg,sub_eq_add_neg]

def rowCharge (p : unitInterval) (j : Fin 6) (c q g l : Point) :=
  sides p q g l * (fullCap j + (3/100) * middle c q) +
    R l * T p l * T p (q-g-l) * gapCost p g

theorem arch_pair (h : Zone p j) (Y : Finset Point) (c q g l : Point) :
    sides p q g l * arch p Y (c+l) g +
      sides p q g (q-g-l) * arch p Y (c+(q-g-l)) g ≤
      rowCharge p j c q g l + rowCharge p j c q g (q-g-l) := by
  let N := ∑ w ∈ mirror Y g, legs p g w
  let k := sides p q g l
  have hn : 0 ≤ N := sum_nonneg fun _ _ => legs_nn _ _ _
  have hk : 0 ≤ k := sides_nn _ _ _ _
  have ha := mul_le_mul_of_nonneg_left
    (add_le_add (arch_bound h Y (c+l) g) (arch_bound h Y (c+(q-g-l)) g)) hk
  have hs : k*N ≤ T p l * T p (q-g-l) * gapCost p g := by
    rw [show k*N = T p l * T p (q-g-l)*(N * puncture p g) by dsimp [k,sides]; ring]
    exact mul_le_mul_of_nonneg_left (gap_sum h.sub h.hi h.ir _ _)
      (mul_nonneg (T_nn _ _) (T_nn _ _))
  have ht : k*N ≤ k*(3/100) := by
    have hh := mul_le_mul_of_nonneg_left (short_gap h g (mirror Y g))
      (mul_nonneg (show 0 ≤ T p l from T_nn _ _) (show 0 ≤ T p (q-g-l) from T_nn _ _))
    dsimp [k,sides,N]
    linarith only [hh]
  have he := (split_middle c q g l).le.trans (sub_le_self _ (div_nonneg
    (add_nonneg (R_nn _) (R_nn _)) (by norm_num)))
  have hb := mul_le_mul_of_nonneg_left he (mul_nonneg hk hn)
  have hc := mul_le_mul_of_nonneg_right hs (add_nonneg (R_nn l) (R_nn (q-g-l)))
  have hd := mul_le_mul_of_nonneg_right ht (middle_nn c q)
  rw [rowCharge,rowCharge,sides_flip,sub_sub_cancel]
  change k * _ + k * _ ≤ k * _ + _ + (k * _ + _)
  change k * (_ + _) ≤ k * (fullCap j + N * _ + (fullCap j + N * _)) at ha
  linarith only [ha,hb,hc,hd]

theorem arch_row (h : Zone p j) (Y A : Finset Point) (c q g : Point) :
    ∑ l ∈ A, sides p q g l * arch p Y (c+l) g ≤
      (∑ l ∈ mirror A (q-g), sides p q g l) * (fullCap j + 3/100 * middle c q) +
      fullCap j * gapCost p g := by
  apply (reflect_bound A (q-g) _ (rowCharge p j c q g)
    (fun l => mul_nonneg (sides_nn _ _ _ _) (arch_nn _ _ _ _)) (arch_pair h Y c q g)).trans
  simp only [rowCharge,sum_add_distrib,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (weighted_pair h.sub h.hi h.weight _ (q-g)) (gap_nn p g))

end C710.NoBLE.Directed.Spatial.Cut.Strip
