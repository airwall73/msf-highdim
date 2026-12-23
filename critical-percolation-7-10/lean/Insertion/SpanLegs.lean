module

public import Insertion.SpanMirror

@[expose] public section


/-! M15–M16, 1569. The two simple legs incident to a mark.
Reflection takes place on a finite enlargement of the endpoint set. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

abbrev mD (j : Fin 6) := 1+Finite.lowZero j 0
abbrev tD (j : Fin 6) := Finite.lowZero j 2
theorem mD_nn (j : Fin 6) : 0 ≤ mD j := add_nonneg zero_le_one (mass_nn _)
theorem tD_nn (j : Fin 6) : 0 ≤ tD j := by
  fin_cases j <;> norm_num [tD,Finite.lowZero,Finite.diagramBudget,Finite.values,
    Finite.units,Finite.scale]

theorem sum_legs (hp : p < pc nnSteps) (A : Finset Point) (q : Point) :
    ∑ l ∈ A, legs p q l ≤ reduced p 2 q := by
  simpa only [sub_zero,legs] using open_two hp A 0 q

theorem legs_flip (p : unitInterval) (q l : Point) : legs p q (q-l) = legs p q l := by
  simp [legs,mul_comm]

theorem legs_trace (hp : p < pc nnSteps) (A : Finset Point) (q : Point) :
    ∑ l ∈ A, legs p q l * R l ≤ folded p q := by
  apply le_trans _ (fold_weight hp (A.map (Equiv.neg Point).toEmbedding) q)
  rw [sum_map]
  refine sum_le_sum fun l _ => ?_
  simp only [weight,Equiv.coe_toEmbedding,Equiv.neg_apply,R_neg,even_T,neg_add_eq_sub]
  rw [legs,mul_comm _ (R l),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (puncture_le _ _) (R_nn _))
    (puncture_le _ _) (puncture_nn _ _) (mul_nonneg (R_nn _) (T_nn _ _))

theorem shifted_legs (h : Zone p j) (A : Finset Point) (q c : Point) :
    (∑ l ∈ A, legs p q l * (tD j + mD j * R (c+l))) ≤
      reduced p 2 q * (tD j + mD j * middle c q) + folded p q * mD j := by
  let G := fun l => legs p q l * (tD j + mD j * middle c q) + legs p q l * R l * mD j
  apply (reflect_bound A q _ G (fun l => mul_nonneg (legs_nn _ _ _)
    (add_nonneg (tD_nn _) (mul_nonneg (mD_nn _) (R_nn _)))) ?_).trans
  · unfold G
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (sum_legs h.sub _ q)
      (add_nonneg (tD_nn _) (mul_nonneg (mD_nn _) (middle_nn _ _))))
      (mul_le_mul_of_nonneg_right (legs_trace h.sub _ q) (mD_nn _))
  intro l
  unfold G
  rw [legs_flip]
  linarith only [mul_le_mul_of_nonneg_left (pair_middle c q l)
    (mul_nonneg (legs_nn p q l) (mD_nn j))]

def arch (p : unitInterval) (Y : Finset Point) (c g : Point) :=
  ∑ w ∈ Y, legs p g w * R (c+w)
theorem arch_nn (p : unitInterval) (Y : Finset Point) (c g : Point) :
    0 ≤ arch p Y c g := sum_nonneg fun _ _ => mul_nonneg (legs_nn _ _ _) (R_nn _)

theorem arch_bound (h : Zone p j) (Y : Finset Point) (c g : Point) :
    arch p Y c g ≤ fullCap j +
      (∑ w ∈ mirror Y g, legs p g w) * (R c + mixed c g / 2) := by
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun w => legs p g w * R (c+w)) (show Y ⊆ mirror Y g from subset_union_left)
    (fun w _ _ => mul_nonneg (legs_nn _ _ _) (R_nn _))).trans
  have ht : ∑ w ∈ mirror Y g, legs p g w * R w ≤ fullCap j := by
    apply le_trans _ (weighted_pair h.sub h.hi h.weight (mirror Y g) g)
    refine sum_le_sum fun w _ => ?_
    rw [legs,mul_comm _ (R w),← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (puncture_le _ _) (R_nn _))
      (puncture_le _ _) (puncture_nn _ _) (mul_nonneg (R_nn _) (T_nn _ _))
  have he (w : Point) : R (c+w) = R c + R w + mixed c w := by unfold mixed; ring
  simp only [he,mul_add,sum_add_distrib,← sum_mul]
  linarith only [ht,average_mixed p c g Y]

end C710.NoBLE.Directed.Spatial.Cut.Strip
