module

public import Insertion.SpanFan

@[expose] public section


/-! M15–M16 (1569). Open the common visit and add the distinct
visit estimate. Delete the two forbidden endpoints first. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def weightedEnds (p : unitInterval) (s : Finset Point) (a : Point) (i : Dir) (u b : Point) :=
  ∑ y ∈ s, lastCost p (endNode i u b) y b * R (y-a)

theorem weighted_nn (p : unitInterval) (s : Finset Point) (a : Point) (i : Dir) (u b : Point) :
    0 ≤ weightedEnds p s a i u b := sum_nonneg fun _ _ => mul_nonneg (last_nonneg _ _ _ _) (R_nn _)

def moveD (j : Fin 6) (s : Point) := tD j + mD j * R s

theorem moveD_nn (j : Fin 6) (s : Point) : 0 ≤ moveD j s :=
  add_nonneg (tD_nn _) (mul_nonneg (mD_nn _) (R_nn _))

def directU (p : unitInterval) (d q : Point) := if d = 0 then 0 else puncture p q

theorem direct_nn (p : unitInterval) (d q : Point) : 0 ≤ directU p d q := by
  rw [directU]
  split
  · exact le_rfl
  exact puncture_nn _ _

def fanTerm (p : unitInterval) (Y : Finset Point) (a z : Point) (i : Dir) (u b : Point) :=
  T p (b-z) * (∑ y ∈ Y, forkSum p (endNode i u b) y b * R (y-a))

theorem fan_nn (p : unitInterval) (Y : Finset Point) (a z : Point) (i : Dir) (u b : Point) :
    0 ≤ fanTerm p Y a z i u b := mul_nonneg (T_nn _ _) (sum_nonneg fun _ _ =>
      mul_nonneg (tsum_nonneg (fork_nn _ _ _ _)) (R_nn _))

theorem end_item (h : Zone p j) (Y : Finset Point) (B : Config) (a u z : Point)
    (i : Dir) (b : Point) :
    (if b = next i u then 0 else
      restricted p (B ∪ touch {next i u}) z b * weightedEnds p Y a i u b) ≤
      (if b = z then directU p (u-z) (next i u-z) * moveD j (z-a) else 0) +
        legs p (next i u-z) (b-z) * moveD j (b-a) + fanTerm p Y a z i u b / 2 := by
  have hn := mul_nonneg (direct_nn p (u-z) (next i u-z)) (moveD_nn j (z-a))
  have ht := mul_nonneg (legs_nn p (next i u-z) (b-z)) (moveD_nn j (b-a))
  have hf := div_nonneg (fan_nn p Y a z i u b) (by norm_num : (0:ℝ) ≤ 2)
  have hr := add_nonneg (add_nonneg (show 0 ≤ (if b = z then directU p (u-z) (next i u-z) * moveD j (z-a) else 0) by split; exact hn; exact le_rfl) ht) hf
  split
  · exact hr
  rename_i hv
  by_cases hu : b = u
  · simpa [weightedEnds,hu,at_source] using hr
  let r := restricted p (B ∪ touch {next i u}) z b
  have he : r ≤ T p (b-z) := (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)
  have hw : restricted p (endNode i u b).block (endNode i u b).origin b ≤
      puncture p (next i u-b) := by
    rw [← neg_sub,puncture_neg]
    exact restrict_open p _ (Ne.symm hv)
  rw [weightedEnds]
  simp only [lastCost,add_mul,div_mul_eq_mul_div,mul_assoc,sum_add_distrib,← mul_sum,← sum_div,
    mul_add,← mul_div_assoc]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (mul_le_mul hw (shift_double h Y b a)
      (sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (R_nn _)) (puncture_nn _ _))
        (show 0 ≤ r from res_nn _ _ _ _)).trans
    change r * (puncture p _ * moveD j _) ≤ _
    rw [legs,show next i u-z-(b-z)=next i u-b by abel,← mul_assoc]
    split
    · subst z
      rw [directU,ite_eq_right (sub_ne_zero.mpr (Ne.symm hu))]
      rw [sub_self,show puncture p 0 = 0 by simp [puncture],zero_mul,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (puncture_nn _ _) (res_unit _ _ _ _)) (moveD_nn _ _)
    rename_i hz
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (restrict_open _ _ (Ne.symm hz)) (puncture_nn _ _)) (moveD_nn _ _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ =>
      mul_nonneg (tsum_nonneg (fork_nn _ _ _ _)) (R_nn _))) (by norm_num)

end C710.NoBLE.Directed.Spatial.Cut.Strip
