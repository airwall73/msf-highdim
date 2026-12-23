module

public import Insertion.TrackPhysical

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The positive components of a displacement in the twenty orientations. -/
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

def project (x : Point) (i : Dir) := (x i.2:ℝ) * edge i i.2

theorem project_eq (x : Point) (i : Dir) :
    R x + 1 - R (x-edge i) = 2 * project x i := by
  have h := shift_R x i
  unfold project
  have he : edge i i.2 = -1 ∨ edge i i.2 = 1 := by simp [edge]
  rcases he with he|he <;> rw [he] at h ⊢ <;> push_cast at h ⊢ <;> linarith only [h]

def side (x : Point) (i : Dir) := (max 0 (project x i))^2 / R x

theorem side_nn (x : Point) (i : Dir) : 0 ≤ side x i := div_nonneg (sq_nonneg _) (R_nn _)

theorem project_sum {x : Point} (hx : x ≠ 0) : ∑ i, side x i = 1 := by
  have ht : 0 < R x := lt_of_lt_of_le zero_lt_one (sq_lower hx)
  simp only [side,← sum_div]
  apply (div_eq_iff ht.ne').mpr
  rw [one_mul,show (∑ i : Dir, (max 0 (project x i))^2) =
    ∑ k : Fin 10, ((max 0 (project x (false,k)))^2+(max 0 (project x (true,k)))^2) by
      rw [Fintype.sum_prod_type,sum_comm]
      exact sum_congr rfl fun k _ => by simp [add_comm]]
  simp only [R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  refine sum_congr rfl fun k _ => ?_
  simp [project,edge]
  rcases le_total 0 (x k:ℝ) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
  ring

theorem project_cost {x : Point} (hx : x ≠ 0) (i : Dir) {m t : ℝ}
    (hm : 0 ≤ m) (hb : R x * m ≤ t) :
    max 0 (project x i) * m ≤ side x i/2 + t*m/2 := by
  have hr : 0 < R x := lt_of_lt_of_le zero_lt_one (sq_lower hx)
  unfold side
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_div_assoc,mul_div_cancel₀ _ hr.ne']
  nlinarith only [sq_nonneg (max 0 (project x i) - R x*m),
    mul_le_mul_of_nonneg_left hb (mul_nonneg hr.le hm)]

theorem leg_weight (hp : p < pc nnSteps) (S : Finset Point) (q : Point) :
    ∑ l ∈ S, T p l * T p (q-l) * R l ≤ folded p q := by
  apply le_trans _ (fold_weight hp (S.map (Equiv.neg Point).toEmbedding) q)
  rw [sum_map]
  refine sum_le_sum fun l _ => ?_
  simp only [weight,Equiv.coe_toEmbedding,Equiv.neg_apply,R_neg,even_T,neg_add_eq_sub]
  exact le_of_eq (by ring)

theorem leg_mass (hp : p < pc nnSteps) (S : Finset Point) {q : Point} (hq : q ≠ 0) :
    ∑ l ∈ S, T p l * T p (q-l) ≤ puncture p q + pathPair p q := by
  have ht := open_full hp S q
  have he (l : Point) : T p l * T p (q-l) =
      (if l = 0 then puncture p q else 0) + puncture p l * T p (q-l) := by
    by_cases hl : l = 0
    · subst l
      rw [show T p 0 = 1 by simp [K_delta,atom,puncture]]
      simp [puncture,hq]
    simp [puncture,hl]
  simp only [he,sum_add_distrib]
  rw [pathPair,ite_eq_right hq]
  exact add_le_add (atom_total _ _ (puncture_nn _ _)) ht

end C710.NoBLE.Directed.Spatial.Cut.Strip
