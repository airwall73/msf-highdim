module

public import Insertion.TrackAxis

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound the contribution from the component parallel to the incoming edge. -/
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

def joinedPair (p : unitInterval) (q l : Point) := T p l * T p (q-l)

theorem joined_nn (p : unitInterval) (q l : Point) : 0 ≤ joinedPair p q l :=
  mul_nonneg (T_nn _ _) (T_nn _ _)

theorem joined_flip (p : unitInterval) (q l : Point) : joinedPair p q (q-l) = joinedPair p q l := by
  simp [joinedPair,mul_comm]

theorem around (x : Point) (i : Dir) (l : Point) :
    R (-x+l) + R (-x+(x-edge i-l)) = R l + R (x-edge i-l) + 2*project x i := by
  rw [← project_eq]
  have he : R (edge i) = 1 := Plaquette.unit_sq _
  rw [← he]
  simp only [R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Int.cast_add,Int.cast_sub,Int.cast_neg,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem span_charge (h : Zone p j) {x : Point} (hx : x ≠ 0) (i : Dir) (A : Finset Point)
    (hq : x-edge i ≠ 0) :
    max 0 (project x i) * (∑ l ∈ A, joinedPair p (x-edge i) l) ≤
      side x i/2 + 16*openCap j*pathPair p (x-edge i) := by
  let q := x-edge i
  let f := joinedPair p q
  have hn : 0 ≤ f := joined_nn _ _
  have hm : ∑ l ∈ A, f l ≤ 2 * pathPair p q := by
    apply (leg_mass h.sub A hq).trans
    have hh : 0 ≤ reduced p 2 q := reduced_nn _ _ _
    change puncture p q + pathPair p q ≤ 2 * pathPair p q
    have he : q ≠ 0 := hq
    simp only [pathPair,ite_eq_right he]
    linarith only [hh]
  have hu : R q * (∑ l ∈ A, f l) ≤ 4*openCap j := by
    have ht := reflect_bound A q (fun l => R q * f l) (fun l => 4*(f l * R l))
      (fun l => mul_nonneg (R_nn _) (hn _)) (fun l => by
        rw [show f (q-l) = f l from joined_flip _ _ _]
        have hh := mul_le_mul_of_nonneg_right (R_twice l (q-l)) (hn l)
        rw [show l+(q-l)=q by abel] at hh
        linarith only [hh])
    rw [← mul_sum,← mul_sum] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left ((leg_weight h.sub _ _).trans
      (open_fold h.sub h.weight hq)) (by norm_num))
  have hb : R x ≤ 4*R q := by
    have ht := R_twice q (edge i)
    rw [show q+edge i=x by unfold q; abel,show R (edge i)=1 from Plaquette.unit_sq _] at ht
    have hh : 1 ≤ R q := sq_lower hq
    linarith only [ht,hh]
  have hd := mul_le_mul_of_nonneg_right hb (sum_nonneg (s:=A) fun l _ => hn l)
  have hr : R x * (∑ l ∈ A, f l) ≤ 16*openCap j := by linarith only [hd,hu]
  apply (project_cost hx i (sum_nonneg fun l _ => hn l) hr).trans
  apply add_le_add le_rfl
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (cap_nn j))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def spanFee (p : unitInterval) (j : Fin 6) (x : Point) (i : Dir) :=
  folded p (x-edge i) + (side x i/2 + 16*openCap j*pathPair p (x-edge i))

theorem shifted_pair (h : Zone p j) {x : Point} (hx : x ≠ 0) (i : Dir) (A : Finset Point)
    (hq : x-edge i ≠ 0) {c : Point} (hc : c = -x ∨ c = 0) :
    ∑ l ∈ A, joinedPair p (x-edge i) l * R (c+l) ≤ spanFee p j x i := by
  let q := x-edge i
  let f := joinedPair p q
  let k := max 0 (project x i)
  have hn : 0 ≤ f := joined_nn _ _
  have ht := reflect_bound A q (fun l => f l * R (c+l)) (fun l => f l * R l + k * f l)
    (fun l => mul_nonneg (hn _) (R_nn _)) (fun l => by
      rw [show f (q-l)=f l from joined_flip _ _ _]
      rcases hc with he|he
      · subst c
        have hh := congrArg (fun a => f l * a) (around x i l)
        change f l * (R (-x+l) + R (-x+(q-l))) = f l * (R l+R (q-l)+2*project x i) at hh
        linarith only [hh,mul_le_mul_of_nonneg_right (show project x i ≤ k from
          le_max_right _ _) (hn l)]
      subst c
      simp only [zero_add]
      linarith only [mul_nonneg (show 0 ≤ k from le_max_left _ _) (hn l)])
  rw [sum_add_distrib,← mul_sum] at ht
  exact ht.trans (add_le_add (leg_weight h.sub _ q) (span_charge h hx i _ hq))

end C710.NoBLE.Directed.Spatial.Cut.Strip
