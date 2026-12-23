module

public import Insertion.ArcWeight

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the lattice projection and an unweighted estimate together when the translated direction is nonzero. -/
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

theorem spot (h : Zone p j) {x : Point} (hx : x ≠ 0) (i : Dir) (A : Finset Point)
    (hq : x-edge i ≠ 0) :
    max 0 (project x i) * (∑ l ∈ A, joinedPair p (x-edge i) l) ≤
      side x i * (4*openCap j + 161/1000) := by
  let q := x-edge i
  let f := joinedPair p q
  have hn : 0 ≤ f := joined_nn _ _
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
  rcases le_or_gt (project x i) 0 with ht|ht
  · simp [side,max_eq_left ht]
  have hs : R x ≤ project x i * (R q+1) := by
    have hp : 1 ≤ project x i := integer_project x i ht
    have hl : 1 ≤ R q := sq_lower hq
    have he : R x + 1 - R q = 2 * project x i := project_eq _ _
    linarith only [he,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hl)]
  have hb : 0 < R x := lt_of_lt_of_le zero_lt_one (sq_lower hx)
  rw [side,max_eq_right ht.le,div_mul_eq_mul_div,le_div_iff₀ hb]
  have hw := mul_le_mul_of_nonneg_right hs
    (mul_nonneg ht.le (sum_nonneg (s:=A) fun a _ => hn a))
  change project x i * (∑ a ∈ A, f a) * R x ≤ _
  have hv : ∑ l ∈ A, f l ≤ 161/1000 := by
    apply (leg_mass h.sub A hq).trans
    simp only [pathPair,ite_eq_right hq]
    linarith only [(Toll.small h q).1,price_two_out h hq]
  linarith only [hw,mul_le_mul_of_nonneg_left (add_le_add hu hv) (sq_nonneg (project x i))]

theorem angle (h : Zone p j) {x : Point} (hx : x ≠ 0) (i : Dir) (A : Finset Point)
    (hq : x-edge i ≠ 0) {c : Point} (hc : c = -x ∨ c = 0) :
    ∑ l ∈ A, joinedPair p (x-edge i) l * R (c+l) ≤ folded p (x-edge i) + side x i * (4*openCap j + 161/1000) := by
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
  exact ht.trans (add_le_add (leg_weight h.sub _ q) (spot h hx i _ hq))

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
