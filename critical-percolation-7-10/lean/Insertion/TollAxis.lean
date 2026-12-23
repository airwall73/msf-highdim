module

public import Insertion.QuotaBox

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum the positive projection using the integral lattice displacement. Keep the nearest-neighbour exception separate. -/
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

theorem integer_project (x : Point) (i : Dir) (h : 0 < project x i) :
    1 ≤ project x i := by
  have he : project x i = ((x i.2 * edge i i.2 : ℤ):ℝ) := by simp [project]
  rw [he] at h ⊢
  have hh : 0 < x i.2 * edge i i.2 := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ x i.2 * edge i i.2 by omega)

theorem span_sharp (h : Zone p j) {x : Point} (hx : x ≠ 0) (i : Dir) (A : Finset Point)
    (hq : x-edge i ≠ 0) :
    max 0 (project x i) * (∑ l ∈ A, joinedPair p (x-edge i) l) ≤
      side x i * (8*openCap j) := by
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
  have hs : R x ≤ 2 * project x i * R q := by
    have hp : 1 ≤ project x i := integer_project x i ht
    have hl : 1 ≤ R q := sq_lower hq
    have he : R x + 1 - R q = 2 * project x i := project_eq _ _
    linarith only [he,mul_nonneg (by linarith : 0 ≤ 2*project x i - 1) (sub_nonneg.mpr hl)]
  have hb : 0 < R x := lt_of_lt_of_le zero_lt_one (sq_lower hx)
  rw [side,max_eq_right ht.le,div_mul_eq_mul_div,le_div_iff₀ hb]
  have hw := mul_le_mul_of_nonneg_right hs
    (mul_nonneg ht.le (sum_nonneg (s:=A) fun a _ => hn a))
  change project x i * (∑ a ∈ A, f a) * R x ≤ _
  linarith only [hw,mul_le_mul_of_nonneg_left hu (sq_nonneg (project x i))]

theorem joined_flat (h : Zone p j) (x : Point) (A : Finset Point) :
    ∑ l ∈ A, joinedPair p x l ≤ 109/100 := by
  have hh (D : Finset Point) : ∑ l ∈ D, T p l ^ 2 ≤ 109/100 := by
    simp only [sq]
    have ht := fb_pair h D 0 0
    rw [sub_zero,fullBubble,show T p 0 = 1 by simp [K_delta,atom,puncture],
      show puncture p 0 = 0 by simp [puncture]] at ht
    simp only [sub_zero] at ht
    linarith only [ht,bubble_zero h]
  have hx := hh (A.map (Equiv.subLeft x).toEmbedding)
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subLeft_apply] at hx
  have he := sum_nonneg (s:=A) fun b _ => sq_nonneg (T p b - T p (x-b))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum] at he
  unfold joinedPair
  linarith only [hh A,hx,he]

def adjBill (j : Fin 6) := max (openCap j) (avgCap j + 109/2000)

theorem span_join (h : Zone p j) {x : Point} (hx : x ≠ 0) (i : Dir) (A : Finset Point) :
    max 0 (project x i) * (∑ l ∈ A, joinedPair p (x-edge i) l) ≤
      side x i * (109/100) := by
  by_cases hq : x-edge i = 0
  · have he : x = edge i := sub_eq_zero.mp hq
    have hs : R x = 1 := by rw [he]; exact Plaquette.unit_sq _
    have ht := project_eq x i
    rw [hq,R_zero,hs] at ht
    simpa [side,hs,show project x i = 1 by linarith only [ht]] using joined_flat h (x-edge i) A
  have ht : 8*openCap j ≤ 109/100 := by fin_cases j <;> norm_num [openCap]
  exact (span_sharp h hx i A hq).trans (mul_le_mul_of_nonneg_left ht (side_nn _ _))

theorem shifted_axis (h : Zone p j) {x : Point} (hx : x ≠ 0) (i : Dir) (A : Finset Point)
    {c : Point} (hc : c = -x ∨ c = 0) :
    ∑ l ∈ A, joinedPair p (x-edge i) l * R (c+l) ≤ folded p (x-edge i) + side x i * (109/100) := by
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
  exact ht.trans (add_le_add (leg_weight h.sub _ q) (span_join h hx i _))

end C710.NoBLE.Directed.Spatial.Cut.Strip
