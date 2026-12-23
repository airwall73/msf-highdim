module

public import Insertion.ChainHead
public import Insertion.ChainBridge

@[expose] public section


/-! M17–M19 (1571–1575). The cost of a visit is affine in the
squared displacement from the current anchor. Keep the dependence
of the slope on the gap when summing a triangle. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

structure Quote (p : unitInterval) (d k l : ℝ) where
  slope : Point → ℝ
  pos : 0 ≤ slope
  limit : ∀ x, slope x ≤ k
  gap : ∀ S : Finset Point, ∑ x ∈ S, puncture p x * slope x ≤ l
  fee : 0 ≤ d

variable {d k l : ℝ}

def Quote.atSite (q : Quote p d k l) (a u z : Point) := d + R (z-a) * q.slope (u-z)

theorem Quote.nn (q : Quote p d k l) (a u z : Point) : 0 ≤ q.atSite a u z :=
  add_nonneg q.fee (mul_nonneg (R_nn _) (q.pos _))

theorem Quote.k_nn (q : Quote p d k l) : 0 ≤ k := (q.pos 0).trans (q.limit 0)
theorem Quote.l_nn (q : Quote p d k l) : 0 ≤ l := by simpa using q.gap ∅

theorem Quote.cap (q : Quote p d k l) (a u z : Point) :
    q.atSite a u z ≤ d + R (z-a) * k :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (q.limit _) (R_nn _))

theorem Quote.anchor (q : Quote p d k l) (a u : Point) : q.atSite a u a = d := by
  rw [atSite,sub_self,R_zero,zero_mul,add_zero]

theorem quote_prices (j : Fin 6) : tD j ≤ 27/1000 ∧ openCap j ≤ 13/100 ∧
    fullCap j ≤ 14/100 ∧ bondTraceRate j ≤ 48/1000 := by
  fin_cases j <;> norm_num [tD,Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,
    Finite.scale,openCap,fullCap,bondTraceRate,coreSquare]

theorem Quote.loop (q : Quote p d k l) (h : Zone p j) (a : Point) (S Z : Finset Point) :
    ∑ u ∈ S, ∑ z ∈ Z, loopPrice p a u z * q.atSite a u z ≤
      81/1000 * d + 13/100 * l := by
  let D := differences S Z
  let A := Z.map (Equiv.subRight a).toEmbedding
  have ht (x : Point) :
      ∑ c ∈ A, puncture p x * (legs p (-x) c * (R c * q.slope x)) ≤
        13/100 * (puncture p x * q.slope x) := by
    by_cases hx : x = 0
    · simp [hx,puncture]
    rw [← mul_sum]
    simp only [← mul_assoc (legs _ _ _),← sum_mul]
    have hv := ((legs_trace h.sub A (-x)).trans
      (open_fold h.sub h.weight (neg_ne_zero.mpr hx))).trans (quote_prices j).2.1
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (q.pos x))
      (puncture_nn p x)).trans_eq (by ring)
  have he := (sum_le_sum (s:=D) fun x _ => ht x)
  rw [← mul_sum,sum_comm] at he
  unfold A at he
  rw [sum_map] at he
  simp only [atSite,mul_add,sum_add_distrib,← sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((loop_bound h _ _ _).trans (closed_max _)) q.fee) ?_
  rw [sum_comm]
  apply le_trans _ (he.trans (mul_le_mul_of_nonneg_left (q.gap D) (by norm_num : (0:ℝ) ≤ 13/100)))
  refine sum_le_sum fun z hz => ?_
  refine sum_difference S hz (fun x =>
    mul_nonneg (puncture_nn _ _) (mul_nonneg (legs_nn _ _ _) (mul_nonneg (R_nn _) (q.pos _))))
    fun u => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,legs,loopPrice,
    show -(u-z)-(z-a)=-(u-a) by abel,puncture_neg]
  exact le_of_eq (by ring)

theorem Quote.atom (q : Quote p d k l) (Z : Finset Point) (a u v : Point) {x : ℝ} (hx : 0 ≤ x) :
    ∑ z ∈ Z, (if z = v then x else 0) * q.atSite a u z ≤ x * q.atSite a u v := by
  simp only [ite_mul,zero_mul,sum_ite_eq']
  split
  · exact le_rfl
  exact mul_nonneg hx (q.nn _ _ _)

theorem Quote.plain (q : Quote p d k l) (h : Zone p j) (S : Finset Point) (a : Point)
    (f : Point → ℝ) (hn : 0 ≤ f) {m : ℝ} (hm : ∑ u ∈ S, f u ≤ m)
    (hf : ∀ u, f u ≤ X p root (u-a)) :
    ∑ u ∈ S, f u * q.atSite a u u ≤ m * d + 27/1000 * k := by
  apply (sum_le_sum (s:=S) fun u _ => mul_le_mul_of_nonneg_left (q.cap a u u) (hn u)).trans
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hm q.fee) (mul_le_mul_of_nonneg_right
    ((sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hf u) (R_nn (u-a))).trans
      ((moment_at h S a).trans (quote_prices j).1)) q.k_nn)

end C710.NoBLE.Directed.Spatial.Cut.Strip
