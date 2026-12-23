module

public import Insertion.ArcRare

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Cap the weighted outer sum using the exact exception set and the cheaper bound elsewhere. -/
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
open Toll Local
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def size (r w : Point) : ℝ := if r = w then 91/1000 else 161/1000

theorem size_nn (r w : Point) : 0 ≤ size r w := by unfold size; split <;> norm_num

theorem shell_bound (h : Zone p j) (r w v : Point) : Local.shell p r w v ≤ size r w := by
  by_cases hx : r = w
  · have ht (x) : puncture p x + reduced p 2 x ≤ 91/1000 := by
      by_cases he : x = 0
      · subst x
        rw [show puncture p 0 = 0 by simp [puncture]]
        linarith only [bubble_zero h]
      linarith only [(small h x).1,price_two_out h he]
    simp only [Local.shell,size,ite_eq_left hx]
    have hh := sum_le_sum (s:=univ) fun i _ => ht (r-w-v-edge i)
    rw [sum_const,nsmul_eq_mul,dir_count] at hh
    push_cast at hh
    linarith only [hh]
  rw [size,ite_eq_right hx]
  exact Local.uniform h r w v

def loadRate (j : Fin 6) (r w : Point) (k l : ℝ) :=
  regular j r w*(k+l)+(high j r w-regular j r w)*(rareCost r w*k)

variable (q : SpreadCost p A H k l)

theorem tariff_sum (h : Zone p j) (hr : Strong p j) (r w : Point) (V : Finset Point) (c : Point) :
    ∑ v ∈ V, T p v*q.slope (c-v)*tariff j r w v ≤ loadRate j r w k l := by
  have hu := sub_nonneg.mpr (range j r w)
  have hh : ∑ v ∈ V, T p v*q.slope (c-v) ≤ k+l := by
    simpa only [sub_zero] using q.across V 0 c
  have ht (v) : T p v*q.slope (c-v)*tariff j r w v ≤
      regular j r w*(T p v*q.slope (c-v)) +
      (high j r w-regular j r w)*((if rare r w v then T p v else 0)*k) := by
    rw [tariff]
    split
    · linarith only [mul_le_mul_of_nonneg_left (q.ceiling (c-v)) (mul_nonneg hu (T_nn p v))]
    exact le_of_eq (by ring)
  apply (sum_le_sum fun v _ => ht v).trans
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (regular_nn j r w))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (rare_total h hr V r w) q.k0) hu)

theorem load_nn (j : Fin 6) (r w : Point) (hk : 0 ≤ k) (hl : 0 ≤ l) : 0 ≤ loadRate j r w k l :=
  add_nonneg (mul_nonneg (regular_nn _ _ _) (add_nonneg hk hl))
    (mul_nonneg (sub_nonneg.mpr (range _ _ _)) (mul_nonneg (by unfold rareCost; split <;> norm_num) hk))

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
