module

public import Insertion.LocalPair

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Pay the first marked path with a smaller average bubble when the exterior displacement is nonzero. -/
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

namespace Local
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def feeRate (j : Fin 6) (r w c : Point) :=
  Toll.factor c * front j r w + 2*R c*(161/1000)

def basis (j : Fin 6) (r w : Point) :=
  1018/1000*front j r w + (322/1000)*tD j

theorem feeRate_nn (j : Fin 6) (r w c : Point) : 0 ≤ feeRate j r w c :=
  add_nonneg (mul_nonneg (factor_nn c) (front_pos _ _ _))
    (mul_nonneg (mul_nonneg (by norm_num) (R_nn c)) (by norm_num))

theorem price_sum (h : Zone p j) (r w : Point) (C : Finset Point) :
    ∑ c ∈ C, X p root c * feeRate j r w c ≤ basis j r w := by
  have he (c) : X p root c * Toll.factor c ≤ X p root c + twinExtra p 0 c := by
    by_cases hc : c = 0 <;> simp [Toll.factor,hc,twinExtra]
    linarith
  have hh := sum_le_sum (s:=C) fun c _ => he c
  rw [sum_add_distrib] at hh
  have hm := full_mass h C 0
  have ht := moment_at h C 0
  simp only [sub_zero] at hm ht
  have hx : ∑ c ∈ C, X p root c * Toll.factor c ≤ 1018/1000 := by
    linarith only [hh,hm,twinExtra_sum h C 0,(global_prices j).1]
  have heq (c) : X p root c * feeRate j r w c =
      X p root c * Toll.factor c * (front j r w) + X p root c * R c * (322/1000) := by unfold feeRate; ring
  simp only [heq,sum_add_distrib,← sum_mul]
  unfold basis
  linarith only [mul_le_mul_of_nonneg_right hx (front_pos j r w),ht]

theorem lead_total (hg : g = r ∨ g = w) (h : Zone p j) (ha : avgBound p j)
    (S : Finset Point) (c v : Point) :
    ∑ i, ∑ a ∈ active S r i, costAt p w (next i r) g a v c v ≤ 20*feeRate j r w c := by
  have ht := square h ha hg S v
  have hx := (flat h S r w v).trans (mul_le_mul_of_nonneg_left
    (uniform h r w v) (by norm_num : (0:ℝ) ≤ 20))
  apply (sum_le_sum fun i _ => sum_le_sum (s:=active S r i) fun a _ =>
    mul_le_mul_of_nonneg_left (Toll.fee r w g a c v) (joint_nn p w (next i r) a v)).trans
  simp only [feeRate,mul_add,sum_add_distrib,mul_left_comm (joint _ _ _ _ _) (Toll.factor c),
    ← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (factor_nn c),
    mul_le_mul_of_nonneg_right hx (R_nn c)]

variable (q : SpreadCost p A H k l)

theorem path_total (hg : g = r ∨ g = w) (h : Zone p j) (ha : avgBound p j)
    (S C V : Finset Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ c ∈ C, ∑ v ∈ V, Toll.path q w (next i r) g a c v ≤
      20 * (basis j r w * (k+l)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (price_sum h r w C) (add_nonneg q.k0 q.l0)) (by norm_num : (0:ℝ) ≤ 20))
  rw [sum_mul,mul_sum,exchange]
  refine sum_le_sum fun c _ => ?_
  have hh : ∑ v ∈ V, T p v*q.slope (c-v) ≤ k+l := by
    simpa only [sub_zero] using q.across V 0 c
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (mul_nonneg measureReal_nonneg (feeRate_nn j r w c))) (by norm_num : (0:ℝ) ≤ 20))
  rw [mul_sum,mul_sum,exchange]
  refine sum_le_sum fun v _ => ?_
  simp only [path,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (lead_total hg h ha S c v)
    (mul_nonneg measureReal_nonneg (mul_nonneg (T_nn _ _) (q.pos _)))).trans_eq (by ring)

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
