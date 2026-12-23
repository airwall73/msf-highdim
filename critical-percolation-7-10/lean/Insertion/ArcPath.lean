module

public import Insertion.ArcRate

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Charge the path after summing the two marked displacements in their shifted coordinates. -/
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

def onPath (j : Fin 6) (r w : Point) (k l : ℝ) :=
  1018/1000 * loadRate j r w k l + 2*tD j*size r w*(k+l)

theorem position (hg : g = r ∨ g = w) (h : Zone p j) (ha : avgBound p j)
    (S : Finset Point) (c v : Point) :
    ∑ i, ∑ a ∈ active S r i, costAt p w (next i r) g a v c v ≤ 20*(Toll.factor c*tariff j r w v+2*R c*size r w) := by
  have ht := point h ha hg S v
  have hx := (flat h S r w v).trans (mul_le_mul_of_nonneg_left
    (shell_bound h r w v) (by norm_num : (0:ℝ) ≤ 20))
  apply (sum_le_sum fun i _ => sum_le_sum (s:=active S r i) fun a _ =>
    mul_le_mul_of_nonneg_left (Toll.fee r w g a c v) (joint_nn p w (next i r) a v)).trans
  simp only [mul_add,sum_add_distrib,mul_left_comm (joint _ _ _ _ _) (Toll.factor c),
    ← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (factor_nn c),
    mul_le_mul_of_nonneg_right hx (R_nn c)]


variable (q : SpreadCost p A H k l)

theorem at_leg (h : Zone p j) (hr : Strong p j) (ha : avgBound p j) (hg : g = r ∨ g = w)
    (S V : Finset Point) (c : Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ v ∈ V, Toll.path q w (next i r) g a c v ≤
      20*(X p root c*Toll.factor c*loadRate j r w k l+2*(X p root c*R c)*size r w*(k+l)) := by
  have hh : ∑ v ∈ V, T p v*q.slope (c-v) ≤ k+l := by
    simpa only [sub_zero] using q.across V 0 c
  have hu := mul_le_mul_of_nonneg_left (tariff_sum q h hr r w V c)
    (mul_nonneg (show 0 ≤ X p root c from measureReal_nonneg) (factor_nn c))
  have hv := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_nonneg (show 0 ≤ X p root c from measureReal_nonneg) (R_nn c)) (size_nn r w))
  have ht (v) : ∑ i, ∑ a ∈ active S r i, Toll.path q w (next i r) g a c v ≤
      (20*(X p root c*Toll.factor c))*(T p v*q.slope (c-v)*tariff j r w v) +
      (40*(X p root c*R c)*size r w)*(T p v*q.slope (c-v)) := by
    simp only [Toll.path,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (position hg h ha S c v)
      (mul_nonneg (show 0 ≤ X p root c from measureReal_nonneg) (mul_nonneg (T_nn p v) (q.pos (c-v))))).trans_eq (by ring)
  rw [exchange]
  apply (sum_le_sum fun v _ => ht v).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hu,hv]

theorem path_sum (h : Zone p j) (hr : Strong p j) (ha : avgBound p j) (hg : g = r ∨ g = w)
    (S C V : Finset Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ c ∈ C, ∑ v ∈ V, Toll.path q w (next i r) g a c v ≤
      20 * onPath j r w k l := by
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
  rw [exchange]
  apply (sum_le_sum fun c _ => at_leg q h hr ha hg S V c).trans
  simp only [← mul_sum,sum_add_distrib,← sum_mul]
  unfold onPath
  linarith only [mul_le_mul_of_nonneg_right hx (load_nn j r w q.k0 q.l0),
    mul_le_mul_of_nonneg_right ht (mul_nonneg (size_nn r w) (add_nonneg q.k0 q.l0))]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
