module

public import Insertion.ClearData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). With the displaced reference only one nonzero displacement needs the larger price. -/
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

namespace Clear
open Local
open Toll (exchange)
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}
open Toll
open Arc (size size_nn shell_bound)

def remTariff (j : Fin 6) (r w v : Point) :=
  if v = r-w then Local.front j r w else avgCap j

theorem remPoint (h : Zone p j) (ha : avgBound p j) (hg : g = w)
    (S : Finset Point) (v : Point) :
    ∑ i, ∑ a ∈ active S r i, Strip.joint p w (next i r) a v * R (a + lead r w g v - g) ≤
      20*remTariff j r w v := by
  rw [remTariff]
  split
  · exact Local.square h ha (.inr hg) S v
  next hv =>
    subst g
    simp only [lead,ite_true,add_zero]
    exact Arc.cheap h ha S (sub_ne_zero.mpr (Ne.symm hv))

theorem single (h : Zone p j) (V : Finset Point) (hw : r ≠ w) :
    ∑ v ∈ V, (if v = r-w then T p v else 0) ≤ 7/100 := by
  have ht := (Toll.small h (r-w)).1
  rw [puncture,ite_eq_right (sub_ne_zero.mpr hw)] at ht
  rw [sum_ite_eq']
  split
  · exact ht
  norm_num

theorem price_le (j : Fin 6) (r w : Point) : avgCap j ≤ Local.front j r w := by
  unfold Local.front
  split
  · exact le_max_left _ _
  fin_cases j <;> norm_num [adjBill,avgCap,Continuation.initial,Continuation.limits,openCap,max_def]

variable (q : SpreadCost p A H k l)
theorem remTariff_sum (h : Zone p j) (hw : r ≠ w) (V : Finset Point) (c : Point) :
    ∑ v ∈ V, T p v*q.slope (c-v)*remTariff j r w v ≤ remoteLoad j r w k l := by
  have hu := sub_nonneg.mpr (price_le j r w)
  have hh : ∑ v ∈ V, T p v*q.slope (c-v) ≤ k+l := by
    simpa only [sub_zero] using q.across V 0 c
  have ht (v) : T p v*q.slope (c-v)*remTariff j r w v ≤
      avgCap j*(T p v*q.slope (c-v)) +
      (Local.front j r w-avgCap j)*((if v = r-w then T p v else 0)*k) := by
    rw [remTariff]
    split
    · linarith only [mul_le_mul_of_nonneg_left (q.ceiling (c-v)) (mul_nonneg hu (T_nn p v))]
    exact le_of_eq (by ring)
  apply (sum_le_sum fun v _ => ht v).trans
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (avg_nn j))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (single h V hw) q.k0) hu)

theorem load_nn (j : Fin 6) (r w : Point) (hk : 0 ≤ k) (hl : 0 ≤ l) : 0 ≤ remoteLoad j r w k l :=
  add_nonneg (mul_nonneg (avg_nn j) (add_nonneg hk hl))
    (mul_nonneg (sub_nonneg.mpr (price_le _ _ _)) (mul_nonneg (by norm_num) hk))

theorem position (hg : g = w) (h : Zone p j) (ha : avgBound p j)
    (S : Finset Point) (c v : Point) :
    ∑ i, ∑ a ∈ active S r i, costAt p w (next i r) g a v c v ≤ 20*(Toll.factor c*remTariff j r w v+2*R c*size r w) := by
  have ht := remPoint (r:=r) h ha hg S v
  have hx := (flat h S r w v).trans (mul_le_mul_of_nonneg_left
    (shell_bound h r w v) (by norm_num : (0:ℝ) ≤ 20))
  apply (sum_le_sum fun i _ => sum_le_sum (s:=active S r i) fun a _ =>
    mul_le_mul_of_nonneg_left (Toll.fee r w g a c v) (joint_nn p w (next i r) a v)).trans
  simp only [mul_add,sum_add_distrib,mul_left_comm (joint _ _ _ _ _) (Toll.factor c),
    ← mul_sum,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_left ht (factor_nn c),
    mul_le_mul_of_nonneg_right hx (R_nn c)]




theorem at_leg (h : Zone p j) (hw : r ≠ w) (ha : avgBound p j) (hg : g = w)
    (S V : Finset Point) (c : Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ v ∈ V, Toll.path q w (next i r) g a c v ≤
      20*(X p root c*Toll.factor c*remoteLoad j r w k l+2*(X p root c*R c)*size r w*(k+l)) := by
  have hh : ∑ v ∈ V, T p v*q.slope (c-v) ≤ k+l := by
    simpa only [sub_zero] using q.across V 0 c
  have hu := mul_le_mul_of_nonneg_left (remTariff_sum q h hw V c)
    (mul_nonneg (show 0 ≤ X p root c from measureReal_nonneg) (factor_nn c))
  have hv := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (mul_nonneg (show 0 ≤ X p root c from measureReal_nonneg) (R_nn c)) (size_nn r w))
  have ht (v) : ∑ i, ∑ a ∈ active S r i, Toll.path q w (next i r) g a c v ≤
      (20*(X p root c*Toll.factor c))*(T p v*q.slope (c-v)*remTariff j r w v) +
      (40*(X p root c*R c)*size r w)*(T p v*q.slope (c-v)) := by
    simp only [Toll.path,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (position hg h ha S c v)
      (mul_nonneg (show 0 ≤ X p root c from measureReal_nonneg) (mul_nonneg (T_nn p v) (q.pos (c-v))))).trans_eq (by ring)
  rw [exchange]
  apply (sum_le_sum fun v _ => ht v).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hu,hv]

theorem path_sum (h : Zone p j) (hw : r ≠ w) (ha : avgBound p j) (hg : g = w)
    (S C V : Finset Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ c ∈ C, ∑ v ∈ V, Toll.path q w (next i r) g a c v ≤
      20 * remotePath j r w k l := by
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
  apply (sum_le_sum fun c _ => at_leg q h hw ha hg S V c).trans
  simp only [← mul_sum,sum_add_distrib,← sum_mul]
  unfold remotePath
  linarith only [mul_le_mul_of_nonneg_right hx (load_nn j r w q.k0 q.l0),
    mul_le_mul_of_nonneg_right ht (mul_nonneg (size_nn r w) (add_nonneg q.k0 q.l0))]

end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
