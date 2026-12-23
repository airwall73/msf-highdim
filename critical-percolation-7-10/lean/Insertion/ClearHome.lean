module

public import Insertion.ClearData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). With the pivot as reference, the old displacement is zero and the last displacement alone suffices for the path. -/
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
open Arc (flatCost owed slim slim_nn)
theorem old_sum (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hg : g = r) (A : Finset Point) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    ∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*flatCost j k l r g a ≤
      20*homeOld j r w k l := by
  have hs : ∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*R (a-g) ≤
      20*front j r w := by
    apply le_trans _ (Local.square h ha (.inl hg) A 0)
    simp only [lead,ite_self,add_zero,Strip.joint]
    exact sum_le_sum fun i _ => sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (puncture_le _ _) (T_nn _ _)) (R_nn _)
  have ht := bridge_flat h hr (active A r) r w (by simp [active])
  let d := 1009/1000*owed k r g + (k+l)*(91/1000)
  let e := 27/1000*owed k r g+k*fullCap j+l*slim j
  have he : 0 ≤ e := by
    have h₁ := full_nn j
    have h₂ := slim_nn j
    have hw : 0 ≤ owed k r g := ite_nonneg le_rfl hk
    unfold e
    positivity
  change (∑ i, ∑ a ∈ active A r i, T p (a-w)*puncture p (a-next i r)*(d*R (a-g)+e)) ≤ _
  simp only [mul_add,sum_add_distrib,mul_left_comm (T _ _ * puncture _ _) d,← mul_sum,← sum_mul]
  unfold homeOld d
  have hx := mul_le_mul_of_nonneg_right ht he
  unfold e at hx ⊢
  simp only [owed,ite_eq_left hg] at hx ⊢
  linarith only [mul_le_mul_of_nonneg_left hs (add_nonneg hk hl),hx]


theorem home_leg (h : Zone p j) (ha : avgBound p j) (hw : g ≠ w) (hg : g = r ∨ g = w)
    (S : Finset Point) (c v : Point) :
    ∑ i, ∑ a ∈ active S r i, costAt p w (next i r) g a v c v ≤ 20*Arc.tariff j r w v := by
  apply le_trans _ (Arc.point h ha hg S v)
  simp only [lead,ite_eq_right hw]
  exact sum_le_sum fun i _ => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (min_le_right _ _) (joint_nn p w (next i r) a v)

variable (q : SpreadCost p A H k l)

theorem home_path (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hw : g ≠ w) (hg : g = r ∨ g = w) (S C V : Finset Point) :
    ∑ i, ∑ a ∈ active S r i, ∑ c ∈ C, ∑ v ∈ V, Toll.path q w (next i r) g a c v ≤
      20 * (1009/1000*Arc.loadRate j r w k l) := by
  have hm := full_mass h C 0
  simp only [sub_zero] at hm
  have hx : ∑ c ∈ C, X p root c ≤ 1009/1000 := by linarith only [hm,(global_prices j).1]
  have ht (c v) : ∑ i, ∑ a ∈ active S r i, Toll.path q w (next i r) g a c v ≤
      (20*X p root c)*(T p v*q.slope (c-v)*Arc.tariff j r w v) := by
    simp only [Toll.path,← mul_sum]
    exact (mul_le_mul_of_nonneg_left (home_leg h ha hw hg S c v)
      (mul_nonneg (show 0 ≤ X p root c from measureReal_nonneg)
        (mul_nonneg (T_nn p v) (q.pos (c-v))))).trans_eq (by ring)
  apply le_trans _ ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hx (Arc.load_nn j r w q.k0 q.l0)) (by norm_num : (0:ℝ) ≤ 20)))
  rw [exchange,sum_mul,mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [exchange]
  apply (sum_le_sum fun v _ => ht c v).trans
  rw [← mul_sum,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Arc.tariff_sum q h hr r w V c)
    (mul_nonneg (by norm_num) measureReal_nonneg)

end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
