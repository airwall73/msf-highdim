module

public import Insertion.TollCell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The other three choices of a marked line. All kernel arguments at zero keep their exclusions. -/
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

namespace Toll
variable {A : Finset Point} {H : Feed} {k l : ℝ}

variable (q : SpreadCost p A H k l)

theorem overlap (D : Finset Point) :
    ∑ v ∈ D, puncture p v * q.slope v ≤ l := by
  have ht := q.along (D.map (Equiv.neg Point).toEmbedding) 0
  simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.neg_apply,zero_sub,neg_neg,puncture_neg] using ht

def arm (w g₀ s b c v : Point) (f g : Point → Point) :=
  puncture p (c-v)*q.slope (c-v)*(puncture p b*cell p w g₀ s b c (f (c-v)) (g (c-v)))

theorem arm_nn (w g₀ s b c v : Point) (f g : Point → Point) : 0 ≤ arm q w g₀ s b c v f g :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (q.pos _)) (mul_nonneg (puncture_nn _ _) (cell_nn _ _ _ _ _ _ _ _))

theorem arm_sum (h : Zone p j) (B C V : Finset Point) (w g₀ s : Point) (f g : Point → Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, arm q w g₀ s b c v f g ≤ 116/1000*l := by
  let D := C.biUnion fun c => V.map (Equiv.subLeft c).toEmbedding
  let F := fun b c y => puncture p y * q.slope y * (puncture p b * cell p w g₀ s b c (f y) (g y))
  have hh (b c) (hc : c ∈ C) : ∑ v ∈ V, arm q w g₀ s b c v f g ≤ ∑ y ∈ D, F b c y := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F b c)
      (subset_biUnion_of_mem (fun c => V.map (Equiv.subLeft c).toEmbedding) hc)
      (fun y _ _ => mul_nonneg (mul_nonneg (puncture_nn _ _) (q.pos _))
        (mul_nonneg (puncture_nn _ _) (cell_nn _ _ _ _ _ _ _ _))))
    rw [sum_map]
    exact le_rfl
  apply (sum_le_sum (s:=B) fun b _ => sum_le_sum fun c hc => hh b c hc).trans
  have hx : (∑ b ∈ B, ∑ c ∈ C, ∑ y ∈ D, F b c y) =
      ∑ y ∈ D, ∑ b ∈ B, ∑ c ∈ C, F b c y := by
    rw [sum_comm (s:=D)]
    exact sum_congr rfl fun b _ => sum_comm
  rw [hx]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (overlap q D) (by norm_num : (0:ℝ) ≤ 116/1000))
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    unfold F
    apply le_trans _ ((mul_le_mul_of_nonneg_left (band1 h B C w g₀ s (f y) (g y))
      (mul_nonneg (puncture_nn _ _) (q.pos _))).trans_eq (mul_comm _ _))
    simp only [mul_sum,le_refl]

def center (p : unitInterval) (k : ℝ) (w g₀ s b c v : Point) :=
  puncture p v * puncture p (v-b) * (k * cell p w g₀ s b c 0 0)

theorem center_sum (h : Zone p j) (hk : 0 ≤ k) (B C V : Finset Point) (w g₀ s : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, center p k w g₀ s b c v ≤ 306/1000*k := by
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (band2 h B C w g₀ s 0 0) hk)
  simp only [center,← sum_mul,mul_sum]
  refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  have he : ∑ v ∈ V, puncture p v * puncture p (v-b) ≤ reduced p 2 b := by
    simpa only [sub_zero] using open_join h V 0 b
  exact (mul_le_mul_of_nonneg_right he (mul_nonneg hk
    (cell_nn p w g₀ s b c 0 0))).trans_eq (by ring)

end Toll

end C710.NoBLE.Directed.Spatial.Cut.Strip
