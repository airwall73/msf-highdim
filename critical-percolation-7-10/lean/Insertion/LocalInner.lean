module

public import Insertion.LocalCell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Keep the marked gap in the other two arms and the exact dependence of the triangular costs on the row. -/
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

variable (q : SpreadCost p A H k l)

def arm (j : Fin 6) (o w g₀ b c v : Point) (f g : Point → Point) :=
  puncture p (c-v)*q.slope (c-v)*(puncture p b*cell p j o w g₀ b c (f (c-v)) (g (c-v)))

theorem arm_nn (j : Fin 6) (o w g₀ b c v : Point) (f g : Point → Point) : 0 ≤ arm q j o w g₀ b c v f g :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (q.pos _)) (mul_nonneg (puncture_nn _ _) (cell_nn _ _ _ _ _ _ _ _ _))

theorem arm_sum (h : Zone p j) (hr : Strong p j) (B C V : Finset Point) (o w g₀ : Point) (f g : Point → Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, arm q j o w g₀ b c v f g ≤ base1 j o w*l := by
  have hf := band1 h hr ∅ ∅ o w g₀ 0 0
  simp only [sum_empty] at hf
  let D := C.biUnion fun c => V.map (Equiv.subLeft c).toEmbedding
  let F := fun b c y => puncture p y * q.slope y * (puncture p b * cell p j o w g₀ b c (f y) (g y))
  have hh (b c) (hc : c ∈ C) : ∑ v ∈ V, arm q j o w g₀ b c v f g ≤ ∑ y ∈ D, F b c y := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F b c)
      (subset_biUnion_of_mem (fun c => V.map (Equiv.subLeft c).toEmbedding) hc)
      (fun y _ _ => mul_nonneg (mul_nonneg (puncture_nn _ _) (q.pos _))
        (mul_nonneg (puncture_nn _ _) (cell_nn _ _ _ _ _ _ _ _ _))))
    rw [sum_map]
    exact le_rfl
  apply (sum_le_sum (s:=B) fun b _ => sum_le_sum fun c hc => hh b c hc).trans
  have hx : (∑ b ∈ B, ∑ c ∈ C, ∑ y ∈ D, F b c y) =
      ∑ y ∈ D, ∑ b ∈ B, ∑ c ∈ C, F b c y := by
    rw [sum_comm (s:=D)]
    exact sum_congr rfl fun b _ => sum_comm
  rw [hx]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (overlap q D) hf)
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    unfold F
    apply le_trans _ ((mul_le_mul_of_nonneg_left (band1 h hr B C o w g₀ (f y) (g y))
      (mul_nonneg (puncture_nn _ _) (q.pos _))).trans_eq (mul_comm _ _))
    simp only [mul_sum,le_refl]

def center (p : unitInterval) (j : Fin 6) (k : ℝ) (o w g₀ b c v : Point) :=
  puncture p v * puncture p (v-b) * (k * cell p j o w g₀ b c 0 0)

theorem center_sum (h : Zone p j) (hr : Strong p j) (hk : 0 ≤ k) (B C V : Finset Point) (o w g₀ : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, center p j k o w g₀ b c v ≤ base2 j o w*k := by
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (band2 h hr B C o w g₀ 0 0) hk)
  simp only [center,← sum_mul,mul_sum]
  refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  have he : ∑ v ∈ V, puncture p v * puncture p (v-b) ≤ reduced p 2 b := by
    simpa only [sub_zero] using open_join h V 0 b
  exact (mul_le_mul_of_nonneg_right he (mul_nonneg hk
    (cell_nn p j o w g₀ b c 0 0))).trans_eq (by ring)

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
