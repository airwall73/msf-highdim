module

public import Insertion.ArcBands

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum the translated arms at the smaller cap, retaining the single exceptional value explicitly. -/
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
open Local
open Toll (overlap open_join)
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable (q : SpreadCost p A H k l)

theorem arms (h : Zone p j) (hr : Strong p j) (ha : avgBound p j) (B C V : Finset Point) (o w g₀ : Point) (f g : Point → Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, arm q j o w g₀ b c v f g ≤ first j o w*l := by
  have hf := coat h hr ha ∅ ∅ o w g₀ 0 0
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
    apply le_trans _ ((mul_le_mul_of_nonneg_left (coat h hr ha B C o w g₀ (f y) (g y))
      (mul_nonneg (puncture_nn _ _) (q.pos _))).trans_eq (mul_comm _ _))
    simp only [mul_sum,le_refl]

theorem centered (h : Zone p j) (hr : Strong p j) (ha : avgBound p j) (hk : 0 ≤ k) (B C V : Finset Point) (o w g₀ : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, Local.center p j k o w g₀ b c v ≤ second j o w*k := by
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (wide h hr ha B C o w g₀ 0 0) hk)
  simp only [Local.center,← sum_mul,mul_sum]
  refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  have he : ∑ v ∈ V, puncture p v * puncture p (v-b) ≤ reduced p 2 b := by
    simpa only [sub_zero] using open_join h V 0 b
  exact (mul_le_mul_of_nonneg_right he (mul_nonneg hk
    (cell_nn p j o w g₀ b c 0 0))).trans_eq (by ring)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
