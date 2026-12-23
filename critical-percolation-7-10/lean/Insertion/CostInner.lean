module

public import Insertion.CostAxis

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Integrate the three internal marked legs in coordinates relative to the preceding mark. -/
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

variable {A : Finset Point} {H : Feed} {k l : ℝ} (q : SpreadCost p A H k l)

def joinArm (s b c v : Point) (f g : Point → Point) :=
  T p (c-v)*q.slope (c-v)*(T p b*bandCell p s b c (f (c-v)) (g (c-v)))

theorem joinArm_nn (s b c v : Point) (f g : Point → Point) : 0 ≤ joinArm q s b c v f g :=
  mul_nonneg (mul_nonneg (T_nn _ _) (q.pos _)) (mul_nonneg (T_nn _ _) (bandCell_nn _ _ _ _ _ _))

theorem joinArm_sum (h : Zone p j) (B C V : Finset Point) (s : Point) (f g : Point → Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, joinArm q s b c v f g ≤ 60*(k+l) := by
  let D := C.biUnion fun c => V.map (Equiv.subLeft c).toEmbedding
  let F := fun b c y => T p y * q.slope y * (T p b * bandCell p s b c (f y) (g y))
  have hh (b c) (hc : c ∈ C) : ∑ v ∈ V, joinArm q s b c v f g ≤ ∑ y ∈ D, F b c y := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F b c)
      (subset_biUnion_of_mem (fun c => V.map (Equiv.subLeft c).toEmbedding) hc)
      (fun y _ _ => mul_nonneg (mul_nonneg (T_nn _ _) (q.pos _))
        (mul_nonneg (T_nn _ _) (bandCell_nn _ _ _ _ _ _))))
    rw [sum_map]
    exact le_rfl
  apply (sum_le_sum (s:=B) fun b _ => sum_le_sum fun c hc => hh b c hc).trans
  have hx : (∑ b ∈ B, ∑ c ∈ C, ∑ y ∈ D, F b c y) =
      ∑ y ∈ D, ∑ b ∈ B, ∑ c ∈ C, F b c y := by
    rw [sum_comm (s:=D)]
    exact sum_congr rfl fun b _ => sum_comm
  rw [hx]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (q.overlap D) (by norm_num : (0:ℝ) ≤ 60))
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    unfold F
    apply le_trans _ ((mul_le_mul_of_nonneg_left (band_short h B C s (f y) (g y))
      (mul_nonneg (T_nn _ _) (q.pos _))).trans_eq (mul_comm _ _))
    simp only [mul_sum,le_refl]

def central (p : unitInterval) (k : ℝ) (s b c v : Point) :=
  T p v * T p (v-b) * (k * bandCell p s b c 0 0)

theorem central_sum (h : Zone p j) (hk : 0 ≤ k) (B C V : Finset Point) (s : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, central p k s b c v ≤ 60*k := by
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (band_full h B C s 0 0) hk)
  simp only [central,← sum_mul,mul_sum]
  refine sum_le_sum fun b _ => sum_le_sum fun c _ => ?_
  have he : ∑ v ∈ V, T p v * T p (v-b) ≤ fullBubble p b := by
    simpa only [sub_zero] using fb_pair h V 0 b
  exact (mul_le_mul_of_nonneg_right he (mul_nonneg hk
    (bandCell_nn p s b c 0 0))).trans_eq (by ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
