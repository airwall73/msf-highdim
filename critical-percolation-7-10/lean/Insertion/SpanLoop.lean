module

public import Insertion.SpanCharge

@[expose] public section


/-! M15–M16 (1569). Reflect the initial triangle at fixed gap.
The midpoint contribution of the two marked sites is no larger
than the sum of their squared displacements. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

theorem service_pair (p : unitInterval) (j : Fin 6) (s : Point) {d : Point} (hd : d ≠ 0) :
    service p j s d + service p j (-d-s) d ≤
      (ground p j d + R s * travel p j d) + (ground p j d + R (-d-s) * travel p j d) := by
  unfold service ground travel
  simp only [mul_left_comm (R _) (p:ℝ),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ht := mul_le_mul_of_nonneg_left (middle_pair hd s i)
    (mul_nonneg p.property.1 (atMiddle_nn p j (d-edge i)))
  unfold costOne atStep
  linarith only [ht]

theorem loop_inner (h : Zone p j) (hw : avgBound p j) {d : Point} (hd : d ≠ 0) (A : Finset Point) :
    ∑ c ∈ A, legs p (-d) c * service p j c d ≤
      reduced p 2 (-d) * offBase j + openCap j * travel p j d := by
  let G := fun c => legs p (-d) c * ground p j d + legs p (-d) c * R c * travel p j d
  apply (reflect_bound A (-d) _ G (fun c =>
    mul_nonneg (legs_nn _ _ _) (service_nn h _ _)) ?_).trans
  · unfold G
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    exact add_le_add (mul_le_mul (sum_legs h.sub _ _) (rates_off h hw hd).1
      (ground_nn h _) (reduced_nn _ _ _))
      (mul_le_mul_of_nonneg_right ((legs_trace h.sub _ _).trans
        (open_fold h.sub h.weight (neg_ne_zero.mpr hd))) (travel_nn _ _ _))
  intro c
  unfold G
  rw [legs_flip]
  linarith only [mul_le_mul_of_nonneg_left (service_pair p j c hd) (legs_nn p (-d) c)]

def loopRate (j : Fin 6) := closedPrice j * offBase j + openCap j * gapRate j

theorem loop_rows (h : Zone p j) (hw : avgBound p j) (D A : Finset Point) :
    ∑ d ∈ D, ∑ c ∈ A, puncture p d * (legs p (-d) c * service p j c d) ≤ loopRate j := by
  have ht (d : Point) : puncture p d * (∑ c ∈ A, legs p (-d) c * service p j c d) ≤
      puncture p d * reduced p 2 (-d) * offBase j +
        openCap j * (puncture p d * travel p j d) := by
    by_cases hd : d = 0
    · simp [hd,puncture]
    exact (mul_le_mul_of_nonneg_left (loop_inner h hw hd A) (puncture_nn p d)).trans_eq (by ring)
  simp only [← mul_sum]
  apply (sum_le_sum fun d _ => ht d).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  have hh := fold_open h.sub 2 D 0 0
  simp only [zero_sub,sub_zero] at hh
  exact add_le_add (mul_le_mul_of_nonneg_right (hh.trans (cube_origin h)) (offBase_nn h hw))
    (mul_le_mul_of_nonneg_left (travel_gap h D) (cap_nn j))

theorem loop_service (h : Zone p j) (hw : avgBound p j) (a : Point) (S Z : Finset Point) :
    ∑ u ∈ S, ∑ z ∈ Z, loopPrice p a u z * service p j (z-a) (u-z) ≤ loopRate j := by
  have ht := loop_rows h hw (differences S Z) (Z.map (Equiv.subRight a).toEmbedding)
  rw [sum_comm,sum_map] at ht
  rw [sum_comm]
  apply le_trans _ ht
  refine sum_le_sum fun z hz => ?_
  refine sum_difference S hz (fun d =>
    mul_nonneg (puncture_nn _ _) (mul_nonneg (legs_nn _ _ _) (service_nn h _ _))) fun u => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,legs,loopPrice,
    show -(u-z)-(z-a)=-(u-a) by abel,puncture_neg]
  exact le_of_eq (by ring)

end C710.NoBLE.Directed.Spatial.Cut.Strip
