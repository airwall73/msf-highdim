module

public import Insertion.SpanRates
public import Insertion.SpanFourth

@[expose] public section


/-! M15–M16, 1569. Integrate the midpoint price against the
punctured gap instead of taking its supremum before summation. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def gapRate (j : Fin 6) :=
  moveRate j (neighborPair j + nearPrice j) (2*(neighborPair j + nearPrice j) + 37/100)

theorem step_le (p : unitInterval) (j : Fin 6) (d q : Point) :
    atStep p j d q ≤ (puncture p q + reduced p 2 q) * mD j +
      (2*(puncture p q + reduced p 2 q) + reduced p 3 q)*(15/1000) := by
  have ha : directU p d q ≤ puncture p q := by
    rw [directU]
    split
    · exact puncture_nn _ _
    exact le_rfl
  have hb : openQ p q ≤ reduced p 2 q := by
    rw [openQ]
    split
    · exact reduced_nn _ _ _
    exact le_rfl
  have hc : openF p q ≤ sidesCost p q := by
    rw [openF]
    split
    · exact sidesCost_nn _ _
    exact le_rfl
  unfold atStep atVisit atMiddle
  unfold sidesCost at hc
  linarith only [mul_le_mul_of_nonneg_right (add_le_add ha hb) (mD_nn j),
    hc,show 0 ≤ puncture p q from puncture_nn _ _]

theorem travel_gap (h : Zone p j) (D : Finset Point) :
    ∑ d ∈ D, puncture p d * travel p j d ≤ gapRate j := by
  have ht (i : Dir) : (∑ d ∈ D, puncture p d * atStep p j d (d-edge i)) ≤
      (neighborPair j + nearPrice j) * mD j +
      (2*(neighborPair j + nearPrice j) + 37/100)*(15/1000) := by
    have ha := (fold_at h.sub 1 D (edge i)).trans (paired_neighbor h i)
    rw [reduce_one] at ha
    have hb := (fold_at h.sub 2 D (edge i)).trans (cube_edge h (edge_mem i))
    have hc := (fold_at h.sub 3 D (edge i)).trans (fourth_edge h i)
    have hf (d : Point) :
        puncture p d * atStep p j d (d-edge i) ≤
        (puncture p d * puncture p (d-edge i) + puncture p d * reduced p 2 (d-edge i))*mD j +
        (2*(puncture p d * puncture p (d-edge i) + puncture p d * reduced p 2 (d-edge i)) +
          puncture p d * reduced p 3 (d-edge i))*(15/1000) :=
      (mul_le_mul_of_nonneg_left (step_le p j d _) (puncture_nn p d)).trans_eq (by ring)
    apply (sum_le_sum fun d _ => hf d).trans
    simp only [sum_add_distrib,← sum_mul,← mul_sum]
    linarith only [ha,hb,hc,mul_le_mul_of_nonneg_right (add_le_add ha hb) (mD_nn j)]
  have he := sum_le_sum (s:=univ) fun i _ => ht i
  rw [sum_const,nsmul_eq_mul,dir_count] at he
  have hv (d : Point) : puncture p d * travel p j d =
      (p:ℝ)*∑ i, puncture p d * atStep p j d (d-edge i) := by
    rw [travel,← mul_sum,mul_left_comm]
  rw [sum_congr rfl (fun d _ => hv d),← mul_sum,sum_comm]
  apply (mul_le_mul h.rate he (sum_nonneg fun i _ => sum_nonneg fun d _ =>
    mul_nonneg (puncture_nn _ _) (add_nonneg (atVisit_nn _ _ _ _) (atMiddle_nn _ _ _)))
      (by norm_num)).trans_eq
  unfold gapRate moveRate
  push_cast
  ring

theorem service_simple (p : unitInterval) (j : Fin 6) (c d : Point) {k : ℝ}
    (hc : R c ≤ k) (hm : ∀ i, middle c (d-edge i) ≤ k) :
    service p j c d ≤ ground p j d + travel p j d * k := by
  rw [service,ground,travel,mul_assoc,← mul_add,sum_mul,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) p.property.1
  rw [costOne,atStep,add_mul,add_assoc]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left hc (atVisit_nn _ _ _ _))
    (mul_le_mul_of_nonneg_left (hm i) (atMiddle_nn _ _ _)))

theorem service_same (h : Zone p j) (c : Point) :
    service p j c 0 ≤ onBase j + onMove j * (2*R c + 1/2) := by
  have hc : R c ≤ 2*R c + 1/2 := by linarith only [show 0 ≤ R c from R_nn _]
  exact (service_simple p j c 0 hc (middle_same c)).trans (add_le_add (rates_on h).1
    (mul_le_mul_of_nonneg_right (rates_on h).2 ((R_nn c).trans hc)))

theorem service_start (h : Zone p j) (hw : avgBound p j) {d : Point} (hd : d ≠ 0) :
    service p j 0 d ≤ offBase j + offMove j * ((R d + 1)/2) := by
  have hc : R 0 ≤ (R d+1)/2 := by rw [R_zero]; linarith only [show 0 ≤ R d from R_nn _]
  apply (service_simple p j 0 d hc _).trans (add_le_add (rates_off h hw hd).1
    (mul_le_mul_of_nonneg_right (rates_off h hw hd).2 ((R_nn 0).trans hc)))
  intro i
  rw [middle,zero_add,zero_add]
  linarith only [edge_sum d i]

theorem service_other (h : Zone p j) (hw : avgBound p j) {c x : Point} (hd : x ≠ c) :
    service p j c (x-c) ≤ offBase j + offMove j * (2*R c+(R x+1)) := by
  have hc : R c ≤ 2*R c+(R x+1) := by
    linarith only [show 0 ≤ R c from R_nn _,show 0 ≤ R x from R_nn _]
  have ht := rates_off h hw (sub_ne_zero.mpr hd)
  exact (service_simple p j c (x-c) hc (middle_tip c x)).trans
    (add_le_add ht.1 (mul_le_mul_of_nonneg_right ht.2 ((R_nn c).trans hc)))

end C710.NoBLE.Directed.Spatial.Cut.Strip
