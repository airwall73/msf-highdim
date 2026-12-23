module

public import Insertion.LocalPair
public import Insertion.LocalAverage

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the averaged exterior convolution on the internal marks. Both costs now depend on the row and on the equality of the endpoints. -/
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

theorem weighed (h : Zone p j) (S : Finset Point) (x y : Point) :
    ∑ b ∈ S, puncture p (b-x)*puncture p (b-y)*R (b-x) ≤ fullCap j := by
  have ht := legs_cap h (S.map (Equiv.subRight x).toEmbedding) (y-x)
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,legs,sub_sub_sub_cancel_right] at ht
  apply le_trans _ ht
  exact sum_le_sum fun b _ => by rw [← neg_sub b y,puncture_neg]

def cell (p : unitInterval) (j : Fin 6) (o w g b c r z : Point) :=
  puncture p (c-r)*puncture p (c-(b+z))*cap p j o w g b (c-r) (c-z)

theorem cell_nn (p : unitInterval) (j : Fin 6) (o w g b c r z : Point) : 0 ≤ cell p j o w g b c r z :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
    (add_nonneg (mul_nonneg (by norm_num) (front_pos _ _ _)) (mul_nonneg (mul_nonneg (by norm_num)
      (side_pos _ _ _ _ _)) (shell_nn _ _ _ _)))

theorem cell_sum (h : Zone p j) (C : Finset Point) (o w g b r z : Point) :
    ∑ c ∈ C, cell p j o w g b c r z ≤
      2*front j o w*reduced p 2 (b-(r-z)) + 2*fullCap j*shell p o w b := by
  let f := fun c => puncture p (c-r)*puncture p (c-(b+z))
  let L := fun c => chargeSide g w b (c-r) (c-z)
  have he (c) : cell p j o w g b c r z = 2*front j o w * f c +
      2*(f c*L c)*shell p o w b := by
    unfold cell cap f L
    ring
  have hu : ∑ c ∈ C, f c*L c ≤ fullCap j := by
    by_cases ha : g = w
    · simpa only [f,L,chargeSide,ha,ite_true] using weighed h C r (b+z)
    apply le_trans _ (weighed h C (b+z) r)
    refine sum_le_sum fun c _ => ?_
    simp only [f,L,chargeSide,ite_eq_right ha,show c-z-b=c-(b+z) by abel]
    exact le_of_eq (by ring)
  have hv : ∑ c ∈ C, f c ≤ reduced p 2 (b-(r-z)) := by
    rw [show b-(r-z) = b+z-r by abel]
    exact open_join h C r (b+z)
  simp only [he,sum_add_distrib,← sum_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hv (front_pos j o w),mul_le_mul_of_nonneg_right hu (shell_nn p o w b)]

def base1 (j : Fin 6) (o w : Point) :=
  2*front j o w*(81/1000) + 2*fullCap j*firstSum j o w

def base2 (j : Fin 6) (o w : Point) :=
  2*front j o w*(42/100) + 2*fullCap j*secondSum j o w

theorem band1 (h : Zone p j) (hr : Strong p j) (B C : Finset Point) (o w g r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, puncture p b * cell p j o w g b c r z ≤ base1 j o w := by
  simp only [← mul_sum]
  apply (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (cell_sum h C o w g b r z) (puncture_nn p b)).trans
  simp only [mul_add,mul_left_comm (puncture p _) (2*front j o w),
    mul_left_comm (puncture p _) (2*fullCap j),sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ((fold_at h.sub 2 B (r-z)).trans (small h _).2.2)
    (mul_nonneg (by norm_num) (front_pos _ _ _)))
    (mul_le_mul_of_nonneg_left (shell_one h hr B o w)
      (mul_nonneg (by norm_num) (full_nn _)))

theorem band2 (h : Zone p j) (hr : Strong p j) (B C : Finset Point) (o w g r z : Point) :
    ∑ b ∈ B, ∑ c ∈ C, reduced p 2 b * cell p j o w g b c r z ≤ base2 j o w := by
  simp only [← mul_sum]
  apply (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (cell_sum h C o w g b r z) (reduced_nn p 2 b)).trans
  simp only [mul_add,mul_left_comm (reduced p 2 _) (2*front j o w),
    mul_left_comm (reduced p 2 _) (2*fullCap j),sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (slide h B (r-z))
    (mul_nonneg (by norm_num) (front_pos _ _ _)))
    (mul_le_mul_of_nonneg_left (shell_two h hr B o w)
      (mul_nonneg (by norm_num) (full_nn _)))

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
