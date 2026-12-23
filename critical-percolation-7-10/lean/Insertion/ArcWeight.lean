module

public import Insertion.ReserveCut

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A punctured second factor pays only the one-step folded average away from zero. -/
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

def slim (j : Fin 6) := zMax * avgCap j

theorem slim_nn (j : Fin 6) : 0 ≤ slim j :=
  mul_nonneg (by norm_num [zMax]) (avg_nn _)

theorem spread (p : unitInterval) (x : Point) :
    puncture p x ≤ (p:ℝ)*∑ i, T p (x-edge i) := by
  have ht := puncture_step p x
  have he : nn.finite.toFinset = univ.image edge := by
    ext a
    rw [nn.finite.mem_toFinset,mem_image]
    exact ⟨fun h => by obtain ⟨i,rfl⟩ := Motion.edge_range h; exact ⟨i,mem_univ _,rfl⟩,
      by rintro ⟨i,_,rfl⟩; exact edge_mem i⟩
  rw [smear_sum nn.finite,he,sum_image (fun _ _ _ _ h => edge_inj h)] at ht
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg p.property.1
    (sum_nonneg fun _ _ => T_nn _ _))).mp ht

theorem cheaper (h : Zone p j) (ha : avgBound p j) (D : Finset Point) {g : Point} (hg : g ≠ 0) :
    ∑ x ∈ D, legs p g x * R x ≤ slim j := by
  have hh : ∑ x ∈ D, legs p g x * R x ≤ (p:ℝ)*adj (folded p) g := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (sum_le_sum (s:=univ) fun i _ => leg_weight h.sub D (g-edge i)) p.property.1)
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun x _ => ?_
    have ht := mul_le_mul (puncture_le p x) (spread p (g-x)) (puncture_nn _ _) (T_nn _ _)
    simp only [show ∀ i, g-edge i-x = g-x-edge i from fun _ => by abel,← sum_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_right ht (R_nn x)).trans_eq (by ring)
  have hw : 0 ≤ adj (folded p) g := sum_nonneg fun _ _ => folded_nn _ _
  exact hh.trans ((mul_le_mul h.rate (folded_avg h ha hg) hw (by norm_num)).trans_eq
    (by unfold slim zMax; ring))

theorem shifted (h : Zone p j) (ha : avgBound p j) (S : Finset Point) (x y : Point) (hy : y ≠ x) :
    ∑ b ∈ S, puncture p (b-x)*puncture p (b-y)*R (b-x) ≤ slim j := by
  have ht := cheaper h ha (S.map (Equiv.subRight x).toEmbedding) (sub_ne_zero.mpr hy)
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,legs,sub_sub_sub_cancel_right] at ht
  apply le_trans _ ht
  exact sum_le_sum fun b _ => by rw [← neg_sub b y,puncture_neg]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
