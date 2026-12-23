module

public import Insertion.CostCell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Integrate the site inserted on the first leg, using the uniform translated gap estimate. -/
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

variable {A : Finset Point} {H : Feed} {k l : ℝ}

theorem SpreadCost.k0 (q : SpreadCost p A H k l) : 0 ≤ k := (q.pos 0).trans (q.ceiling _)
theorem SpreadCost.l0 (q : SpreadCost p A H k l) : 0 ≤ l := by simpa using q.along ∅ 0

theorem SpreadCost.across (q : SpreadCost p A H k l) (D : Finset Point) (x y : Point) :
    ∑ v ∈ D, T p (v-x) * q.slope (y-v) ≤ k + l := by
  have hh := q.along (D.map (Equiv.subRight x).toEmbedding) (y-x)
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,sub_sub_sub_cancel_right] at hh
  simp only [K_delta,add_mul,sum_add_distrib]
  refine add_le_add ?_ hh
  by_cases he : x ∈ D
  · rw [sum_eq_single_of_mem x he (fun v _ hv => by simp [atom,sub_eq_zero,hv])]
    simp [atom,q.ceiling]
  rw [sum_eq_zero fun v hv => by simp [atom,sub_eq_zero,show v ≠ x from fun ht => he (ht ▸ hv)]]
  exact q.k0

theorem SpreadCost.overlap (q : SpreadCost p A H k l) (D : Finset Point) :
    ∑ v ∈ D, T p v * q.slope v ≤ k+l := by
  have ht := q.across (D.map (Equiv.neg Point).toEmbedding) 0 0
  simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.neg_apply,zero_sub,neg_neg,sub_zero,even_T] using ht

def axial (p : unitInterval) (s b c v : Point) :=
  T p b * (T p c*T p (c-b)) * T p (v-b) * swapCap p s v c v

theorem axial_nn (p : unitInterval) (s b c v : Point) : 0 ≤ axial p s b c v :=
  mul_nonneg (mul_nonneg (mul_nonneg (T_nn _ _) (mul_nonneg (T_nn _ _) (T_nn _ _)))
    (T_nn _ _)) (sc_nn _ _ _ _ _)

theorem axial_outer (h : Zone p j) (B V : Finset Point) (s : Point) :
    ∑ b ∈ B, ∑ v ∈ V, T p b*T p (v-b)*fullBubble p (v-s) ≤ 4 := by
  rw [sum_comm]
  apply le_trans _ (fb_join h V 0 s)
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (fb_nn _ _)
  apply le_trans _ (fb_pair h B 0 v)
  exact sum_le_sum fun b _ => by rw [sub_zero,← neg_sub b v,even_T]

theorem axial_inner (h : Zone p j) (B C : Finset Point) :
    ∑ b ∈ B, ∑ c ∈ C, T p b * (T p c*T p (c-b)) ≤ 4 := by
  apply le_trans _ (fb_join h B 0 0)
  refine sum_le_sum fun b _ => ?_
  rw [← mul_sum]
  refine mul_le_mul (by simpa only [sub_zero] using fb_large p b) ?_
    (sum_nonneg fun _ _ => mul_nonneg (T_nn _ _) (T_nn _ _)) (fb_nn _ _)
  simpa only [sub_zero] using fb_pair h C 0 b

theorem axial_sum (q : SpreadCost p A H k l) (h : Zone p j) (B C V : Finset Point) (s : Point) :
    ∑ b ∈ B, ∑ c ∈ C, ∑ v ∈ V, axial p s b c v * q.slope (c-v) ≤
      36*(k+l)+12*k := by
  let f := fun b c => T p b * (T p c*T p (c-b))
  let g := fun b v => T p b * T p (v-b)*fullBubble p (v-s)
  let w := fun b c => T p c * T p (c-b)*R c
  have hg (b v) : 0 ≤ g b v := mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) (fb_nn _ _)
  have hw (b c) : 0 ≤ w b c := mul_nonneg (mul_nonneg (T_nn _ _) (T_nn _ _)) (R_nn _)
  have ht (b c) : ∑ v ∈ V, axial p s b c v * q.slope (c-v) ≤
      9*(k+l)*f b c + (3*k*∑ v ∈ V, g b v)*w b c := by
    have hn : 0 ≤ f b c := mul_nonneg (T_nn _ _) (mul_nonneg (T_nn _ _) (T_nn _ _))
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (q.across V b c) (by norm_num : (0:ℝ) ≤ 9)) hn) le_rfl)
    simp only [mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (q.ceiling (c-v))
        (by norm_num : (0:ℝ) ≤ 3)) (hg b v)) (hw b c)))
    simp only [axial,swapCap,sub_self,R_zero,add_zero,f,g,w]
    exact le_of_eq (by ring)
  apply (sum_le_sum fun b _ => sum_le_sum fun c _ => ht b c).trans
  simp only [sum_add_distrib,← mul_sum]
  refine add_le_add ?_ ?_
  · have hh : ∑ b ∈ B, ∑ c ∈ C, f b c ≤ 4 := axial_inner h B C
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ) ≤ 9)
      (add_nonneg q.k0 q.l0))).trans_eq (by ring)
  have ha (b) : ∑ c ∈ C, w b c ≤ 1 := by
    simpa only [sub_zero,w] using weighted_join h C 0 b
  have hb : ∑ b ∈ B, ∑ v ∈ V, g b v ≤ 4 := axial_outer h B V s
  apply le_trans _ ((mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
    q.k0)).trans_eq (show 3*k*4=12*k by ring))
  rw [mul_sum]
  exact sum_le_sum fun b _ => mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (by norm_num) q.k0) (sum_nonneg fun _ _ => hg _ _)) (ha b)

end C710.NoBLE.Directed.Spatial.Cut.Strip
