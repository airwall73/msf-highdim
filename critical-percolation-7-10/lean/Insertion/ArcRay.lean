module

public import Insertion.ArcFork
public import Insertion.ArcAngle

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). For unequal endpoints use the punctured arch and the sharper projection on every noncoincident direction. -/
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

def ray (p : unitInterval) (j : Fin 6) (x : Point) (i : Dir) :=
  folded p (x-edge i) + side x i * (4*openCap j+161/1000)

def atFirst (p : unitInterval) (j : Fin 6) (x : Point) (i : Dir) :=
  pathPair p (x-edge i) * tD j + mD j*ray p j x i +
    3*(openF p (x-edge i) * (slim j+21/1000) + fullCap j * closedPrice j)/2

theorem atFirst_nn (h : Zone p j) (x : Point) (i : Dir) : 0 ≤ atFirst p j x i := by
  have ha : 0 ≤ closedPrice j := (reduced_nn _ _ _).trans (cube_origin h)
  have hb : 0 ≤ ray p j x i := add_nonneg (folded_nn _ _)
    (mul_nonneg (side_nn _ _) (add_nonneg (mul_nonneg (by norm_num) (cap_nn _)) (by norm_num)))
  exact add_nonneg (add_nonneg (mul_nonneg (path_nn _ _) (tD_nn _)) (mul_nonneg (mD_nn _) hb))
    (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (F_nn _ _)
      (add_nonneg (slim_nn _) (by norm_num))) (mul_nonneg (full_nn _) ha))) (by norm_num))

theorem bridge_apart (h : Zone p j) (D : Finset Point) {u z a : Point} (i : Dir)
    (hz : z ≠ u) (ha : a = u ∨ a = z) (hq : u-z-edge i ≠ 0) (hD : next i u ∉ D) :
    ∑ b ∈ D, bridgeFee p j a u z i b ≤
      pathPair p (u-z-edge i)*tD j + mD j*ray p j (u-z) i := by
  have he : next i u-z = u-z-edge i := by rw [next]; abel
  let f := fun b => restricted p (touch {next i u}) z b * restricted p (touch {u}) (next i u) b
  have hv (b : Point) : restricted p (touch {next i u}) z b ≤ T p (b-z) :=
    (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)
  have hm : ∑ b ∈ D, f b ≤ pathPair p (u-z-edge i) := by
    have ht := fold_full h.sub 1 D z (next i u)
    rw [he,reduce_one] at ht
    rw [pathPair,ite_eq_right hq]
    apply le_trans _ ht
    refine sum_le_sum fun b hb => ?_
    have hh : b ≠ next i u := fun he => hD (he ▸ hb)
    apply mul_le_mul (hv b) _ (res_nn _ _ _ _) (T_nn _ _)
    rw [← neg_sub b (next i u),puncture_neg]
    exact restrict_open _ _ (Ne.symm hh)
  have hh : z-a = -(u-z) ∨ z-a = 0 := by
    rcases ha with h1|h1
    · exact .inl (by rw [h1,neg_sub])
    exact .inr (sub_eq_zero.mpr h1.symm)
  have ht := angle h (sub_ne_zero.mpr hz.symm) i (D.map (Equiv.subRight z).toEmbedding) hq hh
  rw [sum_map] at ht
  have hw : ∑ b ∈ D, f b * R (b-a) ≤ ray p j (u-z) i := by
    apply le_trans _ ht
    refine sum_le_sum fun b _ => ?_
    simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,joinedPair,
      show z-a+(b-z)=b-a by abel,show u-z-edge i-(b-z)= -(b-next i u) by rw [next]; abel,even_T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hv b)
      ((res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)) (res_nn _ _ _ _) (T_nn _ _)) (R_nn _)
  change ∑ b ∈ D, f b * (tD j + mD j*R (b-a)) ≤ _
  simp only [mul_add,mul_left_comm (f _) (mD j),sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right hm (tD_nn _))
    (mul_le_mul_of_nonneg_left hw (mD_nn _))

theorem end_apart (h : Zone p j) (hv : avgBound p j) (A Y : Finset Point) (B : Config)
    {u z a : Point} (i : Dir) (hz : z ≠ u) (ha : a = u ∨ a = z) :
    arrive p A (weightedEnds p Y a) B u z i ≤ atFirst p j (u-z) i := by
  have he : next i u-z = u-z-edge i := by rw [next]; abel
  by_cases hq : u-z-edge i = 0
  · apply le_trans _ (atFirst_nn h _ _)
    apply sum_nonpos
    intro b _
    split
    · exact le_rfl
    rename_i hb
    rw [← sub_eq_zero.mp (he.trans hq),contact_zero _ _ (Ne.symm hb),zero_mul]
  apply (bridge_fee h A Y B a u z i).trans
  refine add_le_add (bridge_apart h _ i hz ha hq (notMem_erase _ _)) ?_
  have hx : a = z ∨ R ((incoming i u).origin-a) ≤ 1 := by
    rcases ha with he|he
    · right
      change R (next i u-a) ≤ 1
      rw [he,show next i u-u = -edge i by rw [next]; abel,R_neg]
      exact (show R (edge i) = 1 from Plaquette.unit_sq _).le
    exact .inl he
  rw [openF,ite_eq_right hq,← he]
  exact div_le_div_of_nonneg_right (fork_boundary h hv (incoming i u) z a hx _ Y) (by norm_num)

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
