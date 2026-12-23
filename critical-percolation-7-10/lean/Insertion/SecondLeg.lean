module

public import Insertion.SecondShell

@[expose] public section


/-! M17–M19 (1529–1533, 1571–1575). Elementary incoming
rows. The zeroth row retains the vertex deletion. The next
three rows are powers of the punctured two-point function. -/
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

def limb (p : unitInterval) (n : ℕ) : Feed := fun i u b =>
  if b = u then 0 else if n = 0 then restricted p (touch {u}) (next i u) b
  else reduced p n (next i u-b)

theorem limb_nn (p : unitInterval) (n : ℕ) : 0 ≤ limb p n := by
  intro i u b
  rw [limb]
  split
  · exact le_rfl
  split
  · exact res_nn _ _ _ _
  exact reduced_nn _ _ _

theorem limb_flip (p : unitInterval) (n : ℕ) (a b : Point) :
    reduced p n (a-b) = reduced p n (b-a) := by
  have he := Prefixes.invariant_power (AddEquiv.neg Point) (F:=U p)
    (fun y => by simp [U,puncture_neg]) n (b-a)
  rw [← neg_sub b a]
  exact congrArg ENNReal.toReal he

theorem fourth_off (h : Zone p j) {x : Point} (hx : x ≠ 0) : reduced p 4 x ≤ 37/100 := by
  by_cases he : l1 x = 1
  · obtain ⟨i,rfl⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    exact fourth_edge h i
  have hn := mt l1_eq_zero.mp hx
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 37/100),
    ← show convPow (U p) 4 x = ENNReal.ofReal (reduced p 4 x) from congrFun (reduced_eq h.sub _) _]
  rcases h.ir with rfl|hf
  · apply (powers_initial (by decide : 4 ≤ 4) _).trans
    apply ENNReal.ofReal_le_ofReal
    have ht : coeff 4 4 x ≤ shellCap 4 2 := by
      have hm (l : ℕ) : coeff 4 (l+1) x ≤ coeff 4 l x := by
        rw [Orbit.recursion (by decide : 3+1 ≤ 4)]
        exact sub_le_self _ (ReturnCertificate.green_pos (by decide) _ _)
      exact (hm 3).trans ((hm 2).trans ((hm 1).trans ((hm 0).trans
        (shell_loss (by decide) (by decide) (by decide) (by omega)))))
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg alpha_nn _)).trans
      (by norm_num [alpha,shellCap,Shell.bound,Shell.row])
  have hv := Continuation.v_price h.sub hf (by decide : 2*4 < 10) 4 x
  have hh := pow_mono (puncture_step p) 4 x
  unfold smeared at hh
  rw [pow_scale,powers_mix,← ENNReal.ofReal_pow z_pos] at hh
  apply hh.trans
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ z_pos h.degree_p 4)) hv).trans
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have ht := c441 hx
  norm_num [Finite.val,alpha] at ht ⊢
  linarith

theorem puncture_edge_low (h : Zone p j) (i : Dir) :
    pTwo ≤ puncture p (edge i) := by
  rw [puncture,ite_eq_right (Plaquette.ne_zero i)]
  exact (show pTwo ≤ (p:ℝ) from h.lo).trans (direct_bond _ _)

theorem open_zero_low (h : Zone p j) : 20*pTwo^2 ≤ reduced p 2 0 := by
  have ht := open_two h.sub (univ.image edge) 0 0
  rw [sub_self,sum_image edge_inj.injOn] at ht
  simp only [zero_sub,sub_zero,puncture_neg,← sq] at ht
  have hn := (sum_le_sum (s:=univ) fun i _ =>
    pow_le_pow_left₀ (by norm_num [pTwo] : (0:ℝ) ≤ pTwo) (puncture_edge_low h i) 2)
  simpa only [sum_const,nsmul_eq_mul,dir_count,Nat.cast_ofNat] using hn.trans ht

theorem leg_unfold (p : unitInterval) (A : Finset Point) (B : Config) (u z : Point)
    (i : Dir) (H : Feed) :
    arrive p A H B u z i = ∑ b ∈ A.erase (next i u),
      restricted p (B ∪ touch {next i u}) z b * H i u b := by
  rw [arrive,← sum_erase A (a:=next i u) (f:=fun b =>
    if b = next i u then 0 else restricted p (B ∪ touch {next i u}) z b * H i u b) (by simp)]
  exact sum_congr rfl fun b hb => ite_eq_right (mem_erase.mp hb).1

theorem limb_same (h : Zone p j) (A : Finset Point) (B : Config) (u : Point)
    (i : Dir) {n : ℕ} (hn : n ≠ 0) :
    arrive p A (limb p n) B u u i +
      puncture p (edge (rev i)) * reduced p n 0 ≤ reduced p (n+1) (edge (rev i)) := by
  have he : next i u-u = edge (rev i) := by rw [next,opposite]; abel
  have ht := fold_open h.sub n (insert (next i u) (A.erase (next i u))) u (next i u)
  rw [sum_insert (notMem_erase _ _),he,sub_self,add_comm] at ht
  rw [leg_unfold]
  apply le_trans _ ht
  refine add_le_add (sum_le_sum fun b _ => ?_) le_rfl
  rw [limb,ite_eq_right hn]
  split
  · rw [mul_zero]
    exact mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)
  rename_i hb
  exact mul_le_mul_of_nonneg_right (restrict_open _ _ (Ne.symm hb)) (reduced_nn _ _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
