module

public import Insertion.BoundPowers

@[expose] public section


/-! M14–M19, lines 1558–1575. Move one punctured leg at a time
and retain the step in every other leg of the product rule. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

theorem increase_conv {a b c : PositiveKernel 10} (h : a ≤ b) (he : b ≤ a+c) (n : ℕ) :
    convPow b (n+1) ≤ convPow a (n+1) +
      (fun x => ((n:ℝ≥0∞)+1) * conv c (convPow b n) x) := by
  induction n with
  | zero =>
    simpa only [Spread.pow_one,show convPow b 0 = Spread.atom 10 from rfl,Spread.conv_atom_right,
      Nat.cast_zero,zero_add,one_mul] using he
  | succ n ih =>
    have hi := conv_mono ih (le_refl b)
    rw [conv_comm (_+_) b,Spread.conv_add,conv_comm b (convPow a _),conv_comm b (fun x => _),conv_scale,conv_assoc] at hi
    have hj := conv_mono (le_refl (convPow a (n+1))) he
    rw [Spread.conv_add,conv_comm _ c] at hj
    intro x
    apply (hi x).trans
    refine (add_le_add ((hj x).trans (add_le_add le_rfl (conv_mono le_rfl (pow_mono h _) x)))
      le_rfl).trans_eq ?_
    simp only [Pi.add_apply,Nat.cast_succ,add_mul,one_mul,convPow]
    ac_rfl

theorem reduced_increase (h : Zone p j) {n : ℕ} (hn : n+1 ≤ 4) (x : Point) :
    reduced p (n+1) x ≤ alpha^(n+1)*coeff (n+1) (n+1) x +
      ((n:ℝ)+1)*(1064/1000)^n * (rise p * V p (2+n) (1+n) x) := by
  have he := (increase_conv (U_mono h.lo) (U_pivot h) n x).trans
    (add_le_add (powers_initial hn x) (mul_le_mul_right (U_mixed p n x) _))
  have hz := pow_le_pow_left₀ z_pos h.degree_p n
  have hn' := alpha_nn
  have hv : 0 ≤ V p (2+n) (1+n) x := v_nn p (2+n) (1+n) x
  have hc : 0 ≤ coeff (n+1) (n+1) x := ReturnCertificate.green_pos hn (n+1) x
  have hr := step_nn h.lo
  rw [reduced_eq h.sub,v_eq h.sub] at he
  have hb : (0:ℝ) ≤ (1064/1000)^n := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ alpha^(n+1)*coeff (n+1) (n+1) x +
      ((n:ℝ)+1)*(1064/1000)^n * (rise p * V p (2+n) (1+n) x))).mp
  apply he.trans
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add le_rfl
  rw [show ((n:ℝ)+1)*(1064/1000)^n * (rise p * V p (2+n) (1+n) x) =
      ((n:ℝ)+1)*((rise p*(1064/1000)^n)*V p (2+n) (1+n) x) by ring]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hr,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_one,← ENNReal.ofReal_pow z_pos]
  exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal hz) _) _) _

theorem off_cost (h : Zone p j) {n l : ℕ} {x : Point} {b : ℝ} (hn : n ≤ 4)
    (hb : 0 ≤ b) (hc : Orbit.cost n l x ≤ b) :
    rise p * V p n l x ≤ d j * (L^n*b) := by
  rcases h.ir with rfl|hf
  · rw [show rise StartingPoint.start = 0 by simp [rise,StartingPoint.start],zero_mul]
    exact mul_nonneg (d_nn _) (mul_nonneg (pow_nonneg L_nn _) hb)
  have he := (Continuation.v_price h.sub hf (by omega : 2*n < 10) l x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc (pow_nonneg L_nn _)))
  rw [v_eq h.sub] at he
  exact mul_le_mul h.rise_le ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (pow_nonneg L_nn _) hb)).mp he) (v_nn _ _ _ _) (d_nn _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
