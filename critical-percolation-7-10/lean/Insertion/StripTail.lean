module

public import Insertion.StripSix
public import Insertion.StripShell

@[expose] public section


/-! M13 (1556). The weighted remainder at the sixth step is exactly
where the first bootstrap column is evaluated. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams Continuation
open scoped ENNReal

theorem R_nn : 0 ≤ R := fun _ => sq_nonneg _

theorem R_neg (x : Point) : R (-x) = R x := by
  simp [R,euclidean]

theorem walk_nn {f : Test} (hf : 0 ≤ f) (n : ℕ) : 0 ≤ walk n f := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x
    rw [walk,adj]
    exact sum_nonneg fun _ _ => ih _

theorem walk_scale {f : Test} (hf : 0 ≤ f) (n : ℕ) :
    (fun x => ENNReal.ofReal (walk n f x)) =
      fun x => ENNReal.ofReal (20^n)*conv (fun y => ENNReal.ofReal (f y)) (convPow Triangle.J n) x := by
  induction n with
  | zero =>
    rw [show convPow Triangle.J 0 = Spread.atom 10 from rfl,Spread.conv_atom_right]
    simp [walk]
  | succ n ih =>
    funext x
    rw [walk,adj_eq,ENNReal.ofReal_mul (by norm_num),
      ← Triangle.average_real (walk_nn hf n),ih,conv_comm Triangle.J,conv_scale,
      conv_assoc,pow_succ',ENNReal.ofReal_mul (by norm_num),mul_assoc]
    rfl

theorem wt_nn (p : unitInterval) : 0 ≤ weight (T p) :=
  fun _ => mul_nonneg (R_nn _) (T_nn _ _)

def folded (p : unitInterval) := Lace.convolution (weight (T p)) (T p)
theorem folded_nn (p : unitInterval) : 0 ≤ folded p :=
  fun _ => tsum_nonneg fun _ => mul_nonneg (wt_nn p _) (T_nn _ _)

theorem fold_weight (hp : p < pc nnSteps) (s : Finset Point) (y : Point) :
    ∑ x ∈ s, weight (T p) x * T p (x+y) ≤ folded p y := by
  rw [← ENNReal.ofReal_le_ofReal_iff (folded_nn _ _),
    show ENNReal.ofReal (folded p y) = conv (fun x => ENNReal.ofReal (weight (T p) x))
      (positiveTau nnSteps p) y from congrFun (conv_ofReal (trace_sum hp)
        (Bootstrap.nn_sum hp) (wt_nn p) (T_nn p)).symm y,
    conv,ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (wt_nn _ _) (T_nn _ _))]
  apply le_trans _ (ENNReal.sum_le_tsum (s.map (Equiv.neg Point).toEmbedding))
  rw [sum_map]
  refine sum_le_sum fun x _ => ?_
  change _ ≤ ENNReal.ofReal (weight (T p) (-x)) * ENNReal.ofReal (T p (y - -x))
  rw [ENNReal.ofReal_mul (wt_nn _ _),weight,weight,R_neg,even_T,sub_neg_eq_add,add_comm y]

theorem walk_weight (hp : p < pc nnSteps) (n : ℕ) (x : Point) :
    ENNReal.ofReal (walk n (folded p) x) = ENNReal.ofReal (20^n)*W p 1 n x := by
  have he : (fun x => ENNReal.ofReal (R x) * positiveTau nnSteps p x) =
      fun x => ENNReal.ofReal (weight (T p) x) := by
    funext y
    exact (ENNReal.ofReal_mul (R_nn y)).symm
  rw [congrFun (walk_scale (folded_nn p) n) x,W,Spread.pow_one]
  simp only [show (fun x => ENNReal.ofReal (euclidean x^2) * positiveTau nnSteps p x) =
    fun x => ENNReal.ofReal (weight (T p) x) from he]
  rw [show conv (fun x => ENNReal.ofReal (weight (T p) x)) (positiveTau nnSteps p) =
    fun x => ENNReal.ofReal (folded p x) from
      conv_ofReal (trace_sum hp) (Bootstrap.nn_sum hp) (wt_nn p) (T_nn p)]

theorem tail (hp : p < pc nnSteps) {c : ℝ} (hc : 0 ≤ c)
    (hw : weights p 0 ≤ ENNReal.ofReal c) (s : Finset Point) :
    term s 6 (T p) (T p) ≤ 20^6 * c := by
  have he := nb_pair (fold_weight hp s) 6 0
  simp only [add_zero] at he
  apply (he.trans (nb_walk (folded_nn p) 6 0)).trans
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (20:ℝ)^6*c),walk_weight hp,
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right hw _
end C710.NoBLE.Directed.Spatial.Cut.Strip
