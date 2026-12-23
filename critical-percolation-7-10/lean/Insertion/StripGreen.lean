module

public import Insertion.StripPolynomial
public import Insertion.StripBill
public import Insertion.OrbitProof

@[expose] public section


/-! M13 (1091–1128, 1556), Q08. Convert finite sums over directions
to the already certified shifted Green coefficients. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

theorem adj_eq (f : Test) (x : Point) : adj f x = 20*Lace.average nnSteps f x := by
  have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
  have he : univ.image edge = nn.finite.toFinset := by
    ext z
    rw [mem_image,nn.finite.mem_toFinset]
    exact ⟨fun ⟨i,_,h⟩ => h ▸ edge_mem i,fun h => (Motion.edge_range h).imp
      (fun i hi => ⟨mem_univ i,hi⟩)⟩
  rw [average_sum nn.finite,hd,← he,sum_image edge_inj.injOn,adj]
  push_cast
  ring

theorem walk_coeff {m : ℕ} (hm : m ≤ 4) (n : ℕ) (x : Point) :
    walk n (coeff m 0) x = 20^n*coeff m n x := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,show walk n (coeff m 0) = fun y => 20^n*coeff m n y from funext ih,
      adj_mul]
    simp only [adj_eq,← ReturnCertificate.advance hm,pow_succ]
    ring

def V (p : unitInterval) (n l : ℕ) (x : Point) : ℝ := (Prefixes.V p n l x).toReal

theorem v_nn (p : unitInterval) (n l : ℕ) : 0 ≤ V p n l := fun _ => ENNReal.toReal_nonneg

theorem v_eq (hp : p < pc nnSteps) (n l : ℕ) :
    Prefixes.V p n l = fun x => ENNReal.ofReal (V p n l x) := by
  ext x
  apply Eq.symm
  apply ENNReal.ofReal_toReal
  rw [(Continuation.v_modes hp n l).coeff x]
  exact ENNReal.ofReal_ne_top

theorem adj_v (hp : p < pc nnSteps) (n l : ℕ) (x : Point) :
    adj (V p n l) x = 20 * V p n (l+1) x := by
  have hh := congrFun (Prefixes.next p n l) x
  rw [v_eq hp _ (l+1),v_eq hp n l,Triangle.average_real (v_nn p n l)] at hh
  have h₀ : 0 ≤ Lace.average nnSteps (V p n l) x := by
    rw [average_sum nn.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => v_nn _ _ _ _)
  rw [adj_eq,(ENNReal.ofReal_eq_ofReal_iff (v_nn _ _ _ _) h₀).mp hh]

theorem walk_v (hp : p < pc nnSteps) (n l t : ℕ) (x : Point) :
    walk t (V p n l) x = 20^t * V p n (l+t) x := by
  induction t generalizing x with
  | zero => simp [walk]
  | succ t ih =>
    rw [walk,show walk t (V p n l) = fun y => 20^t * V p n (l+t) y from funext ih,
      adj_mul]
    simp only [adj_v hp,pow_succ,← Nat.add_assoc]
    ring

theorem v_zero (hp : p < pc nnSteps) (x : Point) : V p 2 0 x = pair p x := by
  unfold V
  rw [Prefixes.V,show convPow (positiveStep nnSteps) 0 = Spread.atom 10 from rfl,Spread.conv_atom,pair_real hp,ENNReal.toReal_ofReal (pair_pos _ _)]

end C710.NoBLE.Directed.Spatial.Cut.Strip
