module

public import Insertion.StripTen
public import Insertion.GreenRows

@[expose] public section


/-! M13, N22 (1091–1155, 1556). The short part of the weighted sum
uses the spatial estimate twice, before the Fourier remainder. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams

def g (j : Fin 6) (k : ℕ) : ℝ := alpha*((Shell.bound 1 k:ℝ)/10^12) +
  d j * (alpha^2*((Shell.bound 2 k:ℝ)/10^12) + 2*d j*(L^3*(156504/10^6)))

theorem g_nn (j : Fin 6) (k : ℕ) : 0 ≤ g j k := by
  have := d_nn j
  have := L_nn
  have := alpha_nn
  unfold g
  positivity

theorem on_shell (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) (x : Point) (hx : l1 x ≤ 10) :
    T p x ≤ g j (l1 x) := by
  have bk := local_bk hb
  have h₁ := (Shell.green_bounds (by decide : 1 ≤ 1) (by decide) x hx).2
  have h₂ := (Shell.green_bounds (by decide : 1 ≤ 2) (by decide) x hx).2
  have h₃ := v_step hp hu hf (by decide : 3 ≤ 4) (by decide : 2*1 ≤ 1+1) bound3_2 x
  have h₄ := adj_mono (pair_line hp h bk) x
  rw [← show V p 2 0 = pair p from funext (v_zero hp),adj_v hp,adj_add,adj_mul,adj_mul,
    Pi.add_apply,adj_v hp,adj_eq,← ReturnCertificate.advance (by decide : 2 ≤ 4)] at h₄
  have h₅ : coeff 2 1 x ≤ (Shell.bound 2 (l1 x):ℝ)/10^12 := by
    rw [recursion (n:=1) (by decide) 0]
    exact (sub_le_self _ (ReturnCertificate.green_pos (by decide : 1 ≤ 4) 0 x)).trans h₂
  have hv : V p 2 1 x ≤ alpha^2*((Shell.bound 2 (l1 x):ℝ)/10^12) +
      2*d j*(L^3*(156504/10^6)) := by
    linarith only [h₄,h₃,mul_le_mul_of_nonneg_left h₅ (sq_nonneg alpha)]
  exact (first_line hp h bk x).trans (add_le_add (mul_le_mul_of_nonneg_left h₁ alpha_nn)
    (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) (by norm_num)) hv
      (v_nn _ _ _ _) (d_nn _)))

def nearTwo (j : Fin 6) := g j 2 - pTwo^2*(1-g j 2)

set_option maxHeartbeats 1700000 in
theorem shell_numbers (j : Fin 6) :
    g j 4 ≤ g j 2 ∧ g j 5 ≤ g j 3 ∧ g j 2 ≤ 1 ∧ 0 ≤ nearTwo j := by
  fin_cases j <;> norm_num [nearTwo,g,Shell.bound,Shell.row,d,Numeric.endpoint,pTwo,width,alpha,L]

end C710.NoBLE.Directed.Spatial.Cut.Strip
