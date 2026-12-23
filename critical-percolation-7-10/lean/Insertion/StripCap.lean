module

public import Insertion.StripShell
public import Insertion.StripShortcut

@[expose] public section


/-! M13, lines 1556 and 1091–1155. Apply the four shell bounds
and the long-path bootstrap column with nonnegative coefficients. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def weightCap : Fin 6 → ℝ :=
  ![Continuation.initial 0,Continuation.limits 0 0,Continuation.limits 1 0,
    Continuation.limits 2 0,Continuation.limits 3 0,Continuation.limits 4 0]

theorem weightCap_nn (j : Fin 6) : 0 ≤ weightCap j := by
  fin_cases j <;> norm_num [weightCap,Continuation.initial,Continuation.limits]

def atFour (j : Fin 6) := g j 4 * 593600 + (g j 2-g j 4)*47200
def atFive (j : Fin 6) := g j 5 * 14174420 + (g j 3-g j 5)*2972340

def weightedCap (j : Fin 6) : ℝ :=
  let z := Numeric.endpoint j
  z^2*(nearTwo j * 800) + z^3*(g j 3 * 23220) + z^4*atFour j +
    z^5*atFive j + z^6*(20^6*weightCap j)

theorem tip_le (h : StartingPoint.start ≤ p) {x : Point} (hx : T p x ≤ g j 2) :
    tip p x ≤ nearTwo j := by
  have hl : pTwo ≤ (p:ℝ) := h
  exact sub_le_sub hx (mul_le_mul (pow_le_pow_left₀ (by norm_num [pTwo]) hl 2)
    (sub_le_sub le_rfl hx) (sub_nonneg.mpr (shell_numbers j).2.2.1) (sq_nonneg _))

theorem major_term {a b : ℝ} (ha : a ≤ b) (hb : 0 ≤ b) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (n : ℕ) : (p:ℝ)^n*a ≤ Numeric.endpoint j^n*b :=
  (mul_le_mul_of_nonneg_left ha (pow_nonneg p.property.1 n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.property.1 hu n) hb)

set_option maxHeartbeats 3300000 in
theorem weighted_numbers (j : Fin 6) :
    weightedCap j ≤ 2*(Finite.lowZero j 2-nearPrice j) := by
  fin_cases j <;> norm_num [weightedCap,atFour,atFive,weightCap,
    Continuation.initial,Continuation.limits,nearTwo,g,d,L,alpha,Shell.bound,Shell.row,
    Numeric.endpoint,pTwo,width,Finite.lowZero,Finite.diagramBudget,Finite.values,
    Finite.units,Finite.scale,nearPrice]
end C710.NoBLE.Directed.Spatial.Cut.Strip
