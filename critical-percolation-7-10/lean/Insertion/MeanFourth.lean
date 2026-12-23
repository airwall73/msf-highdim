module

public import Insertion.FourthTail

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Average the fourth convolution over the
twenty displacements before bounding its Fourier coefficient. -/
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

def meanFour (j : Fin 6) : ℝ := ![100000,220477,232147,246054,264577,287731] j / 10^6

def rowZ (j : Fin 6) : ℝ := 20 * Numeric.endpoint j

theorem rowZ_le (h : Zone p j) : z nnSteps p ≤ rowZ j := by
  have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
  simp only [z,hd,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left h.hi (by norm_num)

theorem rowZ_nn (j : Fin 6) : 0 ≤ rowZ j := by
  fin_cases j <;> norm_num [rowZ,Numeric.endpoint,pTwo,width]

theorem four_advance (h : Zone p j) (y : Point) :
    lineN p 4 y ≤ rowZ j ^ 4 * V p 4 4 y := by
  have hv : 0 ≤ V p 4 4 y := v_nn _ _ _ _
  have hz := rowZ_nn j
  rw [lineN]
  split
  · positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ rowZ j ^ 4 * V p 4 4 y),
    ← show convPow (U p) 4 y = ENNReal.ofReal (reduced p 4 y) from congrFun (reduced_eq h.sub _) _]
  have hh := pow_mono (puncture_step p) 4 y
  unfold smeared at hh
  rw [pow_scale,powers_mix,← ENNReal.ofReal_pow z_pos] at hh
  change _ ≤ ENNReal.ofReal (z nnSteps p ^ 4) * Prefixes.V p 4 4 y at hh
  rw [v_eq h.sub] at hh
  rw [ENNReal.ofReal_mul (by positivity)]
  exact hh.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ z_pos (rowZ_le h) 4)) _)

theorem mean_four_num (j : Fin 6) (hj : j ≠ 0) :
    rowZ j ^ 4 * ((alpha*rowFourier j)^4 * (126279/10^6)) ≤ meanFour j := by
  fin_cases j
  · exact False.elim (hj rfl)
  all_goals norm_num [rowZ,rowFourier,Continuation.outer,meanFour,alpha,Numeric.endpoint,pTwo,width]

theorem mean_four (h : Zone p j) (hs : Strong p j) {x : Point} (hx : x ≠ 0) :
    adj (lineN p 4) x ≤ 20 * meanFour j := by
  rcases hs with ⟨rfl,rfl⟩|⟨hj,hf⟩
  · apply (sum_le_sum (s:=univ) fun i _ => start_four_line (x-edge i)).trans
    rw [sum_const,nsmul_eq_mul,dir_count]
    norm_num [meanFour]
  have hc := (c451 hx).trans (by norm_num [Finite.val] : _ ≤ (126279:ℝ)/10^6)
  have he := (Continuation.v_price h.sub hf (by decide : 2*4 < 10) 5 x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc (by positivity)))
  rw [v_eq h.sub] at he
  have hv := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ (alpha*rowFourier j)^4 * (126279/10^6))).mp he
  apply (adj_mono (four_advance h) x).trans
  simp only [adj_mul,adj_v h.sub]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ rowZ j ^ 4)).trans (mean_four_num j hj)) (by norm_num)

end C710.NoBLE.Directed.Spatial.Cut.Strip
