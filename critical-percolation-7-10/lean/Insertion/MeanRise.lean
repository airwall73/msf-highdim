module

public import Insertion.MeanClean

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Transport the punctured starting
majorant along each segment, keeping its own Fourier constant. -/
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

theorem clean_increase (h : Zone p j) {n : ℕ} (hn : n+1 ≤ 4) (x : Point) :
    reduced p (n+1) x ≤ cleanPower (n+1) x +
      ((n:ℝ)+1)*(1064/1000)^n * (rise p * V p (2+n) (1+n) x) := by
  have he := (increase_conv (U_mono h.lo) (U_pivot h) n x).trans
    (add_le_add ((pow_mono U_trim _ x).trans_eq (clean_eq hn x)) (mul_le_mul_right (U_mixed p n x) _))
  have hz := pow_le_pow_left₀ z_pos h.degree_p n
  have hv : 0 ≤ V p (2+n) (1+n) x := v_nn p (2+n) (1+n) x
  have hc := clean_nn (n+1) x
  have hr := step_nn h.lo
  rw [reduced_eq h.sub,v_eq h.sub] at he
  have hb : (0:ℝ) ≤ (1064/1000)^n := by positivity
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ cleanPower (n+1) x +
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


def stepFee (j : Fin 6) (n : ℕ) (b : ℝ) :=
  ((n:ℝ)+1)*zMax^n * (d j*((alpha*rowFourier j)^(2+n)*b))

theorem row_cost (h : Zone p j) (hs : Strong p j) {n l : ℕ} {x : Point} {b : ℝ} (hn : n ≤ 4)
    (hb : 0 ≤ b) (hc : Orbit.cost n l x ≤ b) :
    rise p * V p n l x ≤ d j * ((alpha*rowFourier j)^n*b) := by
  have hw : 0 ≤ alpha * rowFourier j := by
    fin_cases j <;> norm_num [alpha,rowFourier,Continuation.outer]
  rcases hs with ⟨_,rfl⟩|⟨_,hf⟩
  · rw [show rise StartingPoint.start = 0 by simp [rise,StartingPoint.start],zero_mul]
    exact mul_nonneg (d_nn _) (mul_nonneg (pow_nonneg hw _) hb)
  have he := (Continuation.v_price h.sub hf (by omega : 2*n < 10) l x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc (pow_nonneg hw _)))
  rw [v_eq h.sub] at he
  exact mul_le_mul h.rise_le ((ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (pow_nonneg hw _) hb)).mp he) (v_nn _ _ _ _) (d_nn _)

theorem rolled (h : Zone p j) (hs : Strong p j) {n : ℕ} (hn : 2+n ≤ 4) {x : Point}
    {b : ℝ} (hb : 0 ≤ b) (hc : Orbit.cost (2+n) (1+n+1) x ≤ b) :
    adj (lineN p (n+1)) x ≤ adj (washed (n+1)) x + 20*stepFee j n b := by
  have ht (y) : lineN p (n+1) y ≤ washed (n+1) y +
      ((n:ℝ)+1)*(1064/1000)^n * (rise p * V p (2+n) (1+n) y) := by
    by_cases he : y = 0
    · simp only [lineN,he,washed,ite_true,zero_add]
      exact mul_nonneg (by positivity) (mul_nonneg (step_nn h.lo) (v_nn _ _ _ _))
    rw [lineN,ite_eq_right he,washed,ite_eq_right he]
    exact clean_increase h (by omega) y
  have hu := adj_mono ht x
  have hv := row_cost h hs hn hb hc
  simp only [adj,sum_add_distrib,← mul_sum] at hu
  rw [← adj,← adj,← adj,adj_v h.sub] at hu
  apply hu.trans
  apply add_le_add le_rfl
  unfold stepFee zMax
  linarith only [mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ ((n:ℝ)+1)*(1064/1000)^n)]

end C710.NoBLE.Directed.Spatial.Cut.Strip
