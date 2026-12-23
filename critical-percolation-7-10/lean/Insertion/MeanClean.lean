module

public import Insertion.MeanAtom

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The two off-origin binomial corrections. -/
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

def bare (n : ℕ) (x : Point) := if x = 0 then 0 else refPower n x
def washed (n : ℕ) (x : Point) := if x = 0 then 0 else cleanPower n x

theorem return_nn : 0 ≤ returnPart := ref_pos (by decide) _

theorem first_clean : washed 1 = bare 1 := by
  funext x
  by_cases he : x = 0
  · simp [he,washed,bare]
  have ha := ref_eq (by decide : 1 ≤ 4) x
  rw [Spread.pow_one] at ha
  rw [washed,bare,ite_eq_right he,ite_eq_right he,cleanPower,Spread.pow_one,
    trimmed,ite_eq_right he,ha,ENNReal.toReal_ofReal (ref_pos (by decide) _)]

theorem second_clean (x : Point) :
    washed 2 x + 2*returnPart*washed 1 x = bare 2 x := by
  by_cases he : x = 0
  · simp [he,washed,bare]
  simp only [washed,bare,ite_eq_right he]
  have h₁ := clean_nn 1 x
  have h₂ := clean_nn 2 x
  have hr := return_nn
  have ht := ref_eq (by decide : 2 ≤ 4) x
  rw [ref_split,pow_add_two,Spread.atom,ite_eq_right he,mul_zero,add_zero,
    clean_eq (by decide : 2 ≤ 4),clean_eq (by decide : 1 ≤ 4)] at ht
  apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (ref_pos (by decide) _)).mp
  rw [ENNReal.ofReal_add h₂ (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact ht

theorem third_clean (x : Point) :
    washed 3 x + 3*returnPart*washed 2 x + 3*returnPart^2*washed 1 x = bare 3 x := by
  by_cases he : x = 0
  · simp [he,washed,bare]
  simp only [washed,bare,ite_eq_right he]
  have h₁ := clean_nn 1 x
  have h₂ := clean_nn 2 x
  have h₃ := clean_nn 3 x
  have hr := return_nn
  have ht := ref_eq (by decide : 3 ≤ 4) x
  rw [ref_split,pow_add_three,Spread.atom,ite_eq_right he,mul_zero,add_zero,
    clean_eq (by decide : 3 ≤ 4),clean_eq (by decide : 2 ≤ 4),
    clean_eq (by decide : 1 ≤ 4)] at ht
  apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (ref_pos (by decide) _)).mp
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add h₃ (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.ofReal_pow hr]
  norm_num only [ENNReal.ofReal_ofNat]
  exact ht

end C710.NoBLE.Directed.Spatial.Cut.Strip
