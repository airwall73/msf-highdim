module

public import Insertion.MeanFourth

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The starting majorant is positive at
the origin. Delete this atom before forming any products. -/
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

def refPower (n : ℕ) (x : Point) := alpha ^ n * coeff n n x
def returnPart := refPower 1 0
def refLine : PositiveKernel 10 := fun x => ENNReal.ofReal alpha * conv Triangle.J walkGreen x
def trimmed : PositiveKernel 10 := fun x => if x = 0 then 0 else refLine x
def cleanPower (n : ℕ) (x : Point) := (convPow trimmed n x).toReal

theorem ref_pos {n : ℕ} (hn : n ≤ 4) (x : Point) : 0 ≤ refPower n x :=
  mul_nonneg (pow_nonneg alpha_nn _) (ReturnCertificate.green_pos hn _ _)

theorem ref_eq {n : ℕ} (hn : n ≤ 4) (x : Point) :
    convPow refLine n x = ENNReal.ofReal (refPower n x) := by
  unfold refLine
  rw [pow_scale,powers_mix,steps_green hn,refPower,
    ENNReal.ofReal_mul (pow_nonneg alpha_nn _),ENNReal.ofReal_pow alpha_nn]

theorem trim_le : trimmed ≤ refLine := by
  intro x
  rw [trimmed]
  split
  · exact zero_le
  exact le_rfl

theorem U_trim : U StartingPoint.start ≤ trimmed := by
  intro x
  by_cases he : x = 0
  · simp [trimmed,U,he,puncture]
  rw [trimmed,ite_eq_right he]
  exact U_start x

theorem clean_eq {n : ℕ} (hn : n ≤ 4) (x : Point) :
    convPow trimmed n x = ENNReal.ofReal (cleanPower n x) := by
  apply Eq.symm
  apply ENNReal.ofReal_toReal
  exact ne_of_lt ((pow_mono trim_le n x).trans_lt ((ref_eq hn x).trans_lt ENNReal.ofReal_lt_top))

theorem clean_le {n : ℕ} (hn : n ≤ 4) (x : Point) : cleanPower n x ≤ refPower n x := by
  rw [← ENNReal.ofReal_le_ofReal_iff (ref_pos hn x),← clean_eq hn,← ref_eq hn]
  exact pow_mono trim_le n x

theorem clean_nn (n : ℕ) (x : Point) : 0 ≤ cleanPower n x := ENNReal.toReal_nonneg

theorem ref_split :
    refLine = trimmed + (fun x => ENNReal.ofReal returnPart * Spread.atom 10 x) := by
  have he := ref_eq (by decide : 1 ≤ 4) 0
  rw [Spread.pow_one] at he
  funext x
  by_cases hx : x = 0 <;> simp [trimmed,Spread.atom,hx,returnPart,he]

theorem pow_add_two (F : PositiveKernel 10) (c : ℝ≥0∞) (x : Point) :
    convPow (F + (fun y => c * Spread.atom 10 y)) 2 x =
      convPow F 2 x + 2*c*convPow F 1 x + c^2*Spread.atom 10 x := by
  rw [Spread.pow_two,Spread.conv_add,conv_comm _ F,Spread.conv_add,
    conv_comm _ (fun y => c * Spread.atom 10 y),conv_scale,Spread.conv_atom,
    conv_comm (F + _) (fun y => c * Spread.atom 10 y),conv_scale,Spread.conv_atom,
    Spread.pow_two,Spread.pow_one]
  simp only [Pi.add_apply]
  ring

theorem pow_add_three (F : PositiveKernel 10) (c : ℝ≥0∞) (x : Point) :
    convPow (F + (fun y => c * Spread.atom 10 y)) 3 x =
      convPow F 3 x + 3*c*convPow F 2 x + 3*c^2*convPow F 1 x + c^3*Spread.atom 10 x := by
  let a := fun y => c * Spread.atom 10 y
  have he : convPow (F + a) 2 = convPow F 2 + (fun y => 2*c*convPow F 1 y) +
      (fun y => c^2*Spread.atom 10 y) := funext (pow_add_two F c)
  change conv (convPow (F+a) 2) (F+a) x = _
  rw [Spread.conv_add,conv_comm _ F,conv_comm _ a,he]
  unfold a
  rw [conv_scale,Spread.conv_atom,Spread.conv_add,Spread.conv_add,
    conv_comm F (fun y => 2*c*convPow F 1 y),conv_scale,
    conv_comm F (fun y => c^2*Spread.atom 10 y),conv_scale,Spread.conv_atom,conv_comm F (convPow F 2)]
  rw [show convPow F 3 = conv (convPow F 2) F from rfl]
  simp only [Pi.add_apply,Spread.pow_two,Spread.pow_one]
  ring

end C710.NoBLE.Directed.Spatial.Cut.Strip
