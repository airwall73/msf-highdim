module

public import C710.Proofs.PuncturedBound
public import C710.Proofs.SquareStart

@[expose] public section


/-! Punctured walks and the deleted triple at the bootstrap start. -/
noncomputable section
namespace C710.Punctured

open Orbit Numeric Triangle StartingPoint
open scoped ENNReal

abbrev missing : Sym2 Point := s(0,neighbour)

/-- R00, lines 580–582. The two endpoints are 0 and the first unit vector. -/
def kernel (p : unitInterval) := Deletion.prob nnSteps p {missing}

/-- R00, line 580. A matrix cube, without translation invariance. -/
def cubeEntry (K : Point → Point → ℝ≥0∞) :=
  ∑' x, ∑' y, K 0 x * K x y * K y neighbour

/-- R10, lines 615–616. Count nonbacktracking walks on the punctured
graph, storing the previous site only after taking the first step. -/
def paths : ℕ → Option Point → Point → Point → ℝ≥0∞
  | 0, _, x, y => if x = y then 1 else 0
  | n+1, prev, x, y => ∑ z ∈ NoSquare.steps,
      if some (x+z) = prev ∨ s(x,x+z) = missing then 0 else paths n (some x) (x+z) y

def walk (x y : Point) := ∑' n : ℕ, ENNReal.ofReal q ^ n * paths n none x y

/-- R10, lines 609–616. The square insertion avoiding the missing bond
has to supply the entrywise comparison. -/
def Decoration : Prop :=
  ∀ x y, kernel start x y ≤ ENNReal.ofReal decorationLoss * walk x y

/-- R14–R16, lines 639–644. The rank-two resolvent calculation on the
actual punctured graph is outstanding. The scalar evaluation is verified. -/
def Resolvent : Prop := cubeEntry walk = ENNReal.ofReal entry

/-- R10, lines 615–616. Multiply the three comparisons before summing.
The nonnegative series need no advance convergence assumption. -/
theorem comparison (h : Decoration) :
    cubeEntry (kernel start) ≤ ENNReal.ofReal decorationLoss ^ 3 * cubeEntry walk := by
  unfold cubeEntry
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  apply (mul_le_mul' (mul_le_mul' (h 0 x) (h x y)) (h y neighbour)).trans_eq
  ring

/-- R18, lines 617–622. The actual deleted matrix entry is below 0.063
given the entrywise decoration and the punctured resolvent identity. -/
theorem triple_bound (hd : Decoration) (hr : Resolvent) :
    cubeEntry (kernel start) < ENNReal.ofReal (63/1000) := by
  have ha : 0 ≤ decorationLoss := by
    norm_num [decorationLoss,lossRatio_endpoints,lossRatio_others]
  apply lt_of_le_of_lt (comparison hd)
  rw [show cubeEntry walk = _ from hr,← ENNReal.ofReal_pow ha,
    ← ENNReal.ofReal_mul (pow_nonneg ha 3)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr corrected_lt

end C710.Punctured
