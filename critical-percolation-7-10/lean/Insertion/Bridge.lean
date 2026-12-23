module

public import Insertion.Law
public import MSF10.PivotalIdentity

@[expose] public section


/-! Transfer the proved rejection bound and derivative inequality to C710.
The estimates below refer to the actual susceptibility and deleted matrix. -/

noncomputable section
namespace C710.Transfer

open MeasureTheory Filter Coupling Orbit Numeric Triangle StartingPoint Punctured
open MSF10.Subcritical (branching polygonBudget)
open scoped ENNReal Topology

/-- B22, lines 1018–1038. This bound includes the four short corrections. -/
theorem budget_lt : polygonBudget 10 pStar < budgetCeiling := by
  have h := MSF10.subcrit08_proved.2.2.2
  rw [show (10087186 / 10^9 : ℝ) = budgetCeiling by norm_num [budgetCeiling]] at h
  exact h

/-- B11, lines 986–992. The exploration and the polygon charge proof
supply the total rejection bound, including substitution of an upper budget. -/
theorem rejection (b : ℝ) (hb : polygonBudget 10 pStar ≤ b) :
    20*pStar - b ≤ rejectionCoeff b * (chi pStar - 1) := by
  have hp : earlier < pc nnSteps := (show earlier < start by
    change pStar < pTwo
    norm_num [pStar, pTwo]).trans NoSquare.start_below
  have hs : Summable (MSF10.tau (earlier : ℝ)) := by
    exact (Bootstrap.nn_sum hp).congr fun x => (tau_eq earlier x).symm
  have h := (MSF10.subcrit07_proved earlier earlier.property hs MSF10.subcrit08_proved.1 b hb).1
  rw [chi_eq earlier, show 2 * (MSF10.dd : ℝ) = 20 by norm_num,
    show branching MSF10.dd = 19 by norm_num [branching]] at h
  exact h

/-- N10, line 554, via B11 and B22 with the very same polygon budget. -/
theorem start_lower : 15359/100 < chi pTwo := by
  have h := susceptibility_gt rejection budget_lt
  have hs := NoSquare.start_below
  have he : earlier < start := by change pStar < pTwo; norm_num [pStar, pTwo]
  change 15359/100 < chi (start : ℝ)
  refine h.trans_le ?_
  change chi (earlier : ℝ) ≤ _
  rw [chi,chi,param_val,param_val]
  exact (Bootstrap.nn_sum (he.trans hs)).tsum_le_tsum (Coupling.tau_mono _ he.le)
    (Bootstrap.nn_sum hs)

theorem power_one (A : MSF10.LatticeMatrix) : MSF10.matrixPow A 1 = A := by
  funext x y
  simp [MSF10.matrixPow, MSF10.matrixMul, MSF10.matrixId, ite_mul]

/-- R00, line 580. The inner sums are finite by comparison with χ.
Only then do we convert their values to real numbers. -/
theorem cube_eq (p : unitInterval) (hp : p < pc nnSteps) :
    MSF10.deletedTriangle 0 neighbour p = actual p := by
  have hk (x y : Point) : kernel p x y ≤ 1 := by
    unfold kernel Deletion.prob
    exact prob_le_one
  have hf (x y : Point) : kernel p x y ≠ ⊤ := ((hk x y).trans_lt ENNReal.one_lt_top).ne
  have hin (y : Point) : (∑' x, kernel p 0 x * kernel p x y) ≠ ⊤ := by
    have hle : (∑' x, kernel p 0 x * kernel p x y) ≤ susceptibility p := by
      refine ENNReal.tsum_le_tsum fun x => (mul_le_of_le_one_right' (hk x y)).trans ?_
      simpa only [sub_zero] using enlarge (le_refl p) 0 x
    rw [susceptibility_eq hp] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  rw [actual,param_val,cubeEntry,ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top (hin y) (hf y neighbour)),
    MSF10.deletedTriangle, MSF10.matrixPow, MSF10.matrixPow, power_one]
  unfold MSF10.matrixMul
  refine tsum_congr fun y => ?_
  rw [ENNReal.toReal_mul, deleted_eq,
    ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (hf 0 x) (hf x y))]
  congr 1
  exact tsum_congr fun x => by rw [deleted_eq, deleted_eq, ENNReal.toReal_mul]

/-- R05 and DELS, lines 582–595. The derivative uses the true deleted
cube, before any replacement by the affine envelope. -/
theorem derivative_subcritical {x : ℝ} (hx0 : 0 < x) (hpc : x < (pc nnSteps : ℝ)) :
    DifferentiableAt ℝ chi x ∧ 20*(1/(1+x)^2-actual x) ≤ deriv chi x / chi x^2 := by
  have hx1 : x < 1 := hpc.trans_le (pc nnSteps).property.2
  have ha : MSF.Highdim.spreadAdj 1 (0 : Point) neighbour := by
    rw [adj, graph_adj nn.nonzero nn.symmetric, sub_zero]
    exact unit_mem 0
  have h := MSF10.claim07_proved _ _ ha x ⟨hx0,hpc.trans_le pc_le⟩
  have he : MSF10.chi =ᶠ[𝓝 x] chi := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
    exact chi_eq ⟨y,hy.1.le,hy.2.le⟩
  have hc : MSF10.deletedTriangle 0 neighbour x = actual x :=
    cube_eq ⟨x,hx0.le,hx1.le⟩ hpc
  rw [he.differentiableAt_iff, he.deriv_eq, he.eq_of_nhds, hc, inv_pow, ← one_div] at h
  exact h

/-- R05 and DELS restricted to the test interval in lines 624–633. -/
theorem derivative : SusceptibilityDerivative := by
  intro x hx hpc
  exact derivative_subcritical ((show 0 < pTwo by norm_num [pTwo]).trans hx.1) hpc

end C710.Transfer
