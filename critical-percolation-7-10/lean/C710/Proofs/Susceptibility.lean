module

public import C710.Proofs.DeletedTriple
public import C710.Proofs.Charges

@[expose] public section


/-! The actual susceptibility in the reciprocal interval test. -/
noncomputable section
namespace C710.Punctured

open MeasureTheory Percolation Coupling Pivotal Deletion Orbit Triangle Numeric StartingPoint Diagrams
open scoped ENNReal

variable {p q : unitInterval} {x y : Point}

open Bootstrap

def param := Set.projIcc (0:ℝ) 1 zero_le_one

theorem param_val (p : unitInterval) : param (p:ℝ) = p := Set.projIcc_val zero_le_one p

def chi (r : ℝ) := ∑' x, tau nnSteps (param r) x

theorem susceptibility_eq (hp : p < pc nnSteps) :
    susceptibility p = ENNReal.ofReal (chi p) := by
  rw [chi,param_val,ENNReal.ofReal_tsum_of_nonneg
    (fun x => show 0 ≤ tau nnSteps p x from measureReal_nonneg) (nn_sum hp)]
  rfl

theorem chi_pos (hp : p < pc nnSteps) : 0 < chi p := by
  rw [chi,param_val]
  have h0 : connection (0 : Point) 0 = Set.univ :=
    Set.eq_univ_of_forall fun _ => SimpleGraph.Reachable.refl _
  apply lt_of_lt_of_le _ ((nn_sum hp).le_tsum 0 fun _ _ => measureReal_nonneg)
  simp [tau,h0]

/-- R05, line 595. Susceptibility is continuous on a compact subcritical
interval by the endpoint domination, including at both endpoints. -/
theorem chi_continuous (hp : p < pc nnSteps) :
    ContinuousOn chi (Set.Icc pTwo (p:ℝ)) := by
  have hm (r) (hr : r ∈ Set.Icc pTwo (p:ℝ)) : param r ≤ p := by
    rw [← param_val p]
    exact Set.monotone_projIcc zero_le_one hr.2
  apply continuousOn_tsum (u := tau nnSteps p) _ (nn_sum hp)
  · intro x r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tau nnSteps (param r) x from measureReal_nonneg)]
    exact Coupling.tau_mono _ (hm r hr) x
  intro x r hr
  exact ((tau_continuous nn (lt_of_le_of_lt (hm r hr) hp) x).comp
    (show ContinuousAt param r from continuous_projIcc.continuousAt)).continuousWithinAt

/-- B05, B06, CHARGE and B22, lines 938–992 and 1038. The exploration
and the charge allocation have to refer to the susceptibility at p_*.
The budget used in the allocation must meet the strict certificate. -/
def ChargeEstimate : Prop :=
  ∃ (a o r : ℕ → ℝ) (B : ℝ), Charges.Exploration pStar (susceptibility earlier).toReal a o r ∧
    Nonempty (Charges.Allocation a r B) ∧ B < budgetCeiling

/-- N10, line 554. With B04 proved, the exploration bound at p_*
passes to p₂ by coupling and finite susceptibility. -/
theorem lower_start (hc : ChargeEstimate) : 15359/100 < chi pTwo := by
  obtain ⟨a,o,r,B,hh,⟨ha⟩,hb⟩ := hc
  have he := susceptibility_eq NoSquare.start_below
  have hf : susceptibility start ≠ ⊤ := by rw [he]; exact ENNReal.ofReal_ne_top
  obtain ⟨_,_,hl,hu⟩ := start_bounds NoSquare.start_below hf
    (Charges.susceptibility_bound hh ha) hb
  rw [he,ENNReal.toReal_ofReal (chi_pos NoSquare.start_below).le] at hu
  exact hl.trans_le hu

end C710.Punctured
