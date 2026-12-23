module

public import C710.Proofs.Susceptibility

@[expose] public section


/-! Use an affine upper bound for the actual deleted triple in the interval test. -/
noncomputable section
namespace C710.Punctured

open MeasureTheory Percolation Coupling Pivotal Deletion Orbit Triangle Numeric StartingPoint Diagrams
open scoped ENNReal

variable {p q : unitInterval} {x y : Point}

/-- R00, line 580. The actual deleted matrix entry in the reciprocal inequality. -/
def actual (r : ℝ) := (cubeEntry (kernel (param r))).toReal

def rate : ℝ := 3 * 20 * (A^4 * walkIntegral nnSteps 4)

/-- R20, lines 624–628. The affine upper bound starts at the actual value. -/
def envelope (r : ℝ) := actual pTwo + rate * (r-pTwo)

theorem env_start : envelope pTwo = actual pTwo := by simp [envelope]

theorem at_start (hd : Decoration) (hr : Resolvent) :
    cubeEntry (kernel start) = ENNReal.ofReal (actual pTwo) := by
  have hs := (triple_bound hd hr).trans_le le_top
  change _ = ENNReal.ofReal (cubeEntry (kernel (param (start:ℝ)))).toReal
  rw [param_val,ENNReal.ofReal_toReal hs.ne]

/-- DELT, lines 597–602 and 624. Integrate from p₂, retaining the
two-step integral and the true deleted initial value. -/
theorem envelope_bound (hd : Decoration) (hr : Resolvent) (hb : Tails.ConnectionBK nnSteps p)
    (hl : start ≤ p) (hp : p < pc nnSteps) (hf : Inversion.FourierCeiling nnSteps p A) :
    cubeEntry (kernel p) ≤ ENNReal.ofReal (envelope p) := by
  have hu : 0 ≤ (p:ℝ)-pTwo := sub_nonneg.mpr hl
  have hw := walk_nonneg
  have hr' : 0 ≤ rate := by unfold rate; positivity
  unfold envelope
  rw [ENNReal.ofReal_add (show 0 ≤ actual pTwo from ENNReal.toReal_nonneg) (mul_nonneg hr' hu),
    ← at_start hd hr]
  apply (triple_change hl hb).trans
  refine add_le_add le_rfl ((mul_le_mul_right (mul_le_mul' le_rfl (at_neighbour hp hf)) 3).trans ?_)
  unfold amount
  rw [show (start:ℝ) = pTwo from rfl]
  rw [← ENNReal.ofReal_mul (show 0 ≤ 20*((p:ℝ)-pTwo) by positivity),
      show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  unfold rate
  exact le_of_eq (by ring)

theorem envelope_deriv (x : ℝ) : HasDerivAt envelope rate x := by
  exact ((((hasDerivAt_id' x).sub_const pTwo).const_mul rate).const_add (actual pTwo)).congr_deriv
    (by simp)

/-- R05 and DELS, lines 582–595. The only remaining differentiation
input concerns χ. It must use the actual deleted triple, before replacement
by the affine majorant. Only the tested interval is used. -/
def SusceptibilityDerivative : Prop :=
  ∀ x ∈ Set.Ioo pTwo (pTwo + width/20), x < (pc nnSteps:ℝ) →
    DifferentiableAt ℝ chi x ∧ 20*(1/(1+x)^2-actual x) ≤ deriv chi x / chi x^2

theorem clip {x : ℝ} (hx : pTwo ≤ x) (hu : x < (pc nnSteps:ℝ)) :
    (param x:ℝ) = x := by
  have hh : x ∈ unitInterval := ⟨le_trans (by norm_num [pTwo]) hx,hu.le.trans (pc nnSteps).property.2⟩
  rw [param,Set.projIcc_of_mem _ hh]

/-- P17, lines 805–808. Supply the actual susceptibility and the
proved upper envelope to the interval argument. This replaces the
derivative premise on the deleted matrix cube by the integrated estimate. -/
theorem interval_data (hc : ChargeEstimate) (hd : Decoration) (hr : Resolvent)
    (hs : SusceptibilityDerivative) (hb : ∀ p, Tails.ConnectionBK nnSteps p) :
    Continuation.Deleted chi envelope := by
  refine ⟨NoSquare.start_below,lower_start hc,?_,?_⟩
  · rw [env_start]
    have h := triple_bound hd hr
    rw [at_start hd hr] at h
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp h
  intro r hrr hpc hf
  let b := min r (54/1000)
  have hbr : b ≤ r := min_le_left _ _
  have hbl : pTwo ≤ b := le_min hrr.1 (by norm_num [pTwo])
  have hbp := hbr.trans_lt hpc
  have hh (x : ℝ) (hx : x ∈ Set.Icc pTwo b) : x < (pc nnSteps:ℝ) := hx.2.trans_lt hbp
  have htest (x : ℝ) (hx : x ∈ Set.Ioo pTwo b) := hs x
    ⟨hx.1,hx.2.trans_le (hbr.trans hrr.2)⟩ (hx.2.trans hbp)
  refine ⟨?_,?_,fun x _ => (envelope_deriv x).continuousAt.continuousWithinAt,
    fun x hx => (htest x hx).1.differentiableWithinAt,
    fun x _ => (envelope_deriv x).differentiableAt.differentiableWithinAt,?_,?_⟩
  · intro x hx
    have hp := hh x hx
    have he := clip hx.1 hp
    have hu := chi_pos (p := param x) (show (param x:ℝ) < (pc nnSteps:ℝ) by rwa [he])
    rwa [he] at hu
  · have he := clip hbl hbp
    have hu := chi_continuous (p := param b) (show (param b:ℝ) < (pc nnSteps:ℝ) by rwa [he])
    rwa [he] at hu
  · intro x hx
    have hp := hh x (Set.Ioo_subset_Icc_self hx)
    have he := clip hx.1.le hp
    have hl : start ≤ param x := (show pTwo ≤ (param x:ℝ) by rw [he]; exact hx.1.le)
    have hu := envelope_bound hd hr (hb (param x)) hl
      (show (param x:ℝ) < (pc nnSteps:ℝ) by rwa [he])
      (hf _ hl (he.le.trans (hx.2.le.trans hbr)))
    rw [he] at hu
    have hn : 0 ≤ envelope x := by
      have ha : 0 ≤ actual pTwo := ENNReal.toReal_nonneg
      have hw := walk_nonneg
      have hxr := sub_nonneg.mpr hx.1.le
      unfold envelope rate
      positivity
    have ht : actual x ≤ envelope x := ENNReal.toReal_le_of_le_ofReal hn hu
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) (by norm_num)) (htest x hx).2
  · intro x _
    rw [(envelope_deriv x).deriv]
    exact le_of_eq (by norm_num [rate,A,alpha])

end C710.Punctured
