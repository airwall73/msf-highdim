import MSF10.ClassicalTriangle
import MSF10.CriticalPassage

/-! The increment of `claim:classical-BT`: differentiating the cube of the two-point
function in the percolation parameter.

The manuscript integrates `∂_p τ_p^{*3} ≤ 60 D * τ_p^{*4}` from `p₂` to `p_c`. This module
records the pointwise derivative bound, which is the analytic core of that integration; the
passage to `p_c` itself is not yet formalized. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

open private V_deriv_le V_zero_left V_succ_left V_nonneg controlled_V controlled_tau
  hasDerivAt_conv_controlled from MSF10.Continuation
open private conv_comm conv_delta_left from MSF10.OdeBlock
open private greenIntegral_origin green_nonneg from MSF10.Continuation
open private tau_nonneg from MSF10.Subcritical
open private approachCritical approachCritical_mem from MSF10.Summability

/-- [PROVED] The cube of the two-point function is the third convolution power with the
zero-step kernel. -/
theorem V_three_zero (p : ℝ) : V p 3 0 = cpow (tau p) 3 := by
  funext x
  have h : V p 3 0 x = conv (cpow (tau p) 3) (Jpow 0) x := rfl
  rw [h, conv_comm]
  exact congrFun (conv_delta_left (cpow (tau p) 3)) x

/-- [PROVED] The cube of the two-point function is differentiable in the parameter. -/
theorem V_three_differentiableAt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) pc) {p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) r) (n l : ℕ) (x : Site dd) :
    DifferentiableAt ℝ (fun s => V s n l x) p := by
  induction n with
  | zero =>
    have hc : (fun s => V s 0 l x) = fun _ => Jpow l x := by
      funext s
      rw [V_zero_left]
    rw [hc]
    exact differentiableAt_const (Jpow l x)
  | succ n ih =>
    have hd := hasDerivAt_conv_controlled (controlled_V hr n l) (controlled_tau hr) hp x
    have he : (fun s => conv (V s n l) (tau s) x) =ᶠ[𝓝 p] (fun s => V s (n + 1) l x) := by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with s hs
      exact congrFun (V_succ_left ⟨hs.1.le, hs.2.trans hr.2⟩ n l).symm x
    exact (hd.congr_of_eventuallyEq he.symm).differentiableAt

/-- [PROVED] The integrated Russo bound at the level of the cube: for every subcritical
parameter the derivative of `s ↦ τ_s^{*3}(x)` is at most `60 A⁴ I₄(0)`. -/
theorem V_three_deriv_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) pc) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) r)
    (hp2 : pTwo ≤ p)
    (hIR : ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) (x : Site dd) :
    deriv (fun s => V s 3 0 x) p ≤ 60 * (((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
  have h1 : deriv (fun s => V s 3 0 x) p ≤ (20 * (3 : ℕ)) * V p 4 1 x :=
    V_deriv_le hp hr 3 0 x
  have hpIco : p ∈ Ico pTwo pc := ⟨hp2, hp.2.trans hr.2⟩
  have h2 : V p 4 1 x ≤ ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 :=
    V_four_one_le hpIco hIR x
  have h3 : (0 : ℝ) ≤ V p 4 1 x := V_nonneg p 4 1 x
  have h60 : (20 * (3 : ℕ) : ℝ) = 60 := by norm_num
  rw [h60] at h1
  nlinarith only [h1, h2, h3]

/-- [PROVED] The cube grows at most linearly between `pTwo` and any subcritical parameter:
this is the integration of the Russo derivative bound. -/
theorem cpow_three_increment {q : ℝ} (hq : q ∈ Ioo pTwo pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (x : Site dd) :
    cpow (tau q) 3 x ≤ cpow (tau pTwo) 3 x +
      60 * (q - pTwo) * (((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
  set M : ℝ := 60 * (((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0) with hM
  obtain ⟨r, hqr, hrpc⟩ := exists_between hq.2
  have hp0 : (0 : ℝ) < pTwo := by norm_num [pTwo]
  have hr : r ∈ Ioo (0 : ℝ) pc := ⟨hp0.trans (hq.1.trans hqr), hrpc⟩
  have hdiff : ∀ s ∈ Icc (pTwo : ℝ) q, DifferentiableAt ℝ (fun t => V t 3 0 x) s := by
    intro s hs
    exact V_three_differentiableAt hr ⟨hp0.trans_le hs.1, lt_of_le_of_lt hs.2 hqr⟩ 3 0 x
  have hderiv : ∀ s ∈ interior (Icc (pTwo : ℝ) q),
      (0 : ℝ) ≤ deriv (fun t => M * t - V t 3 0 x) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs0 : (0 : ℝ) < s := hp0.trans hs.1
    have hsr : s < r := lt_trans hs.2 hqr
    have hdv : DifferentiableAt ℝ (fun t => V t 3 0 x) s :=
      V_three_differentiableAt hr ⟨hs0, hsr⟩ 3 0 x
    have hd : deriv (fun t => M * t - V t 3 0 x) s = M - deriv (fun t => V t 3 0 x) s := by
      have h1 : HasDerivAt (fun t : ℝ => M * t) M s := by
        simpa using (hasDerivAt_id s).const_mul M
      exact (h1.sub hdv.hasDerivAt).deriv
    rw [hd]
    have hb : deriv (fun t => V t 3 0 x) s ≤ M := by
      have hlb := V_three_deriv_le hr ⟨hs0, hsr⟩ hs.1.le
        (hIR s ⟨hs.1.le, hs.2.trans hq.2⟩) x
      rw [hM]
      exact hlb
    linarith only [hb]
  have hcont : ContinuousOn (fun t => M * t - V t 3 0 x) (Icc (pTwo : ℝ) q) := by
    intro s hs
    exact ((differentiableAt_id.const_mul M).sub (hdiff s hs)).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ (fun t => M * t - V t 3 0 x) (interior (Icc (pTwo : ℝ) q)) := by
    intro s hs
    exact ((differentiableAt_id.const_mul M).sub
      (hdiff s (interior_subset hs))).differentiableWithinAt
  have hmono : MonotoneOn (fun t => M * t - V t 3 0 x) (Icc (pTwo : ℝ) q) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiffOn hderiv
  have hle := hmono (left_mem_Icc.mpr hq.1.le) (right_mem_Icc.mpr hq.1.le) hq.1.le
  change M * pTwo - V pTwo 3 0 x ≤ M * q - V q 3 0 x at hle
  have hVq : V q 3 0 x = cpow (tau q) 3 x := by rw [V_three_zero]
  have hV2 : V pTwo 3 0 x = cpow (tau pTwo) 3 x := by rw [V_three_zero]
  rw [hVq, hV2] at hle
  rw [hM] at hle
  nlinarith only [hle]
/-- [PROVED] The increment at criticality. -/
theorem cpow_three_critical_increment (hpc : pTwo < pc)
    (hIR : ∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
      |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k)
    (hdelta : 20 * (pc - pTwo) ≤ 787 / 100000) (x : Site dd) :
    cpow (tau pc) 3 x ≤ cpow (tau pTwo) 3 x +
      3 * (787 / 100000) * (((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
  have hI4 : (0 : ℝ) ≤ ((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0 := by
    have h1 : (0 : ℝ) ≤ greenIntegral 4 0 0 := by
      rw [greenIntegral_origin (n := 4) (by norm_num) (t := 0)]
      exact integral_nonneg fun k => by
        rw [pow_zero, mul_one]
        exact pow_nonneg (green_nonneg k) 4
    positivity
  have hterm : (0 : ℝ) ≤ 3 * (787 / 100000) *
      (((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0) := by
    have h1 : (0 : ℝ) ≤ (787 / 100000 : ℝ) := by norm_num
    exact mul_nonneg (mul_nonneg (by norm_num) h1) hI4
  have hcp0 : (0 : ℝ) ≤ cpow (tau pTwo) 3 x :=
    cpow_nonneg_of_nonneg (tau_nonneg pTwo) 3 x
  refine cpow_tau_critical_le hpc ?_ x (fun i => ?_)
  · linarith only [hcp0, hterm]
  · rcases Nat.eq_zero_or_pos i with h0 | hi
    · subst h0
      have hz : approachCritical pTwo 0 = pTwo := by
        simp only [approachCritical, pow_zero, mul_one, sub_sub_cancel]
      rw [hz]
      linarith only [hterm]
    · have hmem := approachCritical_mem hpc i
      have hq : approachCritical pTwo i ∈ Ioo pTwo pc :=
        ⟨approachCritical_gt hpc hi.ne', hmem.2⟩
      have h1 := cpow_three_increment hq hIR x
      have hqle : approachCritical pTwo i - pTwo ≤ pc - pTwo := by
        have := hmem.2.le
        linarith only [this]
      have hmul : 60 * (approachCritical pTwo i - pTwo) ≤ 3 * (787 / 100000) := by
        nlinarith only [hqle, hdelta]
      have hstep : 60 * (approachCritical pTwo i - pTwo) *
            (((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0) ≤
          3 * (787 / 100000) * (((5 : ℝ) / 4 * alpha) ^ 4 * greenIntegral 4 0 0) :=
        mul_le_mul_of_nonneg_right hmul hI4
      linarith only [h1, hstep]

end MSF10