module

public import Insertion.MarkedTransform

@[expose] public section


/-! N24, lines 713–726. Bound all four terms in the Laplacian of u²j. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol MeasureTheory Inversion

namespace Twice

variable {u w : Twice} {k : Wave} {D U J T : ℝ}

theorem square_first (hd : u.First k D) (hu : ‖u.val k‖ ≤ U)
    (_hd0 : 0 ≤ D) : (u.mul u).First k (2*U*D) := by
  intro i
  have h := mul_le_mul hu (hd i) (norm_nonneg _) ((norm_nonneg _).trans hu)
  have h' := norm_add_le (u.d k i * u.val k) (u.val k * u.d k i)
  rw [mul_comm (u.d k i),norm_mul] at h'
  change ‖u.d k i * u.val k + u.val k * u.d k i‖ ≤ _
  rw [mul_comm (u.d k i)]
  exact (h'.trans (add_le_add h h)).trans_eq (by ring)

theorem square_lap (hd : u.First k D) (hu : ‖u.val k‖ ≤ U)
    (ht : ‖u.trace k‖ ≤ T) (hd0 : 0 ≤ D) :
    ‖(u.mul u).trace k‖ ≤ 2*T*U + 2/5*D*D*(1-stepSymbol nnSteps k) := by
  rw [trace_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (cross hd0 hd0 hd hd))
  rw [norm_mul,norm_mul,mul_comm ‖u.val k‖]
  have h := mul_le_mul ht hu (norm_nonneg _) ((norm_nonneg _).trans ht)
  exact (add_le_add h h).trans_eq (by ring)

theorem marked (hd : u.First k D) (hu : ‖u.val k‖ ≤ U) (ht : ‖u.trace k‖ ≤ T)
    (hd0 : 0 ≤ D) (hw : w.First k 1) (hv : ‖w.val k‖ = J) (hl : ‖w.trace k‖ = J) :
    ‖((u.mul u).mul w).trace k‖ ≤ 2*T*U*J + U^2*J +
      2/5*D^2*(1-stepSymbol nnSteps k)*J + 4/5*U*D*(1-stepSymbol nnSteps k) := by
  have hu0 := (norm_nonneg _).trans hu
  have h1 := mul_le_mul_of_nonneg_right (square_lap hd hu ht hd0) (norm_nonneg (w.val k))
  have h2 : ‖(u.mul u).val k‖ ≤ U^2 := by
    change ‖u.val k * u.val k‖ ≤ _
    rw [norm_mul,← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) hu _
  have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (w.trace k))
  have h4 := cross (by positivity) (by norm_num) (square_first hd hu hd0) hw
  rw [trace_mul]
  rw [← norm_mul] at h1 h3
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h3)) h4).trans_eq ?_)
  rw [hv,hl]
  ring

end Twice

variable {p : unitInterval} {j : Fin 5}
open NoBLE.Finite (val)

def price (j : Fin 5) (k : Wave) :=
  let U := gamma j * green k
  let J := |stepSymbol nnSteps k|
  let D := gradPrice j k
  2*lapPrice j k*U*J + U^2*J + 2/5*D^2*(1-stepSymbol nnSteps k)*J +
    4/5*U*D*(1-stepSymbol nnSteps k)

theorem marked_lap (hp : p < pc nnSteps) (hf : F2 p ≤ outer j)
    (k : Wave) (hb : k ∈ torusBox 10) (hk0 : k ≠ 0)
    (hd : (Twice.transform (tau_finite hp)).First k (gradPrice j k))
    (ht : ‖lap (tau nnSteps p) k‖ ≤ lapPrice j k) :
    |(fourier (weighted (line p)) k).re| ≤ price j k := by
  let u := Twice.transform (tau_finite hp)
  let w := Twice.transform walk_finite
  have he : ‖u.val k‖ ≤ gamma j * green k := by
    change ‖fourier (tau nnSteps p) k‖ ≤ _
    rw [← real_tau nn p k,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Lace.positive_fourier nn (Bootstrap.nn_sum hp) k)]
    exact (fourier_of_F2 hf hb hk0).trans_eq (div_eq_mul_inv ..)
  have hj : ‖w.val k‖ = |stepSymbol nnSteps k| := by
    change ‖fourier (stepKernel nnSteps) k‖ = _
    rw [← Walk.real_step nn,Complex.norm_real,Real.norm_eq_abs]
  have hw : w.First k 1 := fun i => by rw [one_mul]; exact walk_first k i
  have hg : 0 < green k := inv_pos.mpr (gap_pos nn.finite unit_mem hb hk0)
  have h0 : 0 ≤ gradPrice j k := by unfold gradPrice val; positivity
  apply (Complex.abs_re_le_norm _).trans
  have h : ∀ r, (Twice.transform (line_finite hp)).val r = ((u.mul u).mul w).val r :=
    line_mode hp
  have ht' : lap (line p) k = ((u.mul u).mul w).trace k := Twice.trace_eq h k
  rw [lap_transform (line_finite hp)] at ht'
  rw [← norm_neg,ht']
  exact Twice.marked hd he ht h0 hw hj (walk_lap k)

end C710.Continuation.Derivative
