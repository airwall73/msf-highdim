module

public import C710.Proofs.FractionalTaylor
public import C710.Proofs.EndpointInput

@[expose] public section


/-! The matched quadratic polynomial for the full low jets. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
open Symbol

variable {a : ℝ}

def model (c : ℝ) (i : Fin d) (k : Frequency d) (j : ℕ) : ℂ :=
  if j = 0 then ((c * frequencyNorm k ^ 2 : ℝ) : ℂ)
  else if j = 1 then ((2*c*k i : ℝ) : ℂ) else ((2*c:ℝ) : ℂ)

theorem linear_sum (hm : Moment f (9/4) 1) (he : ∀ x, f (-x) = f x) (k : Frequency d) :
    HasSum (fun x => (f x:ℂ) * (Complex.I * (phase k x:ℂ))) 0 := by
  have h (j : Fin d) := raw_sum hm (by norm_num : 1 ≤ 2) j 0
  have ht := hasSum_sum (s := univ) (fun j _ => (h j).mul_left (k j : ℂ))
  simp only [zero_first hm he,mul_zero,sum_const_zero] at ht
  refine ht.congr_fun fun x => ?_
  rw [phase,Complex.ofReal_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by simp [multiplier,character]; ring

theorem phase_single (i : Fin d) (x : Site d) : phase (Pi.single i 1) x = x i := by
  rw [phase,sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_mul]
  · simp

/-- D11, lines 391–396. The quadratic form on individual directions
determines all its directional derivatives by polarization. -/
theorem row_sum (h : Input N F a c) (i : Fin d) (k : Frequency d) :
    HasSum (fun x => F x * ((x i:ℝ) * phase k x)) (k i * (-2*c)) := by
  let e : Frequency d := Pi.single i 1
  have he (x) : phase (k+e) x = phase k x + phase e x := by
    simp [phase,add_mul,sum_add_distrib]
  have hr : frequencyNorm (k+e) ^ 2 =
      frequencyNorm k ^ 2 + frequencyNorm e ^ 2 + 2 * k i := by
    have ht : ∑ j, 2 * k j * e j = 2 * k i := by
      rw [sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e,Pi.single_eq_of_ne hj]
      · simp
    simp only [frequencyNorm,Real.sq_sqrt (by positivity : 0 ≤ ∑ j, (k+e) j ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ ∑ j, k j ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ ∑ j, e j ^ 2)]
    simp only [Pi.add_apply,add_sq,sum_add_distrib,ht]
    ring
  have hh := (((h.quad (k+e)).sub (h.quad k)).sub (h.quad e)).div_const 2
  rw [hr] at hh
  convert hh.congr_fun (g := fun x => F x * ((x i:ℝ) * phase k x)) ?_ using 1
  · ring
  intro x
  rw [he,show phase e x = x i from phase_single i x]
  ring

theorem diag_sum (h : Input N F a c) (i : Fin d) :
    HasSum (fun x => F x * ((x i:ℝ) * x i)) (-2*c) := by
  simpa only [phase_single,Pi.single_eq_same,one_mul] using row_sum h i (Pi.single i 1)

/-- D11, lines 391–396. The Taylor sums for orders zero, one and two
are exactly the derivatives of c |k|². -/
theorem matched (h : Input N F a c) (hj : j ≤ 2) (i : Fin d) (k : Frequency d) :
    HasSum (expansion F i k j) (model c i k j) := by
  have h₀ := raw_sum h.mf (by norm_num : 0 ≤ 2) i 0
  rw [raw_zero,h.zero] at h₀
  have h₁ := raw_sum h.mf (by norm_num : 1 ≤ 2) i 0
  rw [zero_first h.mf h.even] at h₁
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · have ht := (h₀.add (linear_sum h.mf h.even k)).sub
      ((Complex.hasSum_ofReal.mpr (h.quad k)).div_const 2)
    convert ht.congr_fun (g := expansion F i k 0) ?_ using 1
    · simp [model]; ring
    intro x
    norm_num [expansion,multiplier,character,taylorSum,sum_range_succ,Nat.factorial,
      mul_pow,Complex.I_sq]
    ring
  · have ht := h₁.sub (Complex.hasSum_ofReal.mpr (row_sum h i k))
    convert ht.congr_fun (g := expansion F i k 1) ?_ using 1
    · simp [model]; ring
    intro x
    norm_num [expansion,multiplier,character,taylorSum,sum_range_succ,Nat.factorial]
    ring_nf
    simp [Complex.I_sq]
    ring
  · have ht := (Complex.hasSum_ofReal.mpr (diag_sum h i)).neg
    convert ht.congr_fun (g := expansion F i k 2) ?_ using 1
    · simp [model]
    intro x
    norm_num [expansion,multiplier,taylorSum,mul_pow,Complex.I_sq]
    ring_nf
    simp

end C710.Deconvolution.Endpt
