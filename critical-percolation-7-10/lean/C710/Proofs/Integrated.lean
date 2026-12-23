module

public import C710.Proofs.StartingPoint
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


/-! Integrating the deleted-edge estimates on the subcritical interval in §4.2. -/

namespace C710.Interval

open Numeric Set

/-- R05, DELS and DELT, lines 582–602 and 625. T is the deleted triple, χ the
positive susceptibility. The closed-interval regularity and the two interior
derivative estimates are separate inputs from subcritical percolation. -/
structure DifferentialBounds (χ T : ℝ → ℝ) (γ I p : ℝ) : Prop where
  pos : ∀ x ∈ Icc pTwo p, 0 < χ x
  contChi : ContinuousOn χ (Icc pTwo p)
  contTriple : ContinuousOn T (Icc pTwo p)
  diffChi : DifferentiableOn ℝ χ (Ioo pTwo p)
  diffTriple : DifferentiableOn ℝ T (Ioo pTwo p)
  dels : ∀ x ∈ Ioo pTwo p, 20 * (1 / (1 + x) ^ 2 - T x) ≤ deriv χ x / χ x ^ 2
  delt : ∀ x ∈ Ioo pTwo p, deriv T x ≤ 3 * 20 * ((alpha * γ) ^ 4 * I)

variable {χ T : ℝ → ℝ} {γ I p : ℝ}

/-- R20, lines 624–628. Apply the mean value theorem to the deleted triple
and compare 1/χ with the quadratic primitive up to the 0.054 cutoff. -/
theorem integrated (hd : DifferentialBounds χ T γ I (min p (54 / 1000)))
    (hN10 : 15359 / 100 < χ pTwo) (hR18 : T pTwo < 63 / 1000) :
    ReciprocalEstimate χ γ I p := by
  let q := min p (54 / 1000)
  let B := 3 * 20 * ((alpha * γ) ^ 4 * I)
  let M := 1 / (1054 / 1000 : ℝ) ^ 2 - 63 / 1000
  let f := fun x => (χ x)⁻¹ + 20 * (M * (x - pTwo) - B * (x - pTwo) ^ 2 / 2)
  have he (x) (hx : x ∈ Ioo pTwo q) :
      HasDerivAt f (-deriv χ x / χ x ^ 2 + 20 * (M - B * (x - pTwo))) x := by
    have h := (hd.diffChi.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    have hu := (hasDerivAt_id' x).sub_const pTwo
    apply ((h.inv (hd.pos x (Ioo_subset_Icc_self hx)).ne').add
      (((hu.const_mul M).sub (((hu.pow 2).const_mul B).div_const 2)).const_mul 20)).congr_deriv
    norm_num
    ring
  have hm : AntitoneOn f (Icc pTwo q) := by
    have hc : ContinuousOn f (Icc pTwo q) := by
      refine (hd.contChi.inv₀ (fun x hx => (hd.pos x hx).ne')).add ?_
      fun_prop
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc
      (f' := fun x => -deriv χ x / χ x ^ 2 + 20 * (M - B * (x - pTwo)))
    · rw [interior_Icc]
      exact fun x hx => (he x hx).hasDerivWithinAt
    rw [interior_Icc]
    intro x hx
    have hT := (convex_Icc pTwo q).image_sub_le_mul_sub_of_deriv_le hd.contTriple
      (by rw [interior_Icc]; exact hd.diffTriple) (C := B)
      (by rw [interior_Icc]; exact hd.delt) pTwo (left_mem_Icc.mpr (hx.1.trans hx.2).le)
      x (Ioo_subset_Icc_self hx) hx.1.le
    have hx' := hx.2.trans_le (min_le_right p (54 / 1000))
    have hx0 : 0 < 1 + x := by linarith [hx.1, show 0 < pTwo by norm_num [pTwo]]
    have hq : 1 / (1054 / 1000 : ℝ) ^ 2 ≤ 1 / (1 + x) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx0.le (by linarith) 2)
    dsimp only [M]
    rw [neg_div]
    linarith only [hd.dels x hx, hR18, hT, hq]
  intro y hy hcut
  have hx : pTwo + y / 20 ∈ Icc pTwo q :=
    ⟨by linarith [hy.1], le_min (by linarith [hy.2]) hcut⟩
  refine ⟨one_div_pos.mpr (hd.pos _ hx), ?_⟩
  have h := hm (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  simp only [f, add_sub_cancel_left, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] at h
  have hc := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 15359 / 100) hN10.le
  rw [one_div (χ pTwo)] at hc
  rw [one_div]
  change _ ≤ 1 / (15359 / 100 : ℝ) - 20 * (M * (y / 20) - B * (y / 20) ^ 2 / 2)
  linarith only [h, hc]

/-- R23, lines 629–636. All three cutoffs with the integration step discharged. -/
theorem lengths_of_derivatives (hd : DifferentialBounds χ T γ I (min p (54 / 1000)))
    (hN10 : 15359 / 100 < χ pTwo) (hR18 : T pTwo < 63 / 1000)
    (hγ : 0 ≤ γ) (hR19 : I ≤ 405 / 1000) :
    (γ ≤ 125 / 100 → 20 * (p - pTwo) < width) ∧
    (γ ≤ 130 / 100 → 20 * (p - pTwo) < 790 / 100000) ∧
    (γ ≤ 140 / 100 → 20 * (p - pTwo) < 793 / 100000) :=
  interval_lengths (integrated hd hN10 hR18) hγ hR19

end C710.Interval
