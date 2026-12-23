module

public import Insertion.LoopControl

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. The marked line and its two frequency translates. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}

def mix (x y z : ℝ) := (2*x+9*(y+z))/20

theorem mix_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mix (x^2) (y^2) (z^2) ^ 3 ≤ mix (x^3) (y^3) (z^3) ^ 2 := by
  let a := Real.sqrt (mix (x^2) (y^2) (z^2))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hq : a^2 = mix (x^2) (y^2) (z^2) := Real.sq_sqrt (by unfold mix; positivity)
  have hs : a^3 ≤ mix (x^3) (y^3) (z^3) := by
    have he := congrArg (fun t => t*a) hq
    unfold mix at he ⊢
    linarith only [he,mul_nonneg (sq_nonneg (x-a)) (by positivity : 0 ≤ 2*x+a),
      mul_nonneg (sq_nonneg (y-a)) (by positivity : 0 ≤ 2*y+a),
      mul_nonneg (sq_nonneg (z-a)) (by positivity : 0 ≤ 2*z+a)]
  rw [← hq,pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) hs _

def envelope (S : Set (Site d)) (k l : Frequency d) :=
  (1-stepSymbol S k) * (27/2 * mix (green S l ^ 2) (green S (l+k)^2) (green S (l-k)^2))

theorem mark_scalar {x y z g u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hg : 0 ≤ g) (hp : 0 ≤ u) (hu : u ≤ g*(27/2 * mix (x^2) (y^2) (z^2))) :
    Real.sqrt (u^3) ≤ 50*g*Real.sqrt g * mix (x^3) (y^3) (z^3) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold mix; positivity,(pow_le_pow_left₀ hp hu _).trans ?_⟩
  rw [mul_pow,mul_pow (27/2:ℝ),mul_pow _ _ 2,mul_pow _ (Real.sqrt g),Real.sq_sqrt hg]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mix_cube hx hy hz) (by norm_num : (0:ℝ) ≤ (27/2)^3)) (pow_nonneg hg 3))
  linarith only [mul_nonneg (pow_nonneg hg 3) (sq_nonneg (mix (x^3) (y^3) (z^3)))]

theorem control_mix (r s : Frequency d) (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hv : Continuous v) (hk : k ∈ torusBox d) (hk0 : k ≠ 0)
    (hm : ∀ l, regular S k l → ‖v l‖ ≤ (1-stepSymbol S k) *
      (27/2 * mix (green S (l+r)^2) (green S (l+s)^2) (green S (l-k)^2))) :
    Control v (2601*(1-stepSymbol S k)^3) := by
  let g := 1-stepSymbol S k
  have hg : 0 < g := Symbol.gap_pos h.finite hu hk hk0
  apply control_of_sqrt hv (by positivity : 0 < 51*g*Real.sqrt g)
  · change _ ≤ 2601*g^3
    rw [mul_pow,Real.sq_sqrt hg.le]; exact le_of_eq (by ring)
  obtain ⟨hi,hi'⟩ := pure_price hd h hu hc r
  obtain ⟨hj,hj'⟩ := pure_price hd h hu hc s
  obtain ⟨ht,ht'⟩ := pure_price hd h hu hc (-k)
  let A := fun l => mix (pure S r l) (pure S s l) (pure S (-k) l)
  have ha : Integrable A (torusMeasure d) :=
    ((hi.const_mul 2).add ((hj.add ht).const_mul 9)).div_const 20
  have hb : (∫ l, A l ∂torusMeasure d) ≤ 1013/1000 := by
    have hs : Integrable (fun l => pure S s l + pure S (-k) l) (torusMeasure d) := hj.add ht
    unfold A mix
    rw [integral_div,integral_add (hi.const_mul _) (hs.const_mul _),integral_const_mul,
      integral_const_mul,integral_add hj ht]
    linarith
  apply le_trans (b := ∫ l, 50*g*Real.sqrt g * A l ∂torusMeasure d)
  · apply integral_mono_ae (integrable_continuous (by fun_prop)) (ha.const_mul _)
    filter_upwards [almost_everywhere_box d (by omega),regular_shift hd h hu k,
      regular_shift hd h hu (-k),regular_shift hd h hu r,regular_shift hd h hu s] with l h0 h1 h2 h3 h4
    rw [← sub_eq_add_neg] at h2
    have hl := Symbol.gap_pos h.finite hu h0.1 h0.2
    have hr : regular S k l := ⟨hk,h0.1,hg,hl,h1,h2⟩
    simp only [A,pure,← sub_eq_add_neg]
    exact mark_scalar (inv_nonneg.mpr h3.le) (inv_nonneg.mpr h4.le) (inv_nonneg.mpr h2.le)
      hg.le (norm_nonneg _) (hm l hr)
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  linarith only [mul_nonneg hg.le (Real.sqrt_nonneg g)]

theorem control_mark (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hv : Continuous v) (hk : k ∈ torusBox d) (hk0 : k ≠ 0)
    (hm : ∀ l, regular S k l → ‖v l‖ ≤ envelope S k l) :
    Control v (2601*(1-stepSymbol S k)^3) := by
  apply control_mix 0 k hd h hu hc hv hk hk0
  intro l hl
  simpa only [add_zero,envelope] using hm l hl

end C710.HKS.Gap
