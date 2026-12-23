module

public import Insertion.ZeroBudget
public import C710.Proofs.SpatialTails

@[expose] public section


/-! S12, S14, lines 454–456 and 491–498. A phase on each step
does not increase the absolute Fourier coefficients. Iterate this
comparison on positive walk polynomials, with independent shifts. -/
noncomputable section
namespace C710.HKS.Double

open MeasureTheory Finset Torus Numeric Filter
open scoped Topology ENNReal
variable {d : ℕ} {S : Set (Site d)} {u v f g : Frequency d → ℝ}

def mode (f : Frequency d → ℝ) (x : Site d) :=
  ∫ l, (f l : ℂ) * character l x ∂torusMeasure d

structure Below (u v : Frequency d → ℝ) : Prop where
  left : Continuous u
  right : Continuous v
  coeff : ∀ x, ‖mode u x‖ ≤ (mode v x).re

theorem coeff_int (hf : Continuous f) (x : Site d) :
    Integrable (fun l => (f l : ℂ) * character l x) (torusMeasure d) := by
  apply integrable_continuous
  unfold character
  fun_prop

theorem Below.one : Below (fun _ : Frequency d => (1:ℝ)) (fun _ => 1) := by
  refine ⟨continuous_const,continuous_const,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [mode,hx,character]
  simp [mode,integral_character hx]

theorem Below.add (h₁ : Below u v) (h₂ : Below f g) :
    Below (fun l => u l + f l) (fun l => v l + g l) := by
  refine ⟨h₁.left.add h₂.left,h₁.right.add h₂.right,fun x => ?_⟩
  simp only [mode,Complex.ofReal_add,add_mul,
    integral_add (coeff_int h₁.left x) (coeff_int h₂.left x),
    integral_add (coeff_int h₁.right x) (coeff_int h₂.right x),Complex.add_re]
  exact (norm_add_le ..).trans (add_le_add (h₁.coeff x) (h₂.coeff x))

theorem Below.halve (h : Below u v) :
    Below (fun l => u l / 2) (fun l => v l / 2) := by
  refine ⟨h.left.div_const _,h.right.div_const _,fun x => ?_⟩
  simp only [mode,Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_eq_mul_div,integral_div,
    norm_div,Complex.norm_ofNat,Complex.div_ofNat_re]
  exact div_le_div_of_nonneg_right (h.coeff x) (by norm_num)

theorem step_mode (h : Admissible S) (hf : Continuous f) (a : Frequency d) (x : Site d) :
    mode (fun l => stepSymbol S (l+a) * f l) x =
      ∑ y ∈ h.finite.toFinset, (stepKernel S y : ℂ) * character a y * mode f (x+y) := by
  have he (l : Frequency d) :
      ((stepSymbol S (l+a) * f l : ℝ) : ℂ) * character l x =
        ∑ y ∈ h.finite.toFinset, (stepKernel S y : ℂ) * character a y *
          ((f l : ℂ) * character l (x+y)) := by
    rw [Complex.ofReal_mul,Walk.real_step h,fourier,tsum_eq_sum (s := h.finite.toFinset),
      sum_mul,sum_mul]
    · refine sum_congr rfl fun y _ => ?_
      have hh : character (l+a) y * character l x = character a y * character l (x+y) := by
        unfold character
        rw [← Complex.exp_add,← Complex.exp_add]
        simp only [Pi.add_apply,Int.cast_add,add_mul,mul_add,sum_add_distrib,Complex.ofReal_add]
        congr 1
        ring
      linear_combination (stepKernel S y:ℂ) * (f l:ℂ) * hh
    · intro y hy
      simp [stepKernel,show y ∉ S from fun hy' => hy (h.finite.mem_toFinset.mpr hy')]
  unfold mode
  simp_rw [he]
  rw [integral_finsetSum _ (fun y _ => (coeff_int hf (x+y)).const_mul _)]
  simp_rw [integral_const_mul]

theorem Below.step (h : Admissible S) (ha : Below u v) (a : Frequency d) :
    Below (fun l => stepSymbol S (l+a) * u l) (fun l => stepSymbol S l * v l) := by
  have hc := step_continuous h.finite
  refine ⟨(hc.comp (continuous_id.add continuous_const)).mul ha.left,hc.mul ha.right,fun x => ?_⟩
  have hv := step_mode h ha.right 0 x
  simp only [add_zero] at hv
  rw [step_mode h ha.left a,hv,Complex.re_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  have hn : 0 ≤ stepKernel S y := by by_cases hy : y ∈ S <;> simp [stepKernel,hy]
  have he : ‖character a y‖ = 1 := by simp [character,Complex.norm_exp]
  have hz : character 0 y = 1 := by simp [character]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,he,hz,mul_one,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (ha.coeff _) hn

def approx (S : Set (Site d)) : ℕ → Frequency d → ℝ
  | 0, _ => 0
  | n+1, l => (1 + approx S n l + stepSymbol S l * approx S n l)/2

theorem Below.walk (h : Admissible S) (ha : Below u v) (a : Frequency d) (n : ℕ) :
    Below (fun l => approx S n (l+a) * u l) (fun l => approx S n l * v l) := by
  induction n with
  | zero =>
    simp only [approx,zero_mul]
    exact ⟨continuous_const,continuous_const,fun x => by simp [mode]⟩
  | succ n ih =>
    simpa only [approx,div_mul_eq_mul_div,add_mul,one_mul,mul_assoc] using
      ((ha.add ih).add (ih.step h a)).halve

theorem Below.average (h : Below u v) :
    (∫ l, u l ∂torusMeasure d) ≤ ∫ l, v l ∂torusMeasure d := by
  have ht := (Complex.re_le_norm _).trans (h.coeff 0)
  simpa [mode,character,integral_complex_ofReal] using ht

end C710.HKS.Double
