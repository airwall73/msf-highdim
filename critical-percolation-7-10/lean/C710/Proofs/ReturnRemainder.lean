module

public import C710.Proofs.ReturnSeries
public import Mathlib.Analysis.PSeries

@[expose] public section


/-! The remainders needed to justify an infinite-horizon rational certificate. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

theorem telescopes {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (he : ∀ n, g n - g (n+1) = f n) : Summable f := by
  refine summable_of_sum_range_le hf (c := g 0) fun n => ?_
  simp_rw [← he]
  rw [sum_range_sub']
  exact sub_le_self _ (hg _)

theorem one_sum (hk : k ≤ 3) (x : Point) : Summable fun n => coeff k n x := by
  apply telescopes (fun n => green_pos (by omega) n x)
    (fun n => green_pos (show k+1 ≤ 4 by omega) n x)
  intro n
  rw [recursion (by omega)]
  ring

theorem two_sum (hk : k ≤ 2) (x : Point) :
    Summable fun n : ℕ => ((n:ℝ)+1)*coeff k n x := by
  refine telescopes (fun n => mul_nonneg (by positivity) (green_pos (by omega) _ _)) ?_
    (fun n => step2 hk n x)
  intro n
  exact add_nonneg (green_pos (by omega) _ _) (mul_nonneg (by positivity) (green_pos (by omega) _ _))

theorem three_sum (hk : k ≤ 1) (x : Point) :
    Summable fun n : ℕ => ((n:ℝ)+1)*(n+2)*coeff k n x := by
  refine telescopes (fun n => mul_nonneg (by positivity) (green_pos (by omega) _ _)) ?_
    (fun n => step3 hk n x)
  intro n
  unfold z3
  repeat' first | apply add_nonneg | exact mul_nonneg (by positivity) (green_pos (by omega) _ _)

theorem four_sum (x : Point) :
    Summable fun n : ℕ => ((n:ℝ)+1)*(n+2)*(n+3)*coeff 0 n x := by
  refine telescopes (fun n => mul_nonneg (by positivity) (green_pos (by omega) _ _)) ?_
    (fun n => step4 n x)
  intro n
  unfold z4
  repeat' first | apply add_nonneg | exact mul_nonneg (by positivity) (green_pos (by omega) _ _)

def price (a b c t : ℝ) := a*(t+1) + b*(t+1)*(t+2) + c*(t+1)*(t+2)*(t+3)
def rest (a b c : ℝ) (n : ℕ) := a*z2 0 n 0 + b*z3 0 n 0 + c*z4 n 0

theorem rest_step (a b c : ℝ) (n : ℕ) :
    rest a b c n - rest a b c (n+1) = price a b c n * coeff 0 n 0 := by
  unfold rest price
  linear_combination a * step2 (k := 0) (by decide) n 0 +
    b * step3 (k := 0) (by decide) n 0 + c * step4 n 0

/-- NB5, lines 842–844. The residual weighted moments are a vanishing
sequence plus n times a summable sequence. No approximate asymptotics enter. -/
theorem rest_split (a b c : ℝ) :
    ∃ f g : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ Summable g ∧
      ∀ n : ℕ, rest a b c n = f n + (n:ℝ)*g n := by
  let f (n) := a*coeff 2 n 0 + 2*b*coeff 3 n 0 + 6*c*coeff 4 n 0
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (((decay (by decide : 2 ≤ 4) 0).const_mul a).add
      ((decay (by decide : 3 ≤ 4) 0).const_mul (2*b))).add
      ((decay (by decide : 4 ≤ 4) 0).const_mul (6*c))
  have hg := (((one_sum (by decide : 1 ≤ 3) 0).mul_left a).add
    ((((one_sum (by decide : 2 ≤ 3) 0).mul_left 2).add
      (two_sum (by decide : 1 ≤ 2) 0)).mul_left b)).add
    (((((one_sum (by decide : 3 ≤ 3) 0).mul_left 6).add
      ((two_sum (by decide : 2 ≤ 2) 0).mul_left 3)).add
      (three_sum (by decide : 1 ≤ 1) 0)).mul_left c)
  refine ⟨f,_,hf,hg,fun n => ?_⟩
  simp only [f,rest,z2,z3,z4]
  ring

/-- NB5, lines 842–844. A positive lower bound for this error would
force a summable sequence to dominate a positive multiple of 1/n. -/
theorem error_nonpos {e : ℝ} {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : Summable g)
    (he : ∀ n : ℕ, 1 ≤ n → e ≤ f n + (n:ℝ)*g n) : e ≤ 0 := by
  by_contra! hp
  apply Real.not_summable_natCast_inv
  apply Summable.of_norm_bounded_eventually_nat (hg.mul_right (2/e))
  filter_upwards [hf.eventually (gt_mem_nhds (half_pos hp)),eventually_ge_atTop 1] with n hn hn'
  have h : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),← one_div,div_le_iff₀ h]
  field_simp
  nlinarith [he n hn']

end C710.ReturnCertificate
