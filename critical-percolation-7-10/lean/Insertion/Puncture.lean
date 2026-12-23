module

public import Insertion.Overlap
public import Insertion.BallBound
public import C710.Proofs.Spread

@[expose] public section


/-! S06, lines 456–468. Removing the origin subtracts precisely two
overlap terms on a step. At order three the price at zero is 3m+1. -/

noncomputable section
namespace C710.BallCount
open Numeric Lace Geometry
open scoped ENNReal

variable {d R : ℕ} {f g u : Site d → ℝ}

theorem comm (f g : Site d → ℝ) (x : Site d) :
    convolution f g x = convolution g f x := by
  rw [convolution,convolution,← (Equiv.subLeft x).tsum_eq (fun y => f y * g (x-y))]
  simp [mul_comm]

theorem linear (a : ℝ) (hf : Summable f) (hg : Summable g) (hu : Summable u) (x : Site d) :
    convolution (fun y => f y + a*g y) u x = convolution f u x + a*convolution g u x := by
  rw [convolution,convolution,convolution,← tsum_mul_left,
    ← (conv_terms hf hu x).tsum_add ((conv_terms hg hu x).mul_left a)]
  exact tsum_congr fun _ => by ring

theorem step_sum (d R : ℕ) (hr : 0 < R) : Summable (stepKernel (ballSteps d R)) := by
  have hf := (ball_admissible d R hr).finite
  exact summable_of_ne_finset_zero (s := hf.toFinset) fun x hx =>
    Set.indicator_of_notMem (fun h => hx (hf.mem_toFinset.mpr h)) _

theorem degree_pos (d R : ℕ) (hr : 0 < R) : (0:ℝ) < degree (ballSteps (d+1) R) :=
  Symbol.card_pos (ball_admissible (d+1) R hr).finite ⟨_,unit_step (d := d+1) hr 0⟩

theorem fill (hr : 0 < R) (x : Site (d+1)) :
    filled (d+1) R x = (if x = 0 then 1 else 0) +
      degree (ballSteps (d+1) R) * stepKernel (ballSteps (d+1) R) x := by
  have hm := degree_pos d R hr
  by_cases hx : x = 0
  · subst x
    simp [filled, stepKernel, Set.indicator, ballSteps, l1]
  have ht := Nat.pos_of_ne_zero (mt l1_eq_zero.mp hx)
  by_cases he : l1 x ≤ R
  · have hs : x ∈ ballSteps (d+1) R := ⟨ht,he⟩
    rw [filled,ite_eq_left he,ite_eq_right hx,stepKernel,Set.indicator_of_mem hs,zero_add,
      mul_inv_cancel₀ hm.ne']
  · have hs : x ∉ ballSteps (d+1) R := fun h => he h.2
    simp [filled,stepKernel,hx,he,hs]

theorem convolve_fill (hr : 0 < R) {g : Site (d+1) → ℝ} (hg : Summable g) (x : Site (d+1)) :
    convolution (filled (d+1) R) g x = g x +
      degree (ballSteps (d+1) R) * convolution (stepKernel (ballSteps (d+1) R)) g x := by
  rw [show filled (d+1) R = _ from funext (fill hr)]
  have h0 : Summable (fun y : Site (d+1) => if y = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun y hy => by simp at hy; simp [hy]
  rw [linear _ h0 (step_sum _ _ hr) hg]
  simp [convolution,ite_mul]

def two (D : Site d → ℝ) := convolution D D
def three (D : Site d → ℝ) := convolution (two D) D

theorem double_fill (hr : 0 < R) (x : Site (d+1)) :
    let B := filled (d+1) R
    let m : ℝ := degree (ballSteps (d+1) R)
    let D := stepKernel (ballSteps (d+1) R)
    convolution B B x = B x + m * (D x + m * two D x) := by
  dsimp only [two]
  rw [convolve_fill hr (filled_sum _ _), comm, convolve_fill hr (step_sum _ _ hr)]

theorem triple_fill (hr : 0 < R) (x : Site (d+1)) :
    let B := filled (d+1) R
    let m : ℝ := degree (ballSteps (d+1) R)
    let D := stepKernel (ballSteps (d+1) R)
    convolution (convolution B B) B x =
      B x + 2*m*D x + 3*m^2*two D x + m^3*three D x := by
  intro B m D
  have hB : Summable B := filled_sum _ _
  have hD : Summable D := step_sum _ _ hr
  have h2 : Summable (two D) := convolution_sum hD hD
  have hf : convolution B B = fun y => B y + m*(D y + m*two D y) :=
    funext (double_fill hr)
  have he : convolution (convolution B B) D x = D x + m*two D x +
      m * (two D x + m*three D x) := by
    rw [hf,linear m hB (hD.add (h2.mul_left m)) hD,linear m hD h2 hD]
    exact congrArg (· + m*(two D x + m*three D x)) (convolve_fill hr hD x)
  rw [comm,convolve_fill hr (convolution_sum hB hB),comm D, he, double_fill hr]
  dsimp [m,D,B]
  ring

theorem size_eq (hr : 0 < R) (d : ℕ) :
    (size (d+1) R:ℝ) = degree (ballSteps (d+1) R) + (1:ℝ) := by
  have he : degree (ballSteps (d+1) R) = size (d+1) R - 1 := degree_eq_count _ _
  have hm := degree_pos d R hr
  have hn : 0 < degree (ballSteps (d+1) R) := by exact_mod_cast hm
  exact_mod_cast (show size (d+1) R = degree (ballSteps (d+1) R) + 1 by omega)

theorem zero_overlap (d R : ℕ) :
    convolution (filled d R) (filled d R) 0 = size d R := by
  rw [convolution,tsum_eq_sum (s := fibres d R)]
  · have he : (size d R:ℝ) = ∑ _ ∈ fibres d R, (1:ℝ) := by
      simp [size, fibres, Set.ncard_eq_toFinset_card _ (fullBall_finite _ _)]
    rw [he]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h := (mem_fibres _).mp hy
    have he' : l1 (-y) = l1 y := by simp [l1]
    simp [filled,h,he']
  · intro y hy
    rw [mem_fibres] at hy
    simp [filled,hy]

def h₂ (d R : ℕ) : ℝ :=
  let m : ℝ := degree (ballSteps (d+1) R)
  (m-1-size d R)/m^2

def h₃ (d R : ℕ) : ℝ :=
  let m : ℝ := degree (ballSteps (d+1) R)
  (3*m+1)/m^3

theorem two_max (hr : 0 < R) {x : Site (d+1)} (hx : x ∈ ballSteps (d+1) R) :
    two (stepKernel (ballSteps (d+1) R)) x ≤ h₂ d R ∧
      two (stepKernel (ballSteps (d+1) R)) (Pi.single 0 1) = h₂ d R := by
  let m : ℝ := degree (ballSteps (d+1) R)
  let D := stepKernel (ballSteps (d+1) R)
  have hm : 0 < m := degree_pos _ _ hr
  have he (z : Site (d+1)) (hz : z ∈ ballSteps (d+1) R) :
      convolution (filled (d+1) R) (filled (d+1) R) z = 2 + m^2 * two D z := by
    have hd : D z = m⁻¹ := Set.indicator_of_mem hz _
    have hB : filled (d+1) R z = 1 := ite_eq_left hz.2
    rw [double_fill hr]
    change filled _ _ z + m*(D z+m*two D z) = _
    rw [hd,hB]
    field_simp
    ring
  have h₁ := overlap_le (mt l1_eq_zero.mpr hx.1.ne') R
  have h₂' := unit_overlap (0 : Fin (d+1)) R
  rw [he x hx, size_eq hr] at h₁
  rw [he _ (unit_step (d := d+1) hr 0),size_eq hr] at h₂'
  unfold h₂
  exact ⟨(le_div_iff₀ (sq_pos_of_pos hm)).mpr (by linarith),
    (eq_div_iff (sq_pos_of_pos hm).ne').mpr (by linarith)⟩

theorem three_le (hr : 0 < R) (x : Site (d+1)) :
    let D := stepKernel (ballSteps (d+1) R)
    three D x ≤ three D 0 + h₃ d R := by
  intro D
  let m : ℝ := degree (ballSteps (d+1) R)
  have hm : 0 < m := degree_pos _ _ hr
  have hB : 0 ≤ filled (d+1) R x := by unfold filled; split <;> norm_num
  have hB₀ : filled (d+1) R 0 = 1 := by simp [filled,l1]
  have hD (y) : 0 ≤ D y := by
    unfold D stepKernel
    by_cases hy : y ∈ ballSteps (d+1) R <;> simp [hy]
  have hD₀ : D 0 = 0 := by simp [D,stepKernel,ballSteps,l1]
  have h2 : 0 ≤ two D x := tsum_nonneg fun y => mul_nonneg (hD y) (hD _)
  have hz : m^2 * two D 0 = m := by
    have h := zero_overlap (d+1) R
    rw [double_fill hr,size_eq hr] at h
    change filled _ _ 0 + m * (D 0 + m * two D 0) = m + 1 at h
    rw [hB₀,hD₀] at h
    linarith
  have h := triple_le_zero (d+1) R x
  dsimp only at h
  rw [triple_fill hr,triple_fill hr] at h
  change filled _ _ x + 2*m*D x + 3*m^2*two D x + m^3*three D x ≤
    filled _ _ 0 + 2*m*D 0 + 3*m^2*two D 0 + m^3*three D 0 at h
  rw [hB₀,hD₀] at h
  rw [← sub_le_iff_le_add',h₃,le_div_iff₀ (pow_pos hm _)]
  linarith only [h,hz,hB,mul_nonneg hm.le (hD x),mul_nonneg (sq_nonneg m) h2]

end C710.BallCount
