module

public import C710.Proofs.Continuation
public import C710.Proofs.SpectralBound

@[expose] public section


/-! Recover the nearest-neighbour derivative and length estimates from the box calculations. -/
noncomputable section
namespace C710.Continuation

open Numeric StartingPoint Bootstrap
open scoped ENNReal

variable {i j : Fin 5} {p q : unitInterval}

open Spectral

/-- B04, R05, DELS, DELT, N10 and R18, lines 554, 582–602 and 624–628.
The subcritical derivative estimates are needed only where the Fourier
ceiling holds. χ and T denote the susceptibility and the deleted triple. -/
structure Deleted (χ T : ℝ → ℝ) : Prop where
  subcritical : start < pc nnSteps
  susceptibility : 15359 / 100 < χ pTwo
  triple : T pTwo < 63 / 1000
  derivatives : ∀ r ∈ Set.Icc pTwo (pTwo + width/20), r < (pc nnSteps : ℝ) →
    (∀ q : unitInterval, start ≤ q → (q:ℝ) ≤ r →
      Inversion.FourierCeiling nnSteps q (5/4*alpha)) →
    Interval.DifferentialBounds χ T (125/100) (walkIntegral nnSteps 4) (min r (54/1000))

/-- P17, lines 805–808. Use the continuation estimates in the
reciprocal test, including the limiting case of equality. -/
theorem window {χ T : ℝ → ℝ} (hd : Deleted χ T)
    (h : Initial) (hi : Improvements) (hr : walkIntegral nnSteps 4 < 405/1000) :
    start < pc nnSteps ∧ (pc nnSteps : ℝ) < pTwo + width/20 := by
  refine ⟨hd.subcritical,(critical_window hd.subcritical hr (χ := χ) ?_).2.1⟩
  intro r hr hpc
  refine Interval.integrated (hd.derivatives r hr hpc ?_) hd.susceptibility hd.triple
  intro q hq hu
  exact ceiling h hi hq (hu.trans hr.2) (hu.trans_lt hpc)

/-- P04, N29, M25 and N16, lines 664–677, 747–753, 787–790 and 812.
N and H are the spatial coefficients of Φ and 1−F. The two even kernels,
their uniform absolute second moments, the product identity and signed
increment must be supplied by the five NoBLE coefficient calculations. -/
def Coefficients : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    ∃ N H : Site 10 → ℝ, Controlled N B ∧ Controlled H B ∧
      (∀ k, fourier (tau nnSteps p) k * fourier H k = fourier N k) ∧
      969/1000 < (fourier N 0).re ∧
      ∀ k ∈ torusBox 10, 890/1000 * (1-stepSymbol nnSteps k) ≤
        (fourier H k).re - (fourier H 0).re

/-- N30, lines 748–753. Positivity at zero follows from the product
identity and the nonnegative susceptibility, with no inverse assumed. -/
theorem positive {N H : Site 10 → ℝ}
    (he : fourier (tau nnSteps p) 0 * fourier H 0 = fourier N 0)
    (hn : 969/1000 < (fourier N 0).re) : 0 < (fourier H 0).re := by
  rw [← he,Lace.fourier_zero (tau nnSteps p),Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re] at hn
  exact pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 969/1000).trans hn)
    (tsum_nonneg fun _ => MeasureTheory.measureReal_nonneg)

/-- NF, line 812. One constant handles all five intervals and both pure
derivatives. The lower gap is used only at nonzero frequencies. -/
theorem nearest (h : Initial) (hi : Improvements) (hc : Coefficients)
    (hp : start < pc nnSteps) (hu : (pc nnSteps : ℝ) < pTwo + width/20) :
    Main.FourierInput nnSteps := by
  obtain ⟨B,hB,hh⟩ := hc
  obtain ⟨C,hC,hg⟩ := Criterion.generated_gap (by decide : 0 < 10) nn_admissible
  have hc' : 0 < (890/1000)/C := by positivity
  have hm := Symbol.card_pos nn_admissible.finite
    (Criterion.steps_exist (by decide : 0 < 10) nn_admissible)
  refine ⟨z nnSteps start,budget B ((890/1000)/C) 10 (10*Real.pi),
    mul_lt_mul_of_pos_left hp hm,budget_pos hB hc' (by norm_num),?_⟩
  intro p hl hr
  have hl' : start ≤ p := le_of_not_gt fun h' => hl.not_ge (HKS.z_mono h'.le)
  have hr' : p < pc nnSteps := lt_of_not_ge fun h' => hr.not_ge (HKS.z_mono h')
  obtain ⟨j,hj⟩ := cover hl' ((show (p:ℝ) < (pc nnSteps:ℝ) from hr').trans hu).le hr'
  obtain ⟨N,H,hN,hH,he,hn,hd⟩ :=
    hh j (fun i _ => complete h hi i) p hj (segment (complete h hi j) hj)
  have ht : Spectral.Finite (tau nnSteps p) := by
    have hτ (x) : 0 ≤ tau nnSteps p x := MeasureTheory.measureReal_nonneg
    simpa only [Spectral.Finite,abs_of_nonneg (hτ _)] using weighted_sum hr' 2
  have ha := positive (he 0) hn
  have hF := fourier_bound (by decide : 0 < 10) ht hB hc' hN hH he
  simp only [Nat.cast_ofNat] at hF
  apply hF
  intro k hk _
  apply le_trans _ (Complex.re_le_norm _)
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  refine (mul_le_mul_of_nonneg_left (hg k hk) (by norm_num : (0:ℝ) ≤ 890/1000)).trans ?_
  rw [mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_right (by linarith [hd k hk]) hC.le

end C710.Continuation
