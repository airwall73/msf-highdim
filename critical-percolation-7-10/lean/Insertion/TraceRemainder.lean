module

public import Insertion.Quotient14

@[expose] public section


/-! N18–N21, lines 664–689. Separate the nearest-neighbor linear term. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Finset Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol

variable {H : Point → ℝ} {a U V : ℝ}

def rem (H : Point → ℝ) (a : ℝ) (x : Point) := H x + a * walk x

theorem rem_finite (h : Spectral.Finite H) (a : ℝ) : Spectral.Finite (rem H a) := by
  refine (Summable.add h (Summable.mul_left |a| walk_finite)).of_nonneg_of_le
    (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (fun x => ?_)
  dsimp only [rem]
  rw [show |a| * (bracket x^2 * |walk x|) = bracket x^2 * |a * walk x| by rw [abs_mul]; ring,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (sq_nonneg _)

theorem rem_raw (h : Spectral.Finite H) (a : ℝ) (k : Wave) (i : Axis) (m : ℕ) (hm : m ≤ 2) :
    raw H i k m = raw (rem H a) i k m - (a:ℂ) * raw walk i k m := by
  have hs := (h.series hm k i).hasSum.add ((walk_finite.series hm k i).hasSum.mul_left (a:ℂ))
  apply eq_sub_of_add_eq
  exact (hs.congr_fun (g := fun x => multiplier i m (rem H a) x * character k x)
    (fun x => by simp only [multiplier,rem,Complex.ofReal_add,Complex.ofReal_mul]; ring)).tsum_eq.symm

theorem remainder (hf : Spectral.Finite H) (hi : Isotropic H) (ha : |a| ≤ U)
    (ht : TraceCost (rem H a) V) (k : Wave) :
    (Twice.transform hf).First k (U+V) ∧ ‖lap H k‖ ≤ U*|stepSymbol nnSteps k| + V := by
  have hs := rem_finite hf a
  have he : Isotropic (rem H a) := by
    intro σ ε x
    simp only [rem,hi σ ε x,walk_iso σ ε x]
  constructor
  · intro i
    change ‖raw H i k 1‖ ≤ _
    rw [rem_raw hf a k i _ (by decide),add_comm U,add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (gradient hs he (ht.diagonal hs he) k i) ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ha (walk_first k i) (norm_nonneg _) ((abs_nonneg _).trans ha)
  have h : lap H k = lap (rem H a) k - (a:ℂ) * lap walk k := by
    rw [lap,lap,lap,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => rem_raw hf a k i 2 le_rfl
  rw [h,add_comm]
  refine (norm_sub_le _ _).trans (add_le_add (ht.lap_le hs k) ?_)
  rw [norm_mul,walk_lap,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

end C710.Continuation.Derivative
