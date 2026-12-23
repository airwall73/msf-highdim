module

public import Insertion.PivotSubstitution

@[expose] public section


/-! N18–N20, lines 668–681. Take the reflection average before absolute values. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Finset Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol

theorem sine (n : ℕ) (t : ℝ) :
    |Real.sin (t*n)| ≤ (n:ℝ) * |Real.sin t| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,Real.sin_add,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

theorem sine_int (z : ℤ) (t : ℝ) :
    |Real.sin (t*z)| ≤ |(z:ℝ)| * |Real.sin t| := by
  cases z with
  | ofNat n => simpa using sine n t
  | negSucc n =>
    rw [Int.negSucc_eq,Int.cast_neg,mul_neg,Real.sin_neg,abs_neg,abs_neg,
      Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]
    simpa only [Nat.cast_succ] using sine (n+1) t

def flip (i : Axis) := (move (Equiv.refl _) (fun j => decide (j=i))).toEquiv

@[simp] theorem flip_self (i : Axis) (x : Point) : flip i x i = -x i := by
  change signedPerm (Equiv.refl _) (fun j => decide (j=i)) x i = _
  simp [signedPerm]

theorem reflect (k : Wave) (x : Point) (i : Axis) :
    ‖character k x - character k (flip i x)‖ ≤ 2 * (|(x i:ℝ)| * |Real.sin (k i)|) := by
  let t := k i * (x i:ℝ)
  let r := ∑ j ∈ univ.erase i, k j * (x j:ℝ)
  have he : phase k (flip i x) = -t + r := by
    unfold phase
    rw [← add_sum_erase _ _ (mem_univ i),flip_self,Int.cast_neg,mul_neg]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hs : j ≠ i := (mem_erase.mp hj).1
    change k j * (signedPerm (Equiv.refl _) (fun j => decide (j=i)) x j:ℝ) = _
    simp [signedPerm,hs]
  have hx : phase k x = t + r := (add_sum_erase _ _ (mem_univ i)).symm
  have hc (y : Point) : character k y = Complex.exp ((phase k y : ℂ)*Complex.I) :=
    congrArg Complex.exp (mul_comm _ _)
  have hd : character k x - character k (flip i x) =
      2 * (Real.sin t : ℂ) * Complex.I * Complex.exp ((r:ℂ)*Complex.I) := by
    rw [hc,hc,he,hx,Complex.ofReal_add,Complex.ofReal_add,add_mul,add_mul,
      Complex.exp_add,Complex.exp_add,Complex.exp_ofReal_mul_I t,Complex.exp_ofReal_mul_I (-t),
      Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
    ring
  rw [hd,norm_mul,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_ofNat]
  simpa [t] using mul_le_mul_of_nonneg_left (sine_int (x i) (k i)) (by norm_num : (0:ℝ) ≤ 2)

def slope (i : Axis) (k : Wave) := |Real.sin (k i)| / 10

theorem slope_pos (i : Axis) (k : Wave) : 0 ≤ slope i k := by unfold slope; positivity

theorem slope_sq (k : Wave) : ∑ i, (slope i k)^2 ≤ (1-stepSymbol nnSteps k)/5 := by
  have h : ∑ i, (slope i k)^2 ≤ ∑ i, (1-Real.cos (k i))/50 := by
    refine sum_le_sum fun i _ => ?_
    rw [slope,div_pow,sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (k i),sq_nonneg (1-Real.cos (k i))]
  rw [← sum_div,NoBLE.step_loss] at h
  linarith

variable {f : Point → ℝ} {B : ℝ}

/-- N18–N19. The sine factor is retained even on coordinate hyperplanes. -/
theorem gradient (hf : Spectral.Finite f) (hi : Isotropic f)
    (ht : NoBLE.Negative (fun x => |f x|) B) (k : Wave) (i : Axis) :
    ‖raw f i k 1‖ ≤ B*slope i k := by
  let g := fun x => multiplier i 1 f x * character k x
  have hs : Summable g := hf.series (by decide : 1 ≤ 2) k i
  have ha : HasSum (fun x => (g x + g (flip i x))/2) (raw f i k 1) := by
    have h := (hs.hasSum.add ((flip i).hasSum_iff.mpr hs.hasSum)).div_const 2
    simpa only [show ((∑' x, g x)+(∑' x, g x))/2 = ∑' x, g x by ring] using! h
  have h1 : ‖raw f i k 1‖ ≤ (∑' x, |f x| * (x i:ℝ)^2)*|Real.sin (k i)| := by
    rw [← ha.tsum_eq,← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm ha.summable.norm).trans
      (ha.summable.norm.tsum_le_tsum (fun x => ?_) ((ht.moment i).mul_right _))
    have he : multiplier i 1 f (flip i x) = -multiplier i 1 f x := by
      have hh : f (flip i x) = f x := hi _ _ _
      simp [multiplier,hh]
    dsimp only [g]
    rw [he,neg_mul,← sub_eq_add_neg,← mul_sub,norm_div,norm_mul,mult_norm,pow_one,
      Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul_of_nonneg_left (reflect k x i) (by positivity : 0 ≤ |(x i:ℝ)| * |f x|)).trans
    rw [← sq_abs]
    exact le_of_eq (by ring)
  exact (h1.trans (mul_le_mul_of_nonneg_right (ht.budget i) (abs_nonneg _))).trans_eq
    (by unfold slope; ring)

end C710.Continuation.Derivative
