module

public import C710.Proofs.HausdorffYoung

@[expose] public section


/-! Sequence interpolation at the exact exponent of §2.4. -/
noncomputable section
namespace C710.Deconvolution
open MeasureTheory Finset Filter Topology Lace

variable {d j : ℕ} {s : ℝ} {f : Site d → ℝ}

def cost (s : ℝ) (j : ℕ) := (2/5 : ℝ) * ((j:ℝ)-9/4) / (s-9/4)
def exponent (s : ℝ) (j : ℕ) := (cost s j)⁻¹
def inputPower (s : ℝ) (j : ℕ) := (1-cost s j)⁻¹

/-- D04, lines 348–353. These are genuine dual exponents throughout
the closed range 3 ≤ j ≤ s, including j = s. -/
theorem cost_bounds (hj : 3 ≤ j) (hs : (j:ℝ) ≤ s) :
    0 < cost s j ∧ cost s j ≤ 2/5 ∧ 2 < exponent s j ∧
    0 < inputPower s j ∧ exponent s j * cost s j = 1 ∧ inputPower s j * (1-cost s j) = 1 := by
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
  have h : 0 < cost s j := div_pos (by linarith) (by linarith)
  have ht : cost s j ≤ 2/5 := (div_le_iff₀ (by linarith : 0 < s-9/4)).mpr (by linarith)
  have ht' : 0 < 1-cost s j := by linarith
  exact ⟨h,ht,(lt_inv_comm₀ (by norm_num) h).mpr (by linarith),inv_pos.mpr ht',
    inv_mul_cancel₀ h.ne',inv_mul_cancel₀ ht'.ne'⟩

theorem scalar_interpolation (hj : 3 ≤ j) (hs : (j:ℝ) ≤ s)
    {X y : ℝ} (hX : 0 < X) (hy : 0 ≤ y) :
    (X ^ j * y) ^ inputPower s j ≤ X ^ (9/4 : ℝ) * y + (X ^ s * y) ^ (5/3 : ℝ) := by
  obtain ⟨hr,hb,_,hp,_,he⟩ := cost_bounds hj hs
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
  let a := inputPower s j * (1-5/2*cost s j)
  let b := inputPower s j * (3/2*cost s j)
  have ha : 0 ≤ a := mul_nonneg hp.le (by linarith)
  have hb' : 0 ≤ b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; linarith
  have hr' : cost s j * (s-9/4) = 2/5*((j:ℝ)-9/4) :=
    div_mul_cancel₀ _ (by linarith)
  have hjp : (9/4)*a + s*((5/3)*b) = j * inputPower s j := by
    unfold a b
    linear_combination 5/2 * inputPower s j * hr'
  have hyp : a + 5/3*b = inputPower s j := by unfold a b; ring
  let M := X ^ (9/4 : ℝ) * y
  let W := (X ^ s * y) ^ (5/3 : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  calc
    _ = M ^ a * W ^ b := by
      unfold M W
      rw [← Real.rpow_mul (by positivity : 0 ≤ X ^ s * y),
        Real.mul_rpow (by positivity) hy, Real.mul_rpow (by positivity) hy,
        Real.mul_rpow (by positivity) hy, mul_mul_mul_comm ((X ^ (9/4:ℝ)) ^ a)]
      rw [← Real.rpow_mul hX.le,← Real.rpow_mul hX.le,← Real.rpow_add hX,
        hjp,← Real.rpow_add' hy (by rw [hyp]; exact hp.ne'),hyp,
        Real.rpow_natCast_mul hX.le]
    _ ≤ (M+W)^a * (M+W)^b :=
      mul_le_mul (Real.rpow_le_rpow hm (le_add_of_nonneg_right hw) ha)
        (Real.rpow_le_rpow hw (le_add_of_nonneg_left hm) hb') (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add' (add_nonneg hm hw) (by rw [hab];norm_num),hab,Real.rpow_one]

/-- D04, lines 348–353. A single summable majorant for all directions,
obtained by interpolating the two weighted sequence norms. -/
theorem multiplier_summable (hj : 3 ≤ j) (hs : (j:ℝ) ≤ s) (hm : Moment f (9/4) 1)
    (hw : weightedLp f s) (i : Fin d) :
    Summable fun x => ‖multiplier i j f x‖ ^ inputPower s j := by
  have hu : Moment f s (5/3) := moment_lp.mpr hw
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((moment_one.mp hm).add hu)
  intro x
  refine le_trans ?_ (scalar_interpolation hj hs (bracket_pos x) (abs_nonneg (f x)))
  apply Real.rpow_le_rpow (norm_nonneg _) _ (cost_bounds hj hs).2.2.2.1.le
  rw [multiplier,norm_mul,norm_pow,norm_mul,Complex.norm_I,one_mul,
    ← Complex.ofReal_intCast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (show |(x i:ℝ)| ≤ bracket x by
      rw [← Int.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_left zero_le_one)) _) (abs_nonneg _)

/-- D05, lines 354–355. Unconditional top derivative estimate. -/
theorem top_bound {m : ℕ} {L : ℝ} (hs : 0 ≤ s) (hm : s < m) (hL : 0 ≤ L)
    (i : Fin d) (hf : weightedLp f s) :
    fiveHalves (series (box d L) (multiplier i m f)) ≤
      L ^ ((m:ℝ)-s) * (∑' x, |bracket x ^ s * f x| ^ (5/3 : ℝ)) ^ (3/5 : ℝ) :=
  (HY.five_thirds d _ _).trans (truncated_weight hs hm hL i hf)

end C710.Deconvolution
