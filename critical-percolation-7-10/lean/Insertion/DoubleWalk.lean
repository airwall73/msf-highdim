module

public import Insertion.FirstPair

@[expose] public section


/-! S03, S12 and S14, lines 450–456 and 470–486. The squared
smeared line at z=1 is bounded using two independent even truncations
of the walk. No bootstrap information is needed at the initial point. -/
noncomputable section
namespace C710.HKS.Double

open Diagrams Spread Inversion Numeric MeasureTheory Filter Finset Walk
open scoped Topology ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem add_steps (f : PositiveKernel d) (r t : ℕ) :
    conv (convPow f r) (convPow f t) = convPow f (r+t) := by
  induction t with
  | zero => exact Spread.conv_atom_right _
  | succ t ih =>
    change conv (convPow f r) (conv (convPow f t) f) = conv (convPow f (r+t)) f
    rw [← conv_assoc,ih]

theorem rectangle (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hd : 4 < d) (n m : ℕ) (x : Site d) :
    ∑ i ∈ range (2*n), ∑ j ∈ range (2*m), convPow (positiveStep S) (2+i+j) x ≤
      ENNReal.ofReal (walkIntegral S 2) := by
  let f := fun (i j : ℕ) (k : Frequency d) =>
    (stepSymbol S k : ℂ) ^ (2+i+j) * character (-k) x
  have hi (i j) : Integrable (f i j) (torusMeasure d) := by
    apply Torus.integrable_continuous
    have hc := Torus.step_continuous h.finite
    unfold f character
    fun_prop
  have he (i j) : convPow (positiveStep S) (2+i+j) x =
      ENNReal.ofReal (∫ k, f i j k ∂torusMeasure d).re := (power_representation h _).coeff _
  have hn (i j) : 0 ≤ (∫ k, f i j k ∂torusMeasure d).re :=
    (power_representation h (2+i+j)).nonneg x
  simp only [he,← ENNReal.ofReal_sum_of_nonneg (fun j _ => hn _ j)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg (fun j _ => hn i j))]
  simp only [← Complex.re_sum,← integral_finsetSum _ (fun j _ => hi _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  apply norm_integral_le_of_norm_le (Torus.walk_integrable h.finite hu (h := 2) hd)
  filter_upwards [Torus.almost_everywhere_box d (by omega)] with k hk
  have hg := geometric (Symbol.step_abs_le h.finite ⟨_,hu ⟨0,by omega⟩⟩ k)
    (sub_pos.mp (Symbol.gap_pos h.finite hu hk.1 hk.2))
  have hc : ‖character (-k) x‖ = 1 := by simp [character,Complex.norm_exp]
  simp only [f,← sum_mul,pow_add,← mul_sum,← Complex.ofReal_pow,← Complex.ofReal_sum,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one,abs_pow,sq_abs]
  rw [sq ((1-stepSymbol S k)⁻¹),← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hg n) (sq_nonneg _)) (hg m)
    (abs_nonneg _) (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans (hg n)))

def tail (S : Set (Site d)) (x : Site d) :=
  ∑' i : ℕ, convPow (positiveStep S) (1+i) x

theorem initial_line (h : Admissible S) (hne : S.Nonempty) (hz : z S p = 1) :
    smeared S p ≤ tail S := by
  have hp : (0 : unitInterval) < p := by
    have h0 : 0 < (p : ℝ) := pos_of_mul_pos_right
      (show 0 < (degree S : ℝ) * p by change 0 < z S p; rw [hz]; exact zero_lt_one) (Nat.cast_nonneg _)
    exact h0
  obtain ⟨q, hm, hq, ht⟩ := exists_seq_strictMono_tendsto' hp
  intro x
  have hs : Tendsto (fun i => conv (positiveStep S) (positiveTau S (q i)) x) atTop
      (𝓝 (conv (positiveStep S) (positiveTau S p) x)) := by
    apply Coupling.tsum_tendsto (f := fun i y => positiveStep S y * positiveTau S (q i) (x-y))
      (g := fun y => positiveStep S y * positiveTau S p (x-y))
    · exact fun _ _ hn y => mul_le_mul' le_rfl (Diagrams.tau_mono (hm.monotone hn) _)
    intro y
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
      (Coupling.tau_tendsto S hm.monotone ht (x-y))) (.inr ENNReal.ofReal_ne_top)
  rw [smeared,hz,ENNReal.ofReal_one,one_mul]
  refine le_of_tendsto hs (Eventually.of_forall fun i => ?_)
  have hzi : z S (q i) < 1 := by
    rw [← hz]
    exact mul_lt_mul_of_pos_left (show (q i : ℝ) < p from (hq i).2) (Symbol.card_pos h.finite hne)
  have hh := (ENNReal.tendsto_nat_tsum (fun n => convPow (positiveStep S) (1+n) x)).add
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hzi))
  rw [add_zero] at hh
  apply ge_of_tendsto hh
  exact Eventually.of_forall fun n => by
    simpa only [Spread.pow_one] using finite_domination h hne hzi.le 1 n x

theorem initial_mass (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hd : 4 < d) (hz : z S p = 1) :
    conv (smeared S p) (smeared S p) 0 ≤ ENNReal.ofReal (walkIntegral S 2) := by
  have ht := initial_line h ⟨_,hu ⟨0,by omega⟩⟩ hz
  apply (conv_mono ht ht 0).trans
  have he : conv (tail S) (tail S) 0 =
      ∑' i : ℕ, ∑' j : ℕ, convPow (positiveStep S) (2+i+j) 0 := by
    simp only [conv,tail,← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun i => ?_
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun j => ?_
    rw [show 2+i+j=1+i+(1+j) by omega,← add_steps _ (1+i) (1+j)]
    rfl
  rw [he,ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  simp only [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun m => ?_
  rw [sum_comm]
  apply le_trans _ (rectangle h hu hd n m 0)
  apply le_trans (sum_le_sum (s := range n) fun i _ =>
    sum_le_sum_of_subset (f := fun j => convPow (positiveStep S) (2+i+j) 0)
      (range_mono (by omega : m ≤ 2*m)))
  exact sum_le_sum_of_subset (range_mono (by omega : n ≤ 2*n))

end C710.HKS.Double
