module

public import Insertion.ShiftedPair

@[expose] public section


/-! S12 and S14, lines 450–456, 491–501.
The positive pairing at the origin lets a one-sided polynomial
bound pay for a translated pairing at twice the original cost. -/
noncomputable section
namespace C710.HKS.Double
open MeasureTheory Torus Numeric Diagrams Inversion Spread Filter Topology Criterion
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem abs_integral {f g : Frequency d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d))
    (h0 : 0 ≤ ∫ l, f l ∂torusMeasure d) (hp : 0 ≤ᵐ[torusMeasure d] g)
    (hu : f ≤ᵐ[torusMeasure d] g) :
    (∫ l, |f l| ∂torusMeasure d) ≤ 2 * ∫ l, g l ∂torusMeasure d := by
  have ht : (∫ l, |f l| ∂torusMeasure d) + (∫ l, f l ∂torusMeasure d) ≤
      2 * ∫ l, g l ∂torusMeasure d := by
    rw [← integral_add hf.abs hf,← integral_const_mul]
    refine integral_mono_ae (hf.abs.add hf) (hg.const_mul _) ?_
    filter_upwards [hp,hu] with l hl hh
    change 0 ≤ g l at hl
    change f l ≤ g l at hh
    rcases le_total 0 (f l) with h|h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  exact (le_add_of_nonneg_right h0).trans ht

theorem walk_absolute (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (n : ℕ) (k : Frequency d) :
    (∫ l, |stepSymbol S l ^ 2 * approx S n l * drop (approx S n) k l| ∂torusMeasure d) ≤
      2 * (walkIntegral S 3 * (1-stepSymbol S k)) := by
  let f := fun l => stepSymbol S l ^ 2 * approx S n l * drop (approx S n) k l
  have hc : Continuous (approx S n) := by simpa using (Below.one.walk h 0 n).right
  have hs := step_continuous h.finite
  have hf : Integrable f (torusMeasure d) := by
    apply integrable_continuous
    unfold f drop
    fun_prop
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hg := sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hn k)).2
  unfold walkIntegral
  rw [← integral_mul_const]
  refine abs_integral hf ((walk_integrable h.finite hu (h := 3) (by omega)).mul_const _)
    ?_ ?_ (walk_drop_ae hd h hu n k)
  · have hr := represented h (partial_sum h n) (partial_pos h n) (partial_mode h n)
    have ht : Summable (fun x => partialWalk S n x * weight k x) :=
      (Angular.loss_sum (partial_sum h n) k).summable
    have hi := (hr.convolve ht (fun x =>
      mul_nonneg (partial_pos h n x) (weight_nonneg _ _))).nonneg 0
    have hz (l : Frequency d) : character (-l) 0 = 1 := by simp [character]
    simp only [inverseCoeff,hz,mul_one,weighted_mode (partial_sum h n) (partial_mode h n),
      ← Complex.ofReal_mul, integral_complex_ofReal,Complex.ofReal_re] at hi
    simpa only [f,mul_comm (drop _ _ _)] using hi
  · filter_upwards [regular_shift hd h hu 0] with l hl
    rw [add_zero] at hl
    change 0 ≤ stepSymbol S l ^ 2 * ((1-stepSymbol S l)⁻¹)^3 * (1-stepSymbol S k)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr hl.le) _)) hg

def lost (k : Frequency d) (T : PositiveKernel d) (x : Site d) :=
  T x * ENNReal.ofReal (weight k x)

theorem walk_shift (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (k : Frequency d) (z : Site d) :
    conv (lost k (limitWalk S)) (conv (positiveStep S) (conv (positiveStep S) (limitWalk S))) z ≤
      ENNReal.ofReal (2 * (walkIntegral S 3 * (1-stepSymbol S k))) := by
  let A := fun f => conv (positiveStep S) (conv (positiveStep S) f)
  have ht := step_limit h (step_limit h (tending h))
  have hm : Monotone (trunc S) := fun _ _ hij y => increasing h y hij
  have ha : Monotone (fun i => A (trunc S i)) :=
    fun _ _ hij => conv_mono le_rfl (conv_mono le_rfl (hm hij))
  have hw : Monotone (fun i => lost k (trunc S i)) :=
    fun _ _ hij x => mul_le_mul_left (hm hij x) _
  have hl : Tendsto (fun n => conv (lost k (trunc S n)) (A (trunc S n)) z)
      atTop (𝓝 (conv (lost k (limitWalk S)) (A (limitWalk S)) z)) := by
    refine Coupling.tsum_tendsto
      (f := fun n x => lost k (trunc S n) x * A (trunc S n) (z-x))
      (g := fun x => lost k (limitWalk S) x * A (limitWalk S) (z-x)) ?_ ?_
    · exact fun _ _ hij y => mul_le_mul' (hw hij _) (ha hij _)
    exact fun y => product_limit (fun _ _ hij => hw hij y) (fun _ _ hij => ha hij (z-y))
      (ENNReal.Tendsto.mul_const (tending h y) (.inr ENNReal.ofReal_ne_top)) (ht _)
  apply le_of_tendsto' hl
  intro n
  have hr := represented h (partial_sum h n) (partial_pos h n) (partial_mode h n)
  exact (shifted (partial_sum h n) (partial_pos h n) (partial_mode h n) hr k z).trans
    (ENNReal.ofReal_le_ofReal (walk_absolute hd h hu n k))

end C710.HKS.Double
