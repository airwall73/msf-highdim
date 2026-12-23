module

public import Insertion.InitialLoss

@[expose] public section


/-! S03 and S12, lines 450–456, 485 and 491–501.
The same two marked steps are available at the initial point for
all three powers, uniformly over the displacement. -/
noncomputable section
namespace C710.HKS.Double
open MeasureTheory Torus Numeric Diagrams Inversion Spread Filter Topology
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem product_limit {u v : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (hu : Monotone u) (hv : Monotone v) (ha : Tendsto u atTop (𝓝 a))
    (hb : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n * v n) atTop (𝓝 (a*b)) := by
  by_cases hx : a = 0
  · have he (n) : u n = 0 := nonpos_iff_eq_zero.mp ((hu.ge_of_tendsto ha n).trans_eq hx)
    simp [he,hx]
  by_cases hy : b = 0
  · have he (n) : v n = 0 := nonpos_iff_eq_zero.mp ((hv.ge_of_tendsto hb n).trans_eq hy)
    simp [he,hy]
  exact ENNReal.Tendsto.mul ha (.inl hx) hb (.inl hy)

theorem power_limit (h : Admissible S) (m : ℕ) (x : Site d) :
    Tendsto (fun n => convPow (trunc S n) m x) atTop (𝓝 (convPow (limitWalk S) m x)) := by
  induction m generalizing x with
  | zero => exact tendsto_const_nhds
  | succ m ih =>
    have hm : Monotone (trunc S) := fun _ _ hij y => increasing h y hij
    have hh (y) : Monotone (fun n => convPow (trunc S n) m y) :=
      fun _ _ hij => pow_mono (hm hij) m y
    refine Coupling.tsum_tendsto
      (f := fun n y => convPow (trunc S n) m y * trunc S n (x-y))
      (g := fun y => convPow (limitWalk S) m y * limitWalk S (x-y)) ?_ ?_
    · exact fun _ _ hij y => mul_le_mul' (hh y hij) (hm hij _)
    exact fun y => product_limit (hh y) (increasing h _) (ih y) (tending h _)

theorem trunc_rep (h : Admissible S) (n m : ℕ) :
    Represents (conv (positiveStep S) (conv (positiveStep S) (convPow (trunc S n) m)))
      (fun k => ((stepSymbol S k ^ 2 * approx S n k ^ m : ℝ) : ℂ)) := by
  induction m with
  | zero =>
    have hs : Summable (stepKernel S) := by
      apply summable_of_ne_finset_zero (s := h.finite.toFinset)
      intro x hx
      simp [stepKernel,show x ∉ S from fun hy => hx (h.finite.mem_toFinset.mpr hy)]
    have hp (x) : 0 ≤ stepKernel S x := by by_cases he : x ∈ S <;> simp [stepKernel,he]
    have ht := (constant_represents.convolve hs hp).convolve hs hp
    simp only [← Walk.real_step h,mul_one] at ht
    simp only [pow_zero,mul_one,sq,Complex.ofReal_mul]
    exact ht
  | succ m ih =>
    have ht := ih.convolve (partial_sum h n) (partial_pos h n)
    change Represents (conv (trunc S n) _) _ at ht
    rw [conv_comm (trunc S n),conv_assoc] at ht
    have he : conv (trunc S n) (conv (positiveStep S) (convPow (trunc S n) m)) =
        conv (positiveStep S) (convPow (trunc S n) (m+1)) := by
      rw [conv_comm,conv_assoc,convPow]
    rw [conv_comm (conv (positiveStep S) (convPow (trunc S n) m)) (trunc S n),he] at ht
    convert ht using 1
    funext k
    rw [partial_mode h,pow_succ]
    push_cast
    ring

theorem trunc_bound (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    {m : ℕ} (hd : 2*m < d) (n : ℕ) (x : Site d) :
    conv (positiveStep S) (conv (positiveStep S) (convPow (trunc S n) m)) x ≤
      ENNReal.ofReal (walkIntegral S m) := by
  rw [(trunc_rep h n m).coeff x]
  apply ENNReal.ofReal_le_ofReal
  refine (Complex.re_le_norm _).trans ?_
  apply norm_integral_le_of_norm_le (walk_integrable h.finite hu hd)
  filter_upwards [almost_everywhere_box d (by omega)] with k hk
  obtain ⟨hp,hm,ht⟩ := approach h ⟨_,hu ⟨0,by omega⟩⟩ k (Symbol.gap_pos h.finite hu hk.1 hk.2)
  have hh : ‖character (-k) x‖ = 1 := by simp [character,Complex.norm_exp]
  rw [norm_mul,hh,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (sq_nonneg _) (pow_nonneg (hp n) _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp n) (hm.ge_of_tendsto ht n) m) (sq_nonneg _)

theorem initial_marked (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hz : z S p = 1) : MarkedBounds S p := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hb : positiveTau S p ≤ limitWalk S :=
    (Deletion.first_step h p).trans ((add_le_add le_rfl
      ((initial_line h hn hz).trans (limit_upper h))).trans (super h))
  intro m _ hm x
  simp only [hz,ENNReal.ofReal_one,one_mul]
  refine (conv_mono le_rfl (conv_mono le_rfl (pow_mono hb m)) x).trans ?_
  refine le_of_tendsto' (step_limit h (step_limit h (power_limit h m)) x) fun n =>
    (trunc_bound h hu (by omega : 2*m < d) n x).trans (ENNReal.ofReal_le_ofReal ?_)
  exact le_mul_of_one_le_left (integral_nonneg h.finite hn _)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))

end C710.HKS.Double
