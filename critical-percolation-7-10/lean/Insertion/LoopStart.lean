module

public import Insertion.LazyAngle

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Uniform quadratic bounds for the initial approximations. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}

open Lace Spread

theorem lazy_mark (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hk : k ∈ torusBox d) (hk0 : k ≠ 0) (n : ℕ) :
    Control (fourier (fun i => partialWalk S n i * weight k i)) (2601*(1-stepSymbol S k)^3) := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  apply control_mix k 0 hd h hu hc (continuous_fourier
    (Angular.loss_sum (partial_sum h n) k).summable) hk hk0
  intro l hl
  change ‖fourier (fun i => partialWalk S n i * weight k i) l‖ ≤ _
  rw [weighted_mode (partial_sum h n) (partial_mode h n),Complex.norm_real,Real.norm_eq_abs,add_zero]
  apply (lazy_bound h hn l hl n).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl.2.2.1.le
  unfold mix
  linarith only [sq_nonneg (green S l-green S (l+k)),sq_nonneg (green S l-green S (l-k)),
    sq_nonneg (green S l),sq_nonneg (green S (l+k)),sq_nonneg (green S (l-k))]

theorem lazy_quad (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hk : k ∈ torusBox d) (hk0 : k ≠ 0) (n : ℕ) :
    let X := conv (positiveStep S) (trunc S n)
    Quadratic X (conv (trunc S n) X) (lost k (trunc S n)) (ENNReal.ofReal (1-stepSymbol S k)) := by
  have ht := partial_pos h n
  have he : conv (positiveStep S) (trunc S n) = pos (average S (partialWalk S n)) := by
    funext x
    unfold pos
    rw [conv,average_sum h.finite,tsum_eq_sum (s := h.finite.toFinset),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun _ _ => ht _),mul_sum]
    · refine sum_congr rfl fun y hy => ?_
      rw [positiveStep,stepKernel,Set.indicator_of_mem (h.finite.mem_toFinset.mp hy)]
      rfl
    · intro y hy
      simp [positiveStep,stepKernel,show y ∉ S from fun hy' => hy (h.finite.mem_toFinset.mpr hy')]
  have hx : lost k (trunc S n) = pos (fun i => partialWalk S n i * weight k i) := by
    funext i
    simp only [pos,lost,trunc,ENNReal.ofReal_mul (ht _)]
  have ha (x) : 0 ≤ average S (partialWalk S n) x := by
    rw [average_sum h.finite]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => ht _)
  dsimp only
  rw [hx,he]
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hp := partial_sum h n
  refine quadratic hd h hu hc (Symbol.gap_pos h.finite hu hk hk0).le
    (average_summable h.finite hp) ha hp ht (Angular.loss_sum hp k).summable
    (fun i => mul_nonneg (ht i) (weight_nonneg k i)) ?_ ?_ (lazy_mark hd h hu hc hk hk0 n)
  · intro l hl
    obtain ⟨h0,hm,hg⟩ := approach h hn l hl
    have he' : fourier (average S (partialWalk S n)) l =
        fourier (stepKernel S) l * fourier (partialWalk S n) l := (average_eq h.finite hp l).tsum_eq
    rw [he',← Walk.real_step h,partial_mode h,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h0 n)]
    exact mul_le_mul (by linarith [abs_nonneg (stepSymbol S l)]) (hm.ge_of_tendsto hg n)
      (h0 n) (by positivity)
  intro l hl
  obtain ⟨h0,hm,hg⟩ := approach h hn l hl
  rw [partial_mode h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 n)]
  linarith [h0 n,hm.ge_of_tendsto hg n]

end C710.HKS.Gap
