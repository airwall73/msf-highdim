module

public import Insertion.WalkDrop

@[expose] public section


/-! Lines 450–456, 491–501. Lazy approximants in position space.
The least nonnegative walk sum is bounded by the monotone limit
because the limit dominates the first-step recursion. -/
noncomputable section
namespace C710.HKS.Double
open Finset Filter Topology Diagrams Spread Lace
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)}

def partialWalk (S : Set (Site d)) : ℕ → Site d → ℝ
  | 0, _ => 0
  | n+1, x => numerator (partialWalk S n + average S (partialWalk S n)) x / 2

def trunc (S : Set (Site d)) (n : ℕ) (x : Site d) :=
  ENNReal.ofReal (partialWalk S n x)

def limitWalk (S : Set (Site d)) (x : Site d) := ⨆ n, trunc S n x

theorem partial_sum (h : Admissible S) (n : ℕ) : Summable (partialWalk S n) := by
  induction n with
  | zero => exact summable_zero
  | succ n ih =>
    exact (numerator_sum (ih.add (average_summable h.finite ih))).div_const 2

theorem partial_mode (h : Admissible S) (n : ℕ) (l : Frequency d) :
    fourier (partialWalk S n) l = (approx S n l : ℂ) := by
  induction n with
  | zero => simp [fourier,partialWalk,approx]
  | succ n ih =>
    have hs := partial_sum h n
    have ha := average_summable h.finite hs
    let f := partialWalk S n + average S (partialWalk S n)
    have hf : fourier f l = fourier (partialWalk S n) l +
        fourier (stepKernel S) l * fourier (partialWalk S n) l := by
      apply HasSum.tsum_eq
      refine ((summable_series hs l).hasSum.add (average_eq h.finite hs l)).congr_fun fun x => ?_
      simp [f,add_mul]
    have hfs : Summable f := hs.add ha
    have hh := (summable_series (numerator_sum hfs) l).hasSum.div_const (2:ℂ)
    have he : fourier (partialWalk S (n+1)) l = fourier (numerator f) l / 2 := by
      apply HasSum.tsum_eq
      refine hh.congr_fun fun x => ?_
      simp only [partialWalk,Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_eq_mul_div]
      rfl
    rw [he,numerator_eq hfs,hf,ih,← Walk.real_step h,approx]
    push_cast
    ring

theorem average_pos {f : Site d → ℝ} (h : Admissible S) (hp : ∀ x, 0 ≤ f x)
    (x : Site d) : 0 ≤ average S f x := by
  rw [average_sum h.finite]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hp _)

theorem partial_pos (h : Admissible S) (n : ℕ) (x : Site d) : 0 ≤ partialWalk S n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [partialWalk,numerator,Pi.add_apply]
    exact div_nonneg (add_nonneg (by split <;> norm_num)
      (add_nonneg (ih _) (average_pos h ih _))) (by norm_num)

theorem increasing (h : Admissible S) (x : Site d) : Monotone (fun n => trunc S n x) := by
  have hh (n : ℕ) (x : Site d) : partialWalk S n x ≤ partialWalk S (n+1) x := by
    induction n generalizing x with
    | zero => exact partial_pos h 1 x
    | succ n ih =>
      change numerator (partialWalk S n + average S (partialWalk S n)) x / 2 ≤
        numerator (partialWalk S (n+1) + average S (partialWalk S (n+1))) x / 2
      rw [numerator,numerator,Pi.add_apply,Pi.add_apply]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add le_rfl
      apply add_le_add (ih x)
      rw [average_sum h.finite,average_sum h.finite]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => ih _) (by positivity)
  exact monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (hh n x)

theorem tending (h : Admissible S) (x : Site d) :
    Tendsto (fun n => trunc S n x) atTop (𝓝 (limitWalk S x)) :=
  tendsto_atTop_iSup (increasing h x)

theorem step_limit (h : Admissible S) {f : ℕ → PositiveKernel d} {g : PositiveKernel d}
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : Site d) :
    Tendsto (fun n => conv (positiveStep S) (f n) x) atTop (𝓝 (conv (positiveStep S) g x)) := by
  have he (u : PositiveKernel d) : conv (positiveStep S) u x =
      ∑ y ∈ h.finite.toFinset, positiveStep S y * u (x-y) := by
    apply tsum_eq_sum
    intro y hy
    simp [positiveStep,stepKernel,show y ∉ S from fun hy' => hy (h.finite.mem_toFinset.mpr hy')]
  simp only [he]
  exact tendsto_finsetSum _ fun _ _ =>
    ENNReal.Tendsto.const_mul (ht _) (.inr ENNReal.ofReal_ne_top)

theorem recurrence (h : Admissible S) (n : ℕ) (x : Site d) :
    trunc S n x + (atom d x + conv (positiveStep S) (trunc S n) x) =
      trunc S (n+1) x + trunc S (n+1) x := by
  have ht := partial_pos h n
  have he : conv (positiveStep S) (trunc S n) x =
      ENNReal.ofReal (average S (partialWalk S n) x) := by
    rw [conv,average_sum h.finite,tsum_eq_sum (s := h.finite.toFinset),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun _ _ => ht _),mul_sum]
    · refine sum_congr rfl fun y hy => ?_
      rw [positiveStep,stepKernel,Set.indicator_of_mem (h.finite.mem_toFinset.mp hy)]
      rfl
    · intro y hy
      simp [positiveStep,stepKernel,show y ∉ S from fun hy' => hy (h.finite.mem_toFinset.mpr hy')]
  have hd : atom d x = ENNReal.ofReal (if x = 0 then 1 else 0 : ℝ) := by
    unfold atom; split <;> simp
  have ha := average_pos h ht x
  have hb : 0 ≤ (if x = 0 then 1 else 0 : ℝ) := by split <;> norm_num
  rw [he,hd,← ENNReal.ofReal_add hb ha,trunc,trunc,← ENNReal.ofReal_add (ht x) (add_nonneg hb ha),
    ← ENNReal.ofReal_add (partial_pos h _ _) (partial_pos h _ _),partialWalk,numerator,Pi.add_apply]
  congr 1
  ring

theorem super (h : Admissible S) : atom d + conv (positiveStep S) (limitWalk S) ≤ limitWalk S := by
  intro x
  by_cases hx : limitWalk S x = ⊤
  · rw [hx]; exact le_top
  have ht := (tending h x).comp (tendsto_add_atTop_nat 1)
  apply ENNReal.le_of_add_le_add_left hx
  refine le_of_tendsto_of_tendsto' ((tending h x).add
    (tendsto_const_nhds.add (step_limit h (tending h) x))) (ht.add ht) ?_
  exact fun n => (recurrence h n x).le

end C710.HKS.Double
