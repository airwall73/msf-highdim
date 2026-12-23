module

public import Insertion.Grid
public import Insertion.Heat
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section


/-! A03, lines 872–876. The projected walk also counts displacements
that vanish only modulo the period. -/
noncomputable section
namespace C710.BallCount.Grid

open MeasureTheory Finset
open scoped Classical

variable {d P : ℕ} [NeZero P] {S : Set (Site d)}

def residue (x : Site d) : Node d P →+ ZMod P where
  toFun u := ∑ i, u i * x i
  map_zero' := by simp
  map_add' := by intros; simp [add_mul,sum_add_distrib]

theorem char_grid (x : Site d) (u : Node d P) :
    character (mode u) x = ZMod.stdAddChar (residue x u) := by
  have he : residue x u = ((∑ i, ((u i).val : ℤ) * x i : ℤ) : ZMod P) := by
    simp [residue]
  rw [he, ZMod.stdAddChar_coe,character,Complex.ofReal_sum,mul_sum,Int.cast_sum,
    mul_sum,sum_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold mode
  push_cast
  ring

theorem char_mean (P : ℕ) [NeZero P] (x : Site d) :
    (P : ℝ)^d * (∫ k, (character k x).re ∂torusMeasure d) ≤
      ∑ u : Node d P, (character (mode u) x).re := by
  by_cases hx : x = 0
  · simp [hx, character, ZMod.card]
  have hi : Integrable (fun k => character k x) (torusMeasure d) := by
    apply Torus.integrable_continuous
    unfold character
    fun_prop
  have he : (∫ k, (character k x).re ∂torusMeasure d) = 0 := by
    have h := integral_re hi
    rw [Torus.integral_character hx] at h
    exact h
  let A := ZMod.stdAddChar.compAddMonoidHom (residue x (P := P))
  rw [he, mul_zero, ← Complex.re_sum]
  have he' (u : Node d P) : character (mode u) x = A u := char_grid _ _
  simp_rw [he']
  rw [AddChar.sum_eq_ite]
  split
  · rw [Complex.natCast_re]
    positivity
  · simp

theorem phase_word {n : ℕ} (k : Frequency d) (x : Fin n → Site d) :
    (∏ i, character k (x i)) = character k (∑ i, x i) := by
  unfold character
  rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum]
  simp only [Finset.sum_apply,Int.cast_sum,Finset.mul_sum]
  rw [sum_comm]

theorem expansion (h : Admissible S) (n : ℕ) (k : Frequency d) :
    stepSymbol S k ^ n =
      ((degree S : ℝ)⁻¹)^n * ∑ x ∈ Fintype.piFinset (fun _ : Fin n => h.finite.toFinset),
        (character k (∑ i, x i)).re := by
  have he : (stepSymbol S k : ℂ) =
      ((degree S : ℝ)⁻¹ : ℂ) * ∑ x ∈ h.finite.toFinset, character k x := by
    rw [Walk.real_step h,fourier,tsum_eq_sum (s := h.finite.toFinset),mul_sum]
    · refine sum_congr rfl fun x hx => ?_
      simp [stepKernel,h.finite.mem_toFinset.mp hx]
    intro x hx
    have ht : x ∉ S := mt h.finite.mem_toFinset.mpr hx
    simp [stepKernel,ht]
  have hp := congrArg (fun a : ℂ => (a^n).re) he
  rw [mul_pow,sum_pow'] at hp
  simp only [phase_word, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.re_sum] at hp
  exact hp

/-- A03, ordinary n-step returns. -/
theorem projected (h : Admissible S) (n P : ℕ) [NeZero P] :
    (P : ℝ)^d * (∫ k, stepSymbol S k ^ n ∂torusMeasure d) ≤
      ∑ u : Node d P, stepSymbol S (mode u) ^ n := by
  simp_rw [expansion h n]
  rw [integral_const_mul,integral_finsetSum,← mul_sum, sum_comm (s := univ),
    mul_left_comm,mul_sum]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun x _ => char_mean _ _
  · intro x _
    apply Torus.integrable_continuous
    unfold character
    fun_prop

/-- A03, lines 872–876. The Poisson mixtures have the same comparison. -/
theorem projected_heat (h : Admissible S) (hne : S.Nonempty) (P : ℕ) [NeZero P]
    {t : ℝ} (ht : 0 ≤ t) :
    (P : ℝ)^d * heat S t ≤
      ∑ u : Node d P, heated t (stepSymbol S (mode u)) := by
  have hs := (poisson_return h hne ht).mul_left ((P:ℝ)^d)
  have hg := hasSum_sum (s := univ)
    (f := fun (u : Node d P) (n : ℕ) => probability t n * stepSymbol S (mode u) ^ (2+n))
    (a := fun u => heated t (stepSymbol S (mode u))) (fun _ _ => poisson _ _)
  refine hasSum_le (fun n => ?_) hs hg
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (projected h (2+n) P) (by
    unfold probability timeWeight
    positivity)

end C710.BallCount.Grid
