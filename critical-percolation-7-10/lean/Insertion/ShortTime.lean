module

public import Insertion.Projection

@[expose] public section


/-! A03, lines 859–864 and 872–876. Integrate the constant mode only up to T.
All nonzero grid modes have positive gap. -/
noncomputable section
namespace C710.BallCount.Grid

open Symbol MeasureTheory Finset
open scoped ENNReal

variable {d P : ℕ} [NeZero P] {S : Set (Site d)} {T : ℝ}

theorem mode_pos (hf : S.Finite) (hu : ∀ i, Pi.single i 1 ∈ S)
    {u : Node d P} (h : u ∈ nodes d P) : 0 < 1-stepSymbol S (mode u) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mem_erase.mp h).1
  change u i ≠ 0 at hi
  have hp : 0 < (P:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hv : 0 < ((u i).val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((u i).val_ne_zero.mpr hi)
  have hv' : ((u i).val:ℝ) < P := by exact_mod_cast ZMod.val_lt (u i)
  have hl : 0 < mode u i := by unfold mode; positivity
  have hr : mode u i < 2*Real.pi := by
    rw [mode,div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left hv' (by positivity)
  have hlt : Real.cos (phase (mode u) (Pi.single i 1)) < 1 := by
    rw [phase_unit]
    exact lt_of_le_of_ne (Real.cos_le_one _) (mt
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hr).mp hl.ne')
  rw [sub_pos, step_eq hf, div_lt_iff₀ (card_pos hf ⟨_, hu i⟩), one_mul]
  calc
    _ < ∑ _x ∈ hf.toFinset, (1:ℝ) :=
      sum_lt_sum (fun _ _ => Real.cos_le_one _) ⟨_,hf.mem_toFinset.mpr (hu i),hlt⟩
    _ = _ := by simp [degree,Set.ncard_eq_toFinset_card _ hf]

omit [NeZero P] in
theorem mode_zero (hf : S.Finite) (hne : S.Nonempty) :
    stepSymbol S (mode (0 : Node d P)) = 1 := by
  rw [step_eq hf]
  have hz : mode (0 : Node d P) = 0 := by ext i; simp [mode]
  rw [hz]
  simpa [phase,degree,Set.ncard_eq_toFinset_card _ hf] using div_self (card_pos hf hne).ne'

theorem constant_integral (n : ℕ) (hT : 0 < T) :
    (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (timeWeight n t * heated t 1)) =
      ENNReal.ofReal (timeWeight (n+1) T) := by
  have hi : IntegrableOn (timeWeight n) (Set.Ioc 0 T) := by
    apply Continuous.integrableOn_Icc (f := timeWeight n) (by unfold timeWeight; fun_prop)
      |>.mono_set Set.Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 T)] timeWeight n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := ht.1
    change 0 ≤ t^n / (n.factorial : ℝ)
    positivity
  simp only [heated,sub_self,zero_mul,neg_zero,Real.exp_zero,one_pow,mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  unfold timeWeight
  rw [integral_div,← intervalIntegral.integral_of_le hT.le, integral_pow,
    zero_pow (by omega : n+1 ≠ 0),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    div_div]

def price (j : ℝ) (h : ℕ) := j^2 * (1-j)⁻¹^h

def short (S : Set (Site d)) (P n : ℕ) [NeZero P] (T : ℝ) :=
  ((P:ℝ)^d)⁻¹ * (timeWeight (n+1) T +
    ∑ u ∈ nodes d P, price (stepSymbol S (mode u)) (n+1))

theorem short_time (h : Admissible S) (hne : S.Nonempty) (hu : ∀ i, Pi.single i 1 ∈ S)
    (P n : ℕ) [NeZero P] (hT : 0 < T) :
    (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (timeWeight n t * heat S t)) ≤
      ENNReal.ofReal (short S P n T) := by
  let m := (P:ℝ)^d
  let j := fun u : Node d P => stepSymbol S (mode u)
  let F := fun (u : Node d P) (t : ℝ) => ENNReal.ofReal (timeWeight n t * heated t (j u))
  have hm : 0 < m := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)) _
  have hupp (t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
      ENNReal.ofReal (timeWeight n t * heat S t) ≤
        ENNReal.ofReal m⁻¹ * ∑ u, F u t := by
    have ht' := ht.1
    have hw : 0 ≤ timeWeight n t := by unfold timeWeight; positivity
    have hn (u : Node d P) : 0 ≤ timeWeight n t * heated t (j u) := by
      unfold heated
      positivity
    unfold F
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => hn u),
      ← ENNReal.ofReal_mul (by positivity), ← mul_sum, ← mul_assoc, mul_comm m⁻¹,
      mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((le_inv_mul_iff₀ hm).mpr (projected_heat h hne P ht'.le)) hw)
  have hi (u : Node d P) : Measurable (F u) := by unfold F timeWeight heated; fun_prop
  refine (setLIntegral_mono' measurableSet_Ioc hupp).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum _ (fun u _ => hi u),
    ← add_sum_erase _ _ (mem_univ (0 : Node d P)),short,ENNReal.ofReal_mul (inv_pos.mpr hm).le]
  have hn (u) (hx : u ∈ nodes d P) : 0 ≤ price (j u) (n+1) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (inv_pos.mpr (mode_pos h.finite hu hx)).le _)
  rw [ENNReal.ofReal_add (by unfold timeWeight; positivity) (sum_nonneg hn),
    ENNReal.ofReal_sum_of_nonneg hn]
  refine mul_le_mul_right (add_le_add ?_ (sum_le_sum fun u hx => ?_)) _
  · simp only [F,j,mode_zero h.finite hne,constant_integral n hT, le_refl]
  · rw [price,gamma_mode n (mode_pos h.finite hu hx)]
    exact lintegral_mono_set Set.Ioc_subset_Ioi_self

end C710.BallCount.Grid
