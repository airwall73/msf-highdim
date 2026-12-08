import MSF10.Summability

/-! Monotone convergence of the convolution powers at criticality.

The assembly needs one fact about the value at `p_c`: a bound that holds at every
`q < p_c` also holds at `p_c`, because the powers increase to the critical one. This module
records that passage in a form the triangle modules can use. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

open private econv econv_comm econv_assoc econv_delta_right econv_ofReal cpow_summable
  conv_nonneg from MSF10.OdeBlock
open private tau_param_mono tau_nonneg from MSF10.Subcritical
open private approachCritical approachCritical_mem approachCritical_mono
  approachCritical_tendsto tau_tendsto_critical from MSF10.Summability

/-- The `ENNReal`-valued convolution power, which is the one that behaves well at
criticality because it never silently returns zero. -/
def positivePower (p : ℝ) : ℕ → Site dd → ℝ≥0∞
  | 0 => ENNReal.ofReal ∘ Jpow 0
  | n + 1 => econv (positivePower p n) (ENNReal.ofReal ∘ tau p)

theorem positivePower_one (p : ℝ) : positivePower p 1 = ENNReal.ofReal ∘ tau p := by
  rw [positivePower, positivePower, econv_comm, econv_delta_right]

theorem positivePower_of_summable {p : ℝ} (hτ : Summable (tau p)) (n : ℕ) :
    positivePower p n = ENNReal.ofReal ∘ cpow (tau p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hPower := cpow_summable hτ (tau_nonneg p) n
    rw [positivePower, ih, econv_ofReal hPower.1 hτ hPower.2 (tau_nonneg p), cpow]

theorem positivePower_mono {p q : ℝ} (hpq : p ≤ q) (n : ℕ) :
    positivePower p n ≤ positivePower q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro a
    exact ENNReal.tsum_le_tsum fun x =>
      mul_le_mul' (ih (a - x)) (ENNReal.ofReal_le_ofReal (tau_param_mono hpq x))

private theorem econv_iSup (f g : ℕ → Site dd → ℝ≥0∞) (hf : Monotone f) (hg : Monotone g)
    (a : Site dd) : econv (⨆ i, f i) (⨆ i, g i) a = ⨆ i, econv (f i) (g i) a := by
  simp only [econv, ← lintegral_count]
  rw [← lintegral_iSup (f := fun i x => f i (a - x) * g i x) (fun _ => Measurable.of_discrete)
    (fun i j hij x => mul_le_mul' (hf hij (a - x)) (hg hij x))]
  apply lintegral_congr
  intro x
  simp only [iSup_apply]
  rw [ENNReal.iSup_mul]
  simp_rw [ENNReal.mul_iSup]
  refine le_antisymm (iSup_le fun i => iSup_le fun j => ?_) (iSup_le fun i => ?_)
  · exact (mul_le_mul' (hf (le_max_left i j) (a - x)) (hg (le_max_right i j) x)).trans
      (le_iSup (fun n => f n (a - x) * g n x) (max i j))
  · exact le_iSup_of_le i (le_iSup (fun j => f i (a - x) * g j x) i)

/-- [PROVED] The `ENNReal` powers increase to the critical power, by monotone convergence
of the two-point function along `approachCritical`. -/
theorem positivePower_critical (hpc : pTwo < pc) (n : ℕ) :
    positivePower pc n = ⨆ i, positivePower (approachCritical pTwo i) n := by
  have hMono := approachCritical_mono hpc.le
  have hTauMono : Monotone (fun i => ENNReal.ofReal ∘ tau (approachCritical pTwo i)) :=
    fun _ _ hij x => ENNReal.ofReal_le_ofReal (tau_param_mono (hMono hij) x)
  have hTau : ENNReal.ofReal ∘ tau pc = ⨆ i, ENNReal.ofReal ∘ tau (approachCritical pTwo i) := by
    funext x
    rw [iSup_apply]
    have hLimit := tau_tendsto_critical hMono (fun i => (approachCritical_mem hpc i).2.le)
      (approachCritical_tendsto pTwo) x
    exact tendsto_nhds_unique (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLimit)
      (tendsto_atTop_iSup (fun _ _ hij => hTauMono hij x))
  induction n with
  | zero => simp [positivePower]
  | succ n ih =>
    funext x
    simp only [positivePower, iSup_apply]
    rw [ih, hTau, econv_iSup _ _ (fun _ _ hij => positivePower_mono (hMono hij) n) hTauMono]

/-- [PROVED] From the first step on, the approach sequence is strictly above its starting
point. (At `n = 0` it equals that point.) -/
theorem approachCritical_gt {p : ℝ} (hp : p < pc) {n : ℕ} (hn : n ≠ 0) :
    p < approachCritical p n := by
  have hpos : (0 : ℝ) < pc - p := sub_pos.mpr hp
  have hpow : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn
  have hdef : approachCritical p n = pc - (pc - p) * (1 / 2 : ℝ) ^ n := rfl
  rw [hdef]
  nlinarith only [hpos, hpow]
/-- The real convolution power of a nonnegative kernel is nonnegative. -/
theorem cpow_nonneg_of_nonneg {f : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
    ∀ x, 0 ≤ cpow f n x := by
  induction n with
  | zero =>
    intro x
    simp only [cpow]
    split <;> norm_num
  | succ n ih =>
    intro x
    exact conv_nonneg ih hf x

private theorem ofReal_conv_le_econv {f g : Site dd → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) (a : Site dd) :
    ENNReal.ofReal (conv f g a) ≤ econv (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) a := by
  by_cases hs : Summable (fun y => f (a - y) * g y)
  · rw [show conv f g a = ∑' y, f (a - y) * g y from rfl,
      ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf _) (hg y)) hs]
    show (∑' y, ENNReal.ofReal (f (a - y) * g y)) ≤
      ∑' y, ENNReal.ofReal (f (a - y)) * ENNReal.ofReal (g y)
    apply ENNReal.tsum_le_tsum
    intro y
    exact le_of_eq (ENNReal.ofReal_mul (hf (a - y)))
  · rw [show conv f g a = ∑' y, f (a - y) * g y from rfl,
      tsum_eq_zero_of_not_summable hs]
    simp

/-- [PROVED] The real power never exceeds the `ENNReal` power. This is what lets the
critical value be bounded without knowing that the real power is finite there. -/
theorem ofReal_cpow_le_positivePower (n : ℕ) (x : Site dd) :
    ENNReal.ofReal (cpow (tau pc) n x) ≤ positivePower pc n x := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 0 <;> simp [cpow, positivePower, Jpow, h]
  | succ n ih =>
    exact (ofReal_conv_le_econv (cpow_nonneg_of_nonneg (tau_nonneg pc) n) (tau_nonneg pc) x).trans
      (ENNReal.tsum_le_tsum fun y => mul_le_mul' (ih (x - y)) le_rfl)

/-- [PROVED] The passage to criticality: a bound that holds at every subcritical parameter
of the `approachCritical` sequence holds at `p_c`. -/
theorem cpow_tau_critical_le {n : ℕ} (hpc : pTwo < pc) {R : ℝ} (hR : 0 ≤ R) (x : Site dd)
    (h : ∀ i, cpow (tau (approachCritical pTwo i)) n x ≤ R) :
    cpow (tau pc) n x ≤ R := by
  have h1 : ENNReal.ofReal (cpow (tau pc) n x) ≤ positivePower pc n x :=
    ofReal_cpow_le_positivePower n x
  rw [positivePower_critical hpc n, iSup_apply] at h1
  have h2 : (⨆ i, positivePower (approachCritical pTwo i) n x) ≤ ENNReal.ofReal R := by
    refine iSup_le fun i => ?_
    have hmem := approachCritical_mem hpc i
    have hp0 : (0 : ℝ) < pTwo := by norm_num [pTwo]
    have hsum : Summable (tau (approachCritical pTwo i)) :=
      subcritical_tau_summable ⟨hp0.trans_le hmem.1, hmem.2⟩
    rw [positivePower_of_summable hsum n]
    exact ENNReal.ofReal_le_ofReal (h i)
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp (h1.trans h2)

end MSF10
