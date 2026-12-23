module

public import C710.Proofs.Trinomial
public import C710.Proofs.Comparison
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-! Truncate the positive cubic-lattice majorants at 4096 as in Appendix A.2. -/

noncomputable section
namespace C710.Cube

open Numeric Filter MeasureTheory
open scoped ENNReal Topology

def coeff (j n : ℕ) : ℝ := Nat.choose (n + j - 1) (j - 1)

def signedTerm (d j n : ℕ) : ℝ :=
  coeff j n * (returnProb (n + 2) ^ d - 2 * a d * returnProb (n + 1) ^ d +
    a d ^ 2 * returnProb n ^ d)

def majorTerm (d j n : ℕ) : ℝ :=
  coeff j n * (returnProb (n + 2) ^ d + a d ^ 2 * returnProb n ^ d)

/-- A17, lines 910–916. The required series representation, including convergence.
Identifying the integral with this series requires the separate Fourier expansion. -/
def Expansion (d j : ℕ) : Prop :=
  ∃ b, HasSum (signedTerm d j) b ∧
    walkIntegral (cubeSteps d) j = (1 - a d) ^ ((j : ℤ) - 2) * b

/-- A19, line 915. The return estimate needed for truncation. Its analytic proof
uses the curvature of the one-dimensional characteristic function. -/
def Decay : Prop := ∀ n : ℕ, 4 ≤ n → returnProb n ≤ 1 / (2 * Real.sqrt n)

theorem major_nonneg (d j n : ℕ) : 0 ≤ majorTerm d j n := by
  have h1 := (return_bounds (n + 2)).1
  have h0 := (return_bounds n).1
  unfold majorTerm coeff
  positivity

/-- A20, line 916. Dropping the negative term increases every partial sum. -/
theorem drop_negative {d j : ℕ} (hd : 7 ≤ d) (h : Expansion d j) : PositiveEstimate d j := by
  obtain ⟨b, hs, he⟩ := h
  have ha : 0 < 1 - a d := lt_of_lt_of_le (by norm_num [a] : 0 < 1 - a 7)
    (sub_le_sub_left (a_le hd) _)
  have hl (n) : signedTerm d j n ≤ majorTerm d j n := by
    have h0 := (return_bounds (n + 1)).1
    have had : 0 ≤ a d := by unfold a; positivity
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (sub_le_self _ (by positivity : 0 ≤ 2 * a d * returnProb (n + 1) ^ d)) _)
      (Nat.cast_nonneg _)
  unfold PositiveEstimate
  rw [he, ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ?_
  apply le_of_tendsto (ENNReal.tendsto_ofReal hs.tendsto_sum_nat)
  refine Eventually.of_forall fun n => ?_
  apply (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hl i))).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => major_nonneg d j i)]
  exact ENNReal.sum_le_tsum _

/-- For n > 4096 bound each (n+i) by n(1+i/4096). -/
def binomialFactor (j : ℕ) : ℝ :=
  if j = 1 then 1 else if j = 2 then 1 + 1 / 4096 else
    (1 + 1 / 4096) * (1 + 2 / 4096) / 2

def tailConstant (d j : ℕ) : ℝ := binomialFactor j * ((1 + a d ^ 2) / 2 ^ d)
def exponent (d j : ℕ) : ℝ := (j : ℝ) - 1 - (d : ℝ) / 2

theorem factor_pos (j : ℕ) : 0 < binomialFactor j := by
  unfold binomialFactor
  split_ifs <;> norm_num

theorem constant_pos (d j : ℕ) : 0 < tailConstant d j :=
  mul_pos (factor_pos _) (by positivity)

theorem coeff_bound {j n : ℕ} (hl : 1 ≤ j) (hu : j ≤ 3) (hn : 4096 < n) :
    coeff j n ≤ binomialFactor j * (n : ℝ) ^ (j - 1) := by
  have hn' : (4096 : ℝ) < n := by exact_mod_cast hn
  interval_cases j
  · simp [coeff, binomialFactor]
  · norm_num [coeff, binomialFactor, show n + 2 - 1 = n + 1 by omega]
    linarith
  · simp only [coeff, show n + 3 - 1 = n + 2 by omega, show 3 - 1 = (2 : ℕ) from rfl,
      Nat.cast_choose_two]
    norm_num [binomialFactor]
    nlinarith [mul_pos (sub_pos.mpr hn') (show 0 < (n : ℝ) by linarith)]

theorem return_term_le (hA19 : Decay) (d : ℕ) {n : ℕ} (hn : 4096 < n) (i : ℕ) :
    returnProb (n + i) ^ d ≤ 1 / (2 ^ d * (n : ℝ) ^ ((d : ℝ) / 2)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : returnProb (n + i) ≤ 1 / (2 * Real.sqrt n) := by
    refine (hA19 _ (by omega)).trans ?_
    gcongr
    omega
  apply (pow_le_pow_left₀ (return_bounds _).1 hb d).trans
  rw [div_pow, one_pow, mul_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hp.le, show (1 : ℝ) / 2 * d = (d : ℝ) / 2 by ring]

/-- A20, lines 914–916. Explicit C n^(j−1−d/2) bound on each omitted term. -/
theorem major_bound (hA19 : Decay) (d : ℕ) {j n : ℕ}
    (hl : 1 ≤ j) (hu : j ≤ 3) (hn : 4096 < n) :
    majorTerm d j n ≤ tailConstant d j * (n : ℝ) ^ exponent d j := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h0 := (return_bounds n).1
  have h1 := (return_bounds (n + 2)).1
  have hf := factor_pos j
  refine (mul_le_mul (coeff_bound hl hu hn)
    (add_le_add (return_term_le hA19 d hn 2)
      (mul_le_mul_of_nonneg_left (return_term_le hA19 d hn 0) (sq_nonneg (a d))))
    (by positivity) (by positivity)).trans ?_
  unfold tailConstant exponent
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hl, Real.rpow_sub hp, Real.rpow_natCast]
  exact le_of_eq (by ring)

/-- A20, line 916. The tail integral starts at 4096. -/
def tail (d j : ℕ) : ℝ :=
  tailConstant d j * (-(4096 : ℝ) ^ (exponent d j + 1) / (exponent d j + 1))

def truncatedCost (d j : ℕ) : ℝ≥0∞ :=
  (∑ n ∈ Finset.range 4097, ENNReal.ofReal (majorTerm d j n)) + ENNReal.ofReal (tail d j)

theorem sum_bound (A : ℕ → ℝ) (M : ℕ) (hM : 0 < (M : ℝ))
    {C b : ℝ} (hc : 0 < C) (hb : b < -1)
    (hA : ∀ n, M < n → A n ≤ C * (n : ℝ) ^ b) :
    (∑' n, ENNReal.ofReal (A n)) ≤ (∑ n ∈ Finset.range (M + 1), ENNReal.ofReal (A n)) +
      ENNReal.ofReal (C * (-(M : ℝ) ^ (b + 1) / (b + 1))) := by
  let f := fun x : ℝ => C * x ^ b
  have hi : IntegrableOn f (Set.Ioi (M : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt hb hM).const_mul _
  have hpos : ∀ x ∈ Set.Ioi (M : ℝ), 0 ≤ f x :=
    fun _ hx => mul_nonneg hc.le (Real.rpow_nonneg (hM.trans (Set.mem_Ioi.mp hx)).le _)
  have htail : (∫ x in Set.Ioi (M : ℝ), f x) = C * (-(M : ℝ) ^ (b + 1) / (b + 1)) := by
    simp only [f, integral_const_mul, integral_Ioi_rpow_of_lt hb hM]
  rw [ENNReal.tsum_eq_iSup_nat, ← htail]
  refine iSup_le fun N => ?_
  have hh : (∑ n ∈ Finset.range N, ENNReal.ofReal (A n)) ≤
      ∑ n ∈ Finset.range (M + 1 + N), ENNReal.ofReal (A n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; positivity)
  refine hh.trans ?_
  rw [Finset.sum_range_add]
  refine add_le_add_right ?_ _
  have hm : AntitoneOn f (Set.Icc (M : ℝ) (M + (N : ℝ))) := by
    intro x hx y _ hxy
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hM.trans_le hx.1) hxy (by linarith)) hc.le
  have hsum := hm.sum_le_integral
  rw [intervalIntegral.integral_of_le (by simp)] at hsum
  have hle := hsum.trans (setIntegral_mono_set hi
    ((ae_restrict_mem measurableSet_Ioi).mono hpos)
    (Filter.Eventually.of_forall (fun _ h => h.1)))
  apply le_trans _ (ENNReal.ofReal_le_ofReal hle)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    hpos (M + ((i + 1 : ℕ) : ℝ)) (Set.mem_Ioi.mpr (lt_add_of_pos_right _ (by positivity))))]
  refine Finset.sum_le_sum fun n _ => ENNReal.ofReal_le_ofReal ?_
  have hn : ((M + 1 + n : ℕ) : ℝ) = M + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hh := hA (M + 1 + n) (by omega)
  rw [hn] at hh
  exact hh

/-- A20, line 916. The positive majorant is bounded by the 4097 retained terms
and the integral of the decreasing power bound. -/
theorem truncate (hA19 : Decay) {d j : ℕ} (hd : 7 ≤ d) (hl : 1 ≤ j) (hu : j ≤ 3) :
    positiveSum d j ≤ truncatedCost d j := by
  have hpow : exponent d j < -1 := by
    have h1 : (7 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (j : ℝ) ≤ 3 := by exact_mod_cast hu
    unfold exponent
    linarith
  have h := sum_bound (majorTerm d j) 4096 (by norm_num) (constant_pos d j) hpow
    (fun n hn => major_bound hA19 d hl hu hn)
  rw [Nat.cast_ofNat] at h
  exact h

/-- A21, line 916. The finite numerical certificates must bound these products
after evaluating the recurrence and adding the tail. Use the uniform factor at d = 7. -/
def price (d j : ℕ) : ℝ≥0∞ :=
  (if d = 7 then ENNReal.ofReal (1 - a 7)⁻¹
    else ENNReal.ofReal ((1 - a d) ^ ((j : ℤ) - 2))) * truncatedCost d j

def prices (d : ℕ) (x y w : ℝ) : Prop :=
  price d 1 ≤ ENNReal.ofReal (x / 10 ^ 6) ∧ price d 2 ≤ ENNReal.ofReal (y / 10 ^ 6) ∧
    price d 3 ≤ ENNReal.ofReal (w / 10 ^ 6)

/-- Lines 910–916. The recurrence and tail reductions leave these analytic and
finite arithmetic obligations for the four cube rows. -/
structure Inputs : Prop where
  expansion : ∀ d ≥ 7, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → Expansion d j
  decay : Decay
  d7 : prices 7 625 1071 3601
  d8 : prices 8 192 276 543
  d9 : prices 9 60 78 119
  d10 : prices 10 20 23 31

theorem uniform_le (h : Decay) {j : ℕ} (hl : 1 ≤ j) (hu : j ≤ 3) :
    uniformCost j ≤ price 7 j := by
  rw [price, ite_eq_left rfl]
  exact mul_le_mul' le_rfl (truncate h le_rfl hl hu)

theorem price_leads_to_integral (h : Inputs) {d j : ℕ} (hd : 7 ≤ d)
    (hl : 1 ≤ j) (hu : j ≤ 3) :
    ENNReal.ofReal (walkIntegral (cubeSteps d) j) ≤ price d j := by
  have he := drop_negative hd (h.expansion d hd j hl hu)
  by_cases h7 : d = 7
  · subst d
    exact (integral_le hd hl hu he).trans (uniform_le h.decay hl hu)
  · rw [price, ite_eq_right h7]
    exact he.trans (mul_le_mul' le_rfl (truncate h.decay hd hl hu))

theorem row_of_prices (h : Inputs) {d : ℕ} (hd : 7 ≤ d) {x y w : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hp : prices d x y w) :
    Comparison.Row (cubeSteps d) x y w := by
  have hb (j : ℕ) := price_leads_to_integral h (j := j) hd
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hb (j := 1) (by decide) (by decide)).trans hp.1),
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hb (j := 2) (by decide) (by decide)).trans hp.2.1),
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hb (j := 3) (by decide) (by decide)).trans hp.2.2)⟩

/-- U07–U10, lines 434–437. Exact degrees and integral ceilings conditional on
the A17 expansion, A19 decay and the A21 finite comparisons. -/
theorem table_rows (h : Inputs) :
    (degree (cubeSteps 7) = 2186 ∧ Comparison.Row (cubeSteps 7) 625 1071 3601) ∧
    (degree (cubeSteps 8) = 6560 ∧ Comparison.Row (cubeSteps 8) 192 276 543) ∧
    (degree (cubeSteps 9) = 19682 ∧ Comparison.Row (cubeSteps 9) 60 78 119) ∧
    (degree (cubeSteps 10) = 59048 ∧ Comparison.Row (cubeSteps 10) 20 23 31) := by
  refine ⟨⟨?_, row_of_prices h (by decide) (by norm_num) (by norm_num) (by norm_num) h.d7⟩,
    ⟨?_, row_of_prices h (by decide) (by norm_num) (by norm_num) (by norm_num) h.d8⟩,
    ⟨?_, row_of_prices h (by decide) (by norm_num) (by norm_num) (by norm_num) h.d9⟩,
    ⟨?_, row_of_prices h (by decide) (by norm_num) (by norm_num) (by norm_num) h.d10⟩⟩ <;>
    norm_num [Geometry.degree_cube]

/-- Lines 430–437 and 916. Assemble the walk inputs used by COMP, S11 and SB. -/
theorem walk_inputs (h : Inputs) (b7 : Comparison.Row (ballSteps 7 4) 592 934 3559)
    (b8 : Comparison.Row (ballSteps 8 3) 1475 2035 3884)
    (b9 : Comparison.Row (ballSteps 9 3) 1016 1291 2077) : Comparison.WalkEstimates :=
  ⟨b7, b8, b9, fun d hd j hl hu => drop_negative hd (h.expansion d hd j hl hu),
    (uniform_le h.decay (by decide) (by decide)).trans h.d7.1,
    (uniform_le h.decay (by decide) (by decide)).trans h.d7.2.1,
    (uniform_le h.decay (by decide) (by decide)).trans h.d7.2.2⟩

end C710.Cube
