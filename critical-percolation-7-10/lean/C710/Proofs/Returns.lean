module

public import C710.Proofs.Walk

@[expose] public section


/-! Appendix B.2. Count nearest-neighbour walks by interleaving their
first-coordinate moves with their remaining moves. -/

namespace C710.Returns

open Finset

/-- B19, lines 1020–1023. Interleave two walks of total length n. -/
def interleave (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (n + 1), n.choose i * f i (n - i)

/-- B19, lines 1020–1023. Pascal's rule assigns the last move to one of
the two walks. -/
theorem interleave_step (n : ℕ) (f : ℕ → ℕ → ℕ) :
    interleave (n + 1) f = interleave n (fun i j => f (i + 1) j + f i (j + 1)) := by
  have h (g : ℕ → ℕ) :
      ∑ i ∈ range (n + 2), (n + 1).choose i * g i =
        (∑ i ∈ range (n + 1), n.choose i * g (i + 1)) +
        ∑ i ∈ range (n + 1), n.choose i * g i := by
    rw [sum_range_succ' _ (n + 1), sum_range_succ' (fun i => n.choose i * g i) n]
    simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right,
      one_mul, add_assoc]
    rw [sum_range_succ (fun i => n.choose (i + 1) * g (i + 1)) n]
    simp
  unfold interleave
  rw [h (fun i => f i (n + 1 - i)), ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hin := mem_range.mp hi
  rw [mul_add, Nat.add_sub_add_right, show n + 1 - i = n - i + 1 by omega]

/-- B19, line 1023. Choose which steps on one axis are positive. -/
def line (n : ℕ) (x : ℤ) : ℕ :=
  interleave n fun i j => if x = (i : ℤ) - j then 1 else 0

theorem line_step (n : ℕ) (x : ℤ) :
    line (n + 1) x = line n (x - 1) + line n (x + 1) := by
  unfold line
  rw [interleave_step]
  unfold interleave
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_add]
  simp only [Nat.cast_add, Nat.cast_one]
  split_ifs <;> omega

/-- B19, line 1023. A return on one axis requires equal signs in number. -/
theorem line_even (n : ℕ) : line (2 * n) 0 = (2 * n).choose n := by
  unfold line interleave
  rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp [show 2 * n - n = n by omega]
  intro i hi hne
  have := mem_range.mp hi
  dsimp only
  rw [ite_eq_right (by omega), mul_zero]

theorem line_other (m : ℕ) (hm : ∀ n : ℕ, m ≠ 2 * n) : line m 0 = 0 := by
  unfold line interleave
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  have h := hm i
  dsimp only
  rw [ite_eq_right (by omega), mul_zero]

/-- B19, lines 1019–1023. Number of length-n signed unit-step walks ending
at x, before the division by Dⁿ. -/
def count (d : ℕ) : ℕ → Site d → ℕ
  | 0, x => if x = 0 then 1 else 0
  | n + 1, x => ∑ i : Fin d, (count d n (x - Pi.single i 1) + count d n (x + Pi.single i 1))

theorem split_zero {d : ℕ} (x : Site (d + 1)) :
    x = 0 ↔ x 0 = 0 ∧ (Fin.tail x : Site d) = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  rintro ⟨h0, ht⟩
  ext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i => exact congrFun ht i

/-- B19, lines 1019–1023. Split a walk at its first coordinate, proving
the convolution count for arbitrary endpoints by the walk recursion. -/
theorem count_split (d n : ℕ) (x : Site (d + 1)) :
    count (d + 1) n x =
      interleave n (fun i j => line i (x 0) * count d j (Fin.tail x)) := by
  induction n generalizing x with
  | zero =>
    simp [count, interleave, line, split_zero]
    split_ifs <;> simp_all
  | succ n ih =>
    have ht0 (a : ℤ) : (Fin.tail (x + Pi.single 0 a) : Site d) = Fin.tail x := by
      ext i
      simp [Fin.tail]
    have hti (i : Fin d) (a : ℤ) :
        (Fin.tail (x + Pi.single i.succ a) : Site d) = Fin.tail x + Pi.single i a := by
      ext k
      simp [Fin.tail, Pi.single_apply]
    rw [count, Fin.sum_univ_succ, interleave_step]
    simp only [ih, sub_eq_add_neg, ← Pi.single_neg, ht0, hti, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm, add_zero]
    unfold interleave
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_comm (s := univ), ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [line_step, count]
    simp only [Finset.mul_sum, sub_eq_add_neg, ← Pi.single_neg, mul_add, add_mul]

/-- B19, lines 1020–1022. T(n,d) is defined by the squared-binomial
recurrence with its two base cases. -/
def table : ℕ → ℕ → ℕ
  | n, 0 => if n = 0 then 1 else 0
  | n, d + 1 => ∑ i ∈ range (n + 1), n.choose i ^ 2 * table (n - i) d

/-- B19, lines 1020–1022. Explicit initial row and update for the return table. -/
theorem table_rules : table 0 0 = 1 ∧ (∀ n : ℕ, 0 < n → table n 0 = 0) ∧
    ∀ n d : ℕ, table n (d + 1) =
      ∑ i ∈ range (n + 1), n.choose i ^ 2 * table (n - i) d :=
  ⟨rfl, fun n hn => by simp [table, hn.ne'], fun _ _ => rfl⟩

/-- B19, line 1023. Separate the central binomial factor from one
interleaving term, leaving the square of the smaller binomial. -/
theorem binomial_product {n i : ℕ} (hi : i ≤ n) :
    (2 * n).choose (2 * i) * (2 * i).choose i * (2 * (n - i)).choose (n - i) =
      (2 * n).choose n * n.choose i ^ 2 := by
  have h1 := Nat.choose_mul (n := 2 * n) (show i ≤ 2 * i by omega)
  have h2 := Nat.choose_mul (n := 2 * n - i) hi
  have h3 := Nat.choose_mul (n := 2 * n) hi
  rw [show 2 * i - i = i by omega] at h1
  rw [show 2 * n - i - i = 2 * (n - i) by omega,
    ← Nat.choose_symm (show n ≤ 2 * n - i by omega),
    show 2 * n - i - n = n - i by omega] at h2
  rw [h1, mul_assoc, ← h2, ← mul_assoc, ← h3, sq, mul_assoc]

/-- B19, lines 1020–1023. Exact return counts in every dimension. -/
theorem count_zero (d n : ℕ) : count d (2 * n) 0 = (2 * n).choose n * table n d := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero => simp [count, table]
    | succ n => simp [table, Nat.mul_succ, count]
  | succ d ih =>
    rw [count_split, table, Finset.mul_sum]
    unfold interleave
    symm
    apply sum_of_injOn (fun i => 2 * i)
    · intro i _ j _ hij
      dsimp only at hij
      omega
    · intro i hi
      simp only [mem_coe, mem_range] at hi ⊢
      omega
    · intro m hm hn
      have ho : ∀ i : ℕ, m ≠ 2 * i := by
        rintro i rfl
        exact hn ⟨i, mem_range.mpr (by have := mem_range.mp hm; omega), rfl⟩
      simp only [Pi.zero_apply, line_other m ho, zero_mul, mul_zero]
    · intro i hi
      have hil : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      change _ = (2 * n).choose (2 * i) * (line (2 * i) 0 * count d (2 * n - 2 * i) 0)
      rw [line_even, ← Nat.mul_sub, ih, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        binomial_product hil]

noncomputable section

open Numeric
open scoped ENNReal

variable {d : ℕ}

/-- B19, line 1023. Signed directions for the D = 2d possible increments. -/
def step (a : Fin d × Bool) : Site d := Pi.single a.1 (if a.2 then 1 else -1)

theorem step_inj : Function.Injective (step (d := d)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have h := congrFun he i
  by_cases hij : i = j
  · subst j
    cases a <;> cases b <;> simp_all [step]
  · cases a <;> simp [step, hij] at h

theorem step_image (d : ℕ) : step '' (Set.univ : Set (Fin d × Bool)) = ballSteps d 1 := by
  have h : Set.MapsTo step Set.univ (ballSteps d 1) := by
    rintro ⟨i, a⟩ _
    cases a <;> simp [step, ballSteps, l1, Pi.single_apply, apply_ite Int.natAbs]
  apply Set.eq_of_subset_of_ncard_le h.image_subset _ (Geometry.ball_admissible d 1 (by decide)).finite
  rw [Set.ncard_image_of_injective _ step_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  change degree (ballSteps d 1) ≤ _
  rw [degree_eq_count, radius_one_count]
  simp
  omega

/-- B19, line 1023. Convolution with the uniform step is the sum over
the two moves on every axis divided by 2d. -/
theorem axis_sum (f : PositiveKernel d) (x : Site d) :
    conv (positiveStep (ballSteps d 1)) f x = ENNReal.ofReal (2 * (d : ℝ))⁻¹ *
      ∑ i : Fin d, (f (x - Pi.single i 1) + f (x + Pi.single i 1)) := by
  let A := (univ : Finset (Fin d × Bool)).image step
  have hs (y : Site d) : y ∈ A ↔ y ∈ ballSteps d 1 := by
    rw [← step_image d]
    simp [A]
  have hd : degree (ballSteps d 1) = 2 * d := by rw [degree_eq_count, radius_one_count]; omega
  rw [conv, tsum_eq_sum (s := A)]
  · have he (y : Site d) (hy : y ∈ A) : positiveStep (ballSteps d 1) y =
        ENNReal.ofReal (2 * (d : ℝ))⁻¹ := by
      rw [positiveStep, stepKernel, Set.indicator_of_mem ((hs y).mp hy), hd]
      push_cast
      rfl
    rw [sum_congr rfl (show ∀ y ∈ A, positiveStep (ballSteps d 1) y * f (x - y) =
      ENNReal.ofReal (2 * (d : ℝ))⁻¹ * f (x - y) from fun y hy => by rw [he y hy]),
      ← Finset.mul_sum]
    unfold A
    rw [Finset.sum_image step_inj.injOn, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, step, Bool.false_eq_true, ite_true, ite_false,
      Pi.single_neg, sub_neg_eq_add]
  · intro y hy
    simp [positiveStep, stepKernel, mt (hs y).mpr hy]

/-- B19, line 1023. Divide the walk counts by Dⁿ to obtain the actual
nearest-neighbour convolution kernel in every dimension. -/
theorem kernel_count (d n : ℕ) (x : Site d) :
    convPow (positiveStep (ballSteps d 1)) n x =
      ENNReal.ofReal ((count d n x : ℝ) / (2 * d : ℝ) ^ n) := by
  induction n generalizing x with
  | zero => simp [convPow, count, apply_ite ENNReal.ofReal]
  | succ n ih =>
    rw [convPow, Diagrams.conv_comm, axis_sum]
    simp only [ih]
    have he (i : Fin d) : 0 ≤ (count d n (x - Pi.single i 1) : ℝ) / (2 * d : ℝ) ^ n +
        (count d n (x + Pi.single i 1) : ℝ) / (2 * d : ℝ) ^ n := by positivity
    simp_rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (_ : ℕ) / (2 * (d : ℝ)) ^ n)
      (by positivity : 0 ≤ (_ : ℕ) / (2 * (d : ℝ)) ^ n)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => he i),
      ← ENNReal.ofReal_mul (by positivity), count]
    push_cast
    simp_rw [← add_div]
    rw [← Finset.sum_div, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    exact congrArg ENNReal.ofReal (by ring)

/-- B19, lines 1019–1024. The return probability after 2n steps is
choose(2n,n) T(n,d) / (2d)^(2n). -/
theorem return_probability (d n : ℕ) :
    convPow (positiveStep (ballSteps d 1)) (2 * n) 0 =
      ENNReal.ofReal (((2 * n).choose n : ℝ) * table n d / (2 * d : ℝ) ^ (2 * n)) := by
  rw [kernel_count, count_zero, Nat.cast_mul]

end

end C710.Returns
