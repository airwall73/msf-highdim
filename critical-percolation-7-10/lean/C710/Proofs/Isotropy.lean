module

public import C710.Proofs.LaceSymmetry
public import C710.Proofs.Infrared

@[expose] public section


/-! Absolute second moments and isotropic trace in §2.3. -/

noncomputable section
namespace C710.Criterion

open Lace Finset Symbol

variable {d : ℕ} {S : Set (Site d)} {F f : Site d → ℝ}

/-- K02 and K08, lines 309–312. Invariance under the full signed coordinate group. -/
def Isotropic (F : Site d → ℝ) : Prop :=
  ∀ σ ε x, F (signedPerm σ ε x) = F x

/-- K08, line 312. Simultaneously reversing all coordinates gives evenness. -/
theorem Isotropic.even (h : Isotropic F) (x : Site d) : F (-x) = F x := by
  exact h (Equiv.refl _) (fun _ => true) x

/-- K08, line 312. A common summable bound on the entries of the moment matrix. -/
theorem second_mass (hm : Moment F (9/4) 1) :
    Summable (fun x => bracket x ^ 2 * |F x|) := by
  refine (moment_one.mp hm).of_nonneg_of_le (fun x => by positivity) fun x => ?_
  have hx : 1 ≤ bracket x := le_add_of_nonneg_right (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa using Real.rpow_le_rpow_of_exponent_le hx (show (2 : ℝ) ≤ 9/4 by norm_num)

/-- K08, line 312. A single coordinate is bounded by the box weight. -/
theorem coordinate_bound (x : Site d) (i : Fin d) : |(x i : ℝ)| ≤ bracket x := by
  rw [← Int.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_left zero_le_one)

/-- K08, line 312. Matrix of signed second moments. -/
def entry (F : Site d → ℝ) (i j : Fin d) : ℝ := ∑' x, F x * ((x i : ℝ) * x j)

/-- K08, line 312. Absolute convergence justifies every matrix entry. -/
theorem entry_sum (hm : Moment F (9/4) 1) (i j : Fin d) :
    HasSum (fun x => F x * ((x i : ℝ) * x j)) (entry F i j) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (second_mass hm)
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (coordinate_bound x i) (coordinate_bound x j)
      (abs_nonneg _) (bracket_pos x).le) (abs_nonneg _)

/-- K08, line 312. A reflection in coordinate i negates each mixed entry. -/
theorem mixed_zero (h : Isotropic F) {i j : Fin d} (hij : i ≠ j) : entry F i j = 0 := by
  let ε := fun t => decide (t = i)
  let σ := Equiv.refl (Fin d)
  have hh : entry F i j = -entry F i j := by
    unfold entry
    conv_lhs => rw [← (move σ ε).toEquiv.tsum_eq]
    rw [← tsum_neg]
    refine tsum_congr fun x => ?_
    change F (signedPerm σ ε x) *
      ((signedPerm σ ε x i : ℝ) * signedPerm σ ε x j) = _
    rw [h]
    simp [signedPerm, ε, σ, hij.symm]
  linarith

/-- K08, line 312. Swapping two coordinates equates their diagonal entries. -/
theorem same_diagonal (h : Isotropic F) (i j : Fin d) : entry F i i = entry F j j := by
  let σ := Equiv.swap i j
  let ε := fun _ : Fin d => false
  rw [entry, ← (move σ ε).toEquiv.tsum_eq, entry]
  refine tsum_congr fun x => ?_
  change F (signedPerm σ ε x) *
    ((signedPerm σ ε x i : ℝ) * signedPerm σ ε x i) = _
  rw [h]
  simp [signedPerm, σ, ε]

/-- K08, line 312. Each diagonal entry is the Euclidean trace divided by d. -/
theorem diagonal_trace (hm : Moment F (9/4) 1) (h : Isotropic F) (i : Fin d) :
    entry F i i = (∑' x, F x * euclidean x ^ 2) / d := by
  have ht : HasSum (fun x => F x * euclidean x ^ 2) (∑ j, entry F j j) := by
    refine (hasSum_sum (s := univ) (f := fun j x => F x * ((x j : ℝ) * x j))
      (a := fun j => entry F j j) (fun j _ => entry_sum hm j j)).congr_fun fun x => ?_
    rw [euclidean, Real.sq_sqrt (by positivity), mul_sum]
    simp only [sq]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  rw [ht.tsum_eq, eq_div_iff hd]
  simp [fun j => same_diagonal h j i, mul_comm]

/-- K08, line 312. Expand the phase square before summing over sites.
Reflections remove mixed entries and permutations fix the trace factor. -/
theorem phase_moment (hm : Moment F (9/4) 1) (h : Isotropic F) (k : Frequency d) :
    HasSum (fun x => F x * phase k x ^ 2)
      (((∑' x, F x * euclidean x ^ 2) / d) * frequencyNorm k ^ 2) := by
  let r := (∑' x, F x * euclidean x ^ 2) / d
  have row (i : Fin d) : HasSum (fun x => F x * (k i * x i) * phase k x) (r * k i ^ 2) := by
    have ht := hasSum_sum (s := univ)
      (f := fun j x => (k i * k j) * (F x * ((x i : ℝ) * x j)))
      (a := fun j => (k i * k j) * entry F i j)
      (fun j _ => (entry_sum hm i j).mul_left (k i * k j))
    rw [sum_eq_single i, diagonal_trace hm h i] at ht
    · rw [show r * k i ^ 2 = k i * k i * r by ring]
      refine ht.congr_fun fun x => ?_
      rw [phase, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    · intro j _ hji
      rw [mixed_zero h hji.symm, mul_zero]
    · simp
  rw [frequencyNorm, Real.sq_sqrt (by positivity), mul_sum]
  refine (hasSum_sum (s := univ) (f := fun i x => F x * (k i * x i) * phase k x)
    (a := fun i => r * k i ^ 2) (fun i _ => row i)).congr_fun fun x => ?_
  rw [← sum_mul, ← mul_sum, phase, sq, mul_assoc]

/-- K08 and IT2, lines 312–316 and 418. The atom has zero second moment.
The remaining trace gives exactly the paper's curvature. -/
theorem curvature_trace (S : Set (Site d)) (f : Site d → ℝ) :
    curvature S f = -((∑' x, denominator S (zc S) f x * euclidean x ^ 2) / d) / 2 := by
  have hh (x : Site d) : denominator S (zc S) f x * euclidean x ^ 2 =
      -zc S * (euclidean x ^ 2 * average S (numerator f) x) := by
    by_cases hx : x = 0
    · simp [hx, euclidean]
    rw [denominator, ite_eq_right hx]
    ring
  simp_rw [hh, tsum_mul_left, curvature]
  ring

end C710.Criterion
