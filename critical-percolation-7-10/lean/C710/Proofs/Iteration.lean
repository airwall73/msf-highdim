module

public import C710.Proofs.CriticalEquation
public import C710.Proofs.Deconvolution
public import C710.Proofs.FourierDecay

@[expose] public section


/-! Iteration of §2.4 with a single limit kernel. -/

noncomputable section
namespace C710.Criterion

open Lace Filter Topology Asymptotics

variable {d : ℕ} {S : Set (Site d)} {T N F f : Site d → ℝ} {s c₀ C : ℝ}

/-- D00, lines 320–327. The moment and quotient hypotheses at one exponent. -/
structure Data (T N F : Site d → ℝ) (c₀ s : ℝ) : Prop where
  ir : infrared T N F c₀
  mass : Summable fun x => bracket x ^ (9/4 : ℝ) * (|N x| + |F x|)
  numerator : weightedLp N s
  denominator : weightedLp F s

/-- D10, lines 379–389. The open interior Fourier estimate.
The endpoint is excluded here and uses WEAK and LHARA separately. -/
def Interior (T N F : Site d → ℝ) (c₀ : ℝ) : Prop :=
  ∀ s : ℝ, 7 ≤ d → 9/2 ≤ s → s < (d : ℝ)-2 → Data T N F c₀ s →
    IsBigO (atInfinity d) T (fun x => bracket x ^ (-s))

/-- PM, lines 171–172 and 309. The envelope implication for one fixed Π. -/
def Envelopes (T f : Site d → ℝ) : Prop :=
  ∀ a, Decay T a → weightedLp f (a+1/2)

/-- IT1, lines 413–414. Equation (4) is the initial global envelope. -/
theorem start (h : Tails.Bounds T C) : Decay T 4 := by
  refine ⟨C, h.const, fun x => ?_⟩
  rw [abs_of_nonneg (h.nonneg _), mul_comm, Real.rpow_ofNat]
  exact (le_div_iff₀ (pow_pos (bracket_pos x) 4)).mp (h.point x)

/-- IT1, lines 413–414. The box norm underlying the envelope is no
larger than the Euclidean norm underlying the limit filter. -/
theorem box_le (x : Site d) : ‖x‖ ≤ euclidean x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Int.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- IT1, lines 413–414. Extend the asymptotic estimate over the finite
inner box before using the next envelope implication. -/
theorem global_decay (h : IsBigO (atInfinity d) T (fun x => bracket x ^ (-s))) :
    Decay T s := by
  classical
  obtain ⟨A, hA, hh⟩ := h.exists_nonneg
  obtain ⟨R, hr⟩ := eventually_atTop.1 (eventually_comap.1 hh.bound)
  let B := (isCompact_closedBall (0 : Site d) R).finite_of_discrete
  let W := fun x => bracket x ^ s * |T x|
  have hw (x) : 0 ≤ W x := mul_nonneg (weight_nonneg _ _) (abs_nonneg _)
  refine ⟨max A (∑ x ∈ B.toFinset, W x), le_max_of_le_left hA, fun x => ?_⟩
  by_cases hx : R ≤ euclidean x
  · apply le_max_of_le_left
    have ha := hr (euclidean x) hx x rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ _),
      Real.rpow_neg (bracket_pos x).le, ← div_eq_mul_inv] at ha
    rw [mul_comm]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos x) _)).mp ha
  apply le_max_of_le_right
  apply Finset.single_le_sum (f := W) (fun y _ => hw y)
  rw [B.mem_toFinset, Metric.mem_closedBall, dist_zero_right]
  exact (box_le x).trans (not_le.mp hx).le

/-- IT1, line 414. One application of PM and D00 prepares the hypotheses
of the Fourier argument half a power above the current envelope. -/
theorem prepare (hs : S.Finite) (hA : Moment f (9/4) 1) (hP : Envelopes T f)
    (hir : infrared T (numerator f) (denominator S (zc S) f) c₀)
    {a : ℝ} (ha : 4 ≤ a) (ht : Decay T a) :
    Data T (numerator f) (denominator S (zc S) f) c₀ (a+1/2) := by
  obtain ⟨hm, hn, hf⟩ := transfer hs (zc S) (by linarith : 0 ≤ a + 1/2) hA (hP a ht)
  exact ⟨hir, hm, hn, hf⟩

/-- IT1, lines 413–415. Induct on the number of half-steps strictly
below the endpoint. All applications use the same f and c₀. -/
theorem iterate (hd : 7 ≤ d) (hs : S.Finite) (hT : Tails.Bounds T C)
    (hA : Moment f (9/4) 1) (hP : Envelopes T f)
    (hir : infrared T (numerator f) (denominator S (zc S) f) c₀)
    (hi : Interior T (numerator f) (denominator S (zc S) f) c₀)
    (n : ℕ) (hn : 4 + (n : ℝ)/2 < (d : ℝ)-2) :
    Decay T (4 + (n : ℝ)/2) := by
  induction n with
  | zero => simpa using start hT
  | succ n ih =>
    push_cast at hn ⊢
    rw [show 4 + ((n : ℝ)+1)/2 = 4 + n/2 + 1/2 by ring]
    apply global_decay
    apply hi _ hd (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (by linarith)
    exact prepare hs hA hP hir (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (ih (by linarith))

/-- IT1, lines 413–415. The last interior exponent occurs at n = 2d−13.
One more transfer gives exactly s = d−2, also when d = 7. -/
theorem endpoint_data (hd : 7 ≤ d) (hs : S.Finite) (hT : Tails.Bounds T C)
    (hA : Moment f (9/4) 1) (hP : Envelopes T f)
    (hir : infrared T (numerator f) (denominator S (zc S) f) c₀)
    (hi : Interior T (numerator f) (denominator S (zc S) f) c₀) :
    Data T (numerator f) (denominator S (zc S) f) c₀ ((d : ℝ)-2) := by
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 4 + ((2*d-13 : ℕ) : ℝ) / 2 = (d : ℝ)-5/2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ht := iterate hd hs hT hA hP hir hi (2*d-13) (by linarith)
  rw [he] at ht
  rw [show (d : ℝ)-2 = (d : ℝ)-5/2+1/2 by ring]
  exact prepare hs hA hP hir (by linarith) ht

end C710.Criterion
