import MSF10.Functionals
import MSF10.OdeBlock
import MSF10.Continuation
import MSF10.InitialWeightIdentities
import MSF10.Numeric

/-! The bridge between the `n`-fold convolution power `cpow` and the walk-power `Jpow`, made public.

`Jpow` is defined by recursion in `Defs.lean` and `cpow` in `Functionals.lean`; the two agree
definitionally at the base and by the same convolution step afterwards. Any Fourier or summability
argument about `Jpow` (in particular `claim25`'s `n = 0` Green identity) needs this identification. -/

noncomputable section

namespace MSF10

open MeasureTheory
open WP2 (Site)
open MSF.Highdim (spreadAdj)
open scoped Classical ENNReal Topology

open private J_summable J_nonneg J_neg cpow_summable conv_delta_left from MSF10.OdeBlock
open private fourierReal_tsum_cos phase_add from MSF10.Continuation
open private unitSteps mem_unitSteps from MSF10.Subcritical
open private stepSymbol_continuous abs_stepSymbol_le_one from MSF10.OdeBlock
open private latticeL1_add_le from MSF10.InitialWeightIdentities
open private latticeL1_eq_one_iff_step from MSF10.Continuation
open private greenIntegral_cos mul_green_power_integrable from MSF10.Continuation

set_option maxHeartbeats 400000

/-- [PROVED] The convolution power of `J` is the walk power `Jpow`. -/
theorem cpow_J_eq_Jpow (k : ℕ) : cpow J k = Jpow k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cpow, Jpow, ih]

/-- [PROVED] `Jpow k` is summable, being a convolution power of the summable `J`. -/
theorem Jpow_summable (k : ℕ) : Summable (Jpow k) :=
  cpow_J_eq_Jpow k ▸ (cpow_summable J_summable J_nonneg k).1

open private greenIntegral_zero_power from MSF10.Continuation

/-- [PROVED] The l = 0 case of claim25's second conjunct: greenIntegral 0 0 = Jpow 0. -/
theorem greenIntegral_zero_zero (x : Site dd) : greenIntegral 0 0 x = Jpow 0 x := by
  rw [greenIntegral_zero_power]
  rfl

/-- [PROVED] The sine sum of J vanishes, by J's symmetry. This is the step that kills the sine
term in the induction for greenIntegral 0 l = Jpow l. -/
theorem J_sin_sum_zero (k : Frequency) :
    (∑' y : Site dd, J y * Real.sin (phase k y)) = 0 := by
  have hsum : Summable (fun y : Site dd => J y * Real.sin (phase k y)) := by
    refine Summable.of_norm_bounded (g := fun y : Site dd => J y) J_summable fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (J_nonneg y)]
    exact mul_le_of_le_one_right (J_nonneg y) (Real.abs_sin_le_one _)
  have h := Equiv.tsum_eq (Equiv.neg (Site dd)) (fun y : Site dd => J y * Real.sin (phase k y))
  have h' : (∑' b : Site dd, -(J b * Real.sin (phase k b))) = ∑' b, J b * Real.sin (phase k b) := by
    simpa only [Equiv.neg_apply, Pi.neg_apply, J_neg, phase, Finset.sum_neg_distrib, Int.cast_neg, neg_mul, mul_neg,
      Real.sin_neg] using h
  rw [tsum_neg] at h'
  linarith

/-- [PROVED] J times a bounded function is summable. -/
theorem J_mul_bounded_summable {f : Site dd → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    Summable (fun y : Site dd => J y * f y) := by
  refine Summable.of_norm_bounded (g := fun y : Site dd => J y) J_summable fun y => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (J_nonneg y)]
  exact mul_le_of_le_one_right (J_nonneg y) (hf y)

/-- [PROVED] The shifted cosine sum: sum_y J y cos(phase k (x - y)) = stepSymbol k cos(phase k x).
This is the cosine counterpart of J_sin_sum_zero and the remaining piece of the induction for
greenIntegral 0 l = Jpow l. -/
theorem J_cos_shift_sum (k : Frequency) (x : Site dd) :
    (∑' y : Site dd, J y * Real.cos (phase k (x - y)))
      = stepSymbol k * Real.cos (phase k x) := by
  have hphase_neg : ∀ y : Site dd, phase k (-y) = -phase k y := by
    intro y
    rw [phase, phase, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  have hsub : ∀ y : Site dd, phase k (x - y) = phase k x - phase k y := by
    intro y
    rw [sub_eq_add_neg, phase_add, hphase_neg]
    ring
  have hcos : ∀ y : Site dd, Real.cos (phase k (x - y))
      = Real.cos (phase k x) * Real.cos (phase k y)
        + Real.sin (phase k x) * Real.sin (phase k y) := by
    intro y
    rw [hsub y, Real.cos_sub]
  have hstep : stepSymbol k = ∑' y : Site dd, J y * Real.cos (phase k y) := by
    rw [stepSymbol]
    exact fourierReal_tsum_cos (f := J) (by simpa only [Real.norm_eq_abs] using J_summable.abs) k
  have hs1 : Summable (fun y : Site dd => J y * Real.cos (phase k y)) :=
    J_mul_bounded_summable fun y => Real.abs_cos_le_one _
  have hs2 : Summable (fun y : Site dd => J y * Real.sin (phase k y)) :=
    J_mul_bounded_summable fun y => Real.abs_sin_le_one _
  calc (∑' y : Site dd, J y * Real.cos (phase k (x - y)))
      = ∑' y : Site dd, ((J y * Real.cos (phase k y)) * Real.cos (phase k x)
          + (J y * Real.sin (phase k y)) * Real.sin (phase k x)) := by
        refine tsum_congr fun y => ?_
        rw [hcos y]; ring
    _ = (∑' y : Site dd, J y * Real.cos (phase k y)) * Real.cos (phase k x)
          + (∑' y : Site dd, J y * Real.sin (phase k y)) * Real.sin (phase k x) := by
        rw [(hs1.mul_right _).tsum_add (hs2.mul_right _), (hs1).tsum_mul_right, (hs2).tsum_mul_right]
    _ = stepSymbol k * Real.cos (phase k x) := by
        rw [J_sin_sum_zero, hstep]; ring

/-- [PROVED] J vanishes off the unit steps, so its sums are finite sums over unitSteps. -/
theorem J_eq_zero_off_unitSteps {y : Site dd} (hy : y ∉ unitSteps dd) : J y = 0 := by
  have h : ¬ spreadAdj (d := dd) 1 (0 : Site dd) y := fun hc => hy (mem_unitSteps.mpr hc)
  simp only [J, h, ite_false]

/-- [PROVED] Linearity of the torus integral over a finite sum. -/
theorem torusIntegral_finset_sum {ι : Type*} (s : Finset ι) (F : ι → Frequency → ℝ)
    (hF : ∀ i ∈ s, Integrable (F i) torusMeasure) :
    torusIntegral (fun k => ∑ i ∈ s, F i k) = ∑ i ∈ s, torusIntegral (F i) := by
  simp only [torusIntegral]
  rw [integral_finset_sum]
  intro i hi
  exact hF i hi

/-- [PROVED] A measurable function bounded by one is integrable for the torus measure. This reuses the
tree's own mul_green_power_integrable at 
 = 0 (greenSymbol ^ 0 = 1), avoiding any finiteness
argument for 	orusMeasure. -/
theorem torus_integrable_of_abs_le_one {f : Frequency → ℝ} (hf : Measurable f)
    (h1 : ∀ k, |f k| ≤ 1) : Integrable f torusMeasure := by
  have h := mul_green_power_integrable (n := 0) (by norm_num) hf h1
  simpa using h

/-- [PROVED] J y lies in [0, 1]. -/
theorem J_le_one (y : Site dd) : |J y| ≤ 1 := by
  have h := J_nonneg y
  rw [abs_of_nonneg h]
  simp only [J]
  split <;> norm_num

/-- [PROVED] Jpow is the l-fold cosine integral of the step symbol. This is the induction that
claim25's second conjunct needs. -/
theorem Jpow_eq_integral (l : ℕ) (x : Site dd) :
    Jpow l x = torusIntegral (fun k => stepSymbol k ^ l * Real.cos (phase k x)) := by
  induction l generalizing x with
  | zero =>
      rw [← greenIntegral_zero_zero x, greenIntegral_cos (by norm_num) 0 x]
      simp
  | succ l ih =>
      show (∑' y : Site dd, Jpow l (x - y) * J y) = _
      rw [tsum_eq_sum (s := unitSteps dd) fun y hy => by
        rw [J_eq_zero_off_unitSteps hy, mul_zero]]
      have hsum : (∑ y ∈ unitSteps dd, Jpow l (x - y) * J y)
          = ∑ y ∈ unitSteps dd,
              torusIntegral (fun k => stepSymbol k ^ l * Real.cos (phase k (x - y)) * J y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [ih (x - y), torusIntegral, torusIntegral, integral_mul_const]
      rw [hsum]
      have hInt : ∀ y ∈ unitSteps dd, Integrable
          (fun k => stepSymbol k ^ l * Real.cos (phase k (x - y)) * J y) torusMeasure := by
        intro y _
        exact torus_integrable_of_abs_le_one
          (((stepSymbol_continuous.measurable.pow_const l).mul
            (Real.continuous_cos.measurable.comp (by unfold phase; fun_prop))).mul measurable_const)
          (fun k => by
            rw [abs_mul, abs_mul]
            have h1 : |stepSymbol k ^ l| ≤ 1 := by
              rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _) (abs_stepSymbol_le_one k)
            have h2 : |Real.cos (phase k (x - y))| ≤ 1 := Real.abs_cos_le_one _
            have h3 : |J y| ≤ 1 := J_le_one y
            calc |stepSymbol k ^ l| * |Real.cos (phase k (x - y))| * |J y| ≤ 1 * 1 * 1 :=
                  mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3
                    (abs_nonneg _) (by norm_num)
              _ = 1 := by norm_num)
      rw [← torusIntegral_finset_sum (unitSteps dd)
        (fun y k => stepSymbol k ^ l * Real.cos (phase k (x - y)) * J y) hInt]
      · congr 1
        funext k
        have hfac : (∑ y ∈ unitSteps dd,
            stepSymbol k ^ l * Real.cos (phase k (x - y)) * J y)
            = stepSymbol k ^ l * ∑ y ∈ unitSteps dd, J y * Real.cos (phase k (x - y)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [hfac]
        have hrev : (∑' y : Site dd, J y * Real.cos (phase k (x - y)))
            = ∑ y ∈ unitSteps dd, J y * Real.cos (phase k (x - y)) :=
          tsum_eq_sum (s := unitSteps dd) fun y hy => by
            rw [J_eq_zero_off_unitSteps hy, zero_mul]
        rw [← hrev, J_cos_shift_sum, pow_succ]
        ring


/-- [PROVED] claim25's second conjunct: greenIntegral 0 l = Jpow l. -/
theorem greenIntegral_zero_eq_Jpow (l : ℕ) (x : Site dd) : greenIntegral 0 l x = Jpow l x := by
  rw [Jpow_eq_integral l x, greenIntegral_cos (by norm_num) l x]
  simp

/-- [PROVED] One lattice step increases the l1 norm by at most one. The ingredient for the geodesic
argument behind claim25's ondAvoidingCount 9 ... = 9!. -/
theorem latticeL1_le_add_one {a b : Site dd} (h : spreadAdj (d := dd) 1 b a) :
    latticeL1 a ≤ latticeL1 b + 1 := by
  have hdiff : latticeL1 (a - b) = 1 := by
    rw [latticeL1_eq_one_iff_step]
    simpa only [spreadAdj, Pi.sub_apply, Pi.zero_apply, zero_sub, neg_sub] using h
  have h1 := latticeL1_add_le (a - b) b
  rw [sub_add_cancel] at h1
  rw [hdiff] at h1
  linarith

/-- [PROVED] A walk grows the l1 norm by at most one per step. -/
theorem latticeL1_walk_le {n : ℕ} (w : Fin (n + 1) → Site dd)
    (hadj : ∀ i : Fin n, spreadAdj (d := dd) 1 (w i.castSucc) (w i.succ)) :
    ∀ j : Fin (n + 1), latticeL1 (w j) ≤ latticeL1 (w 0) + (j : ℕ) := by
  intro j
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
      have hstep : latticeL1 (w i.succ) ≤ latticeL1 (w i.castSucc) + 1 :=
        latticeL1_le_add_one (hadj i)
      have hval : ((i.succ : Fin (n + 1)) : ℕ) = ((i.castSucc : Fin (n + 1)) : ℕ) + 1 := by
        simp
      rw [hval]
      linarith

/-- [PROVED] Each coordinate is bounded by the l1 norm. -/
theorem natAbs_coord_le_latticeL1 (x : Site dd) (i : Fin dd) : (x i).natAbs ≤ latticeL1 x :=
  Finset.single_le_sum (f := fun j => (x j).natAbs) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- [PROVED] A walk of 
 adjacent steps from the origin has every coordinate bounded by 
. -/
theorem natAbs_coord_le_of_walk {n : ℕ} (w : Fin (n + 1) → Site dd) (h0 : w 0 = 0)
    (hadj : ∀ i : Fin n, spreadAdj (d := dd) 1 (w i.castSucc) (w i.succ))
    (j : Fin (n + 1)) (i : Fin dd) : (w j i).natAbs ≤ n := by
  have h1 := natAbs_coord_le_latticeL1 (w j) i
  have h2 := latticeL1_walk_le w hadj j
  rw [h0] at h2
  have h3 : latticeL1 (0 : Site dd) = 0 := by simp [latticeL1]
  rw [h3] at h2
  have h4 : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  omega

/-- [PROVED] The reverse walk bound: the endpoint's l1 norm exceeds the j-th site's by at most the
number of remaining steps. -/
theorem latticeL1_last_le_add {n : ℕ} (w : Fin (n + 1) → Site dd)
    (hadj : ∀ i : Fin n, spreadAdj (d := dd) 1 (w i.castSucc) (w i.succ)) :
    ∀ j : Fin (n + 1), latticeL1 (w (Fin.last n)) ≤ latticeL1 (w j) + (n - (j : ℕ)) := by
  intro j
  induction j using Fin.reverseInduction with
  | last => simp
  | cast i ih =>
      have hstep : latticeL1 (w i.succ) ≤ latticeL1 (w i.castSucc) + 1 :=
        latticeL1_le_add_one (hadj i)
      have hval : ((i.succ : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by simp
      rw [hval] at ih
      have hlt : (i : ℕ) + 1 ≤ n := by
        have := i.isLt
        omega
      have hcast : ((i.castSucc : Fin (n + 1)) : ℕ) = (i : ℕ) := Fin.val_castSucc i
      rw [hcast]
      have harith : n - (i : ℕ) = (n - ((i : ℕ) + 1)) + 1 := by omega
      rw [harith]
      linarith

/-- [PROVED] Geodesic tightness: a length-
 walk from the origin whose end has l1 norm at least 

raises the l1 norm by exactly one at every step. -/
theorem latticeL1_walk_tight {n : ℕ} (w : Fin (n + 1) → Site dd) (h0 : w 0 = 0)
    (hadj : ∀ i : Fin n, spreadAdj (d := dd) 1 (w i.castSucc) (w i.succ))
    (hlast : n ≤ latticeL1 (w (Fin.last n))) :
    ∀ j : Fin (n + 1), latticeL1 (w j) = (j : ℕ) := by
  intro j
  have h1 := latticeL1_walk_le w hadj j
  have h2 := latticeL1_last_le_add w hadj j
  have h5 : latticeL1 (0 : Site dd) = 0 := by simp [latticeL1]
  rw [h0, h5] at h1
  have h4 : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  omega

/-- [PROVED] The set of length-
 walks from the origin with adjacent steps is finite: every coordinate
lies in [-n, n]. -/
theorem finite_walks (n : ℕ) :
    {w : Fin (n + 1) → Site dd | w 0 = 0 ∧
      (∀ i : Fin n, spreadAdj (d := dd) 1 (w i.castSucc) (w i.succ))}.Finite := by
  classical
  refine (Set.finite_range (fun g : Fin (n + 1) → Fin dd → Fin (2 * n + 1) =>
    fun (j : Fin (n + 1)) (i : Fin dd) => (g j i : ℤ) - (n : ℤ))).subset ?_
  rintro w ⟨h0, hadj⟩
  have habs : ∀ j i, |(w j i : ℤ)| ≤ (n : ℤ) := by
    intro j i
    have h1 : ((w j i).natAbs : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast natAbs_coord_le_of_walk w h0 hadj j i
    rwa [Int.natCast_natAbs] at h1
  refine ⟨fun j i => ⟨(w j i + (n : ℤ)).toNat, ?_⟩, ?_⟩
  · have h2 := abs_le.mp (habs j i)
    have h3 : (0 : ℤ) ≤ w j i + (n : ℤ) := by linarith [h2.1]
    have h4 : (w j i + (n : ℤ)).toNat ≤ 2 * n := by
      have h6 : ((w j i + (n : ℤ)).toNat : ℤ) = w j i + n := Int.toNat_of_nonneg h3
      have h7 : w j i + (n : ℤ) ≤ 2 * (n : ℤ) := by linarith [h2.2]
      omega
    omega
  · funext j i
    have h2 := abs_le.mp (habs j i)
    have h3 : (0 : ℤ) ≤ w j i + (n : ℤ) := by linarith [h2.1]
    have h6 : ((w j i + (n : ℤ)).toNat : ℤ) = w j i + n := Int.toNat_of_nonneg h3
    show ((w j i + (n : ℤ)).toNat : ℤ) - (n : ℤ) = w j i
    linarith

/-- [PROVED] A unit step changes at most one coordinate. -/
theorem exists_step_coord {a b : Site dd} (h : spreadAdj (d := dd) 1 a b) :
    ∃ i : Fin dd, ∀ k : Fin dd, k ≠ i → b k = a k := by
  classical
  obtain ⟨hpos, hle⟩ := h
  by_cases hdd : dd = 0
  · have hzero : (∑ k : Fin dd, (a k - b k).natAbs) = 0 := by
      haveI : IsEmpty (Fin dd) := by rw [hdd]; infer_instance
      simp
    rw [hzero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · have hnonempty : Nonempty (Fin dd) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hdd)
    obtain ⟨i0⟩ := hnonempty
    by_contra hc
    push_neg at hc
    obtain ⟨k0, hk0, hne0⟩ := hc i0
    obtain ⟨k1, hk1, hne1⟩ := hc k0
    have hsub : ({k0, k1} : Finset (Fin dd)) ⊆ Finset.univ := Finset.subset_univ _
    have hle2 : ∑ k ∈ ({k0, k1} : Finset (Fin dd)), (a k - b k).natAbs
        ≤ ∑ k : Fin dd, (a k - b k).natAbs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Nat.zero_le _)
    have hp0 : 1 ≤ (a k0 - b k0).natAbs := by omega
    have hp1 : 1 ≤ (a k1 - b k1).natAbs := by omega
    have hpair : ∑ k ∈ ({k0, k1} : Finset (Fin dd)), (a k - b k).natAbs
        = (a k0 - b k0).natAbs + (a k1 - b k1).natAbs :=
      Finset.sum_pair (Ne.symm hk1)
    have hbig : 2 ≤ ∑ k : Fin dd, (a k - b k).natAbs := by
      calc (2 : ℕ) = 1 + 1 := rfl
        _ ≤ (a k0 - b k0).natAbs + (a k1 - b k1).natAbs := add_le_add hp0 hp1
        _ = ∑ k ∈ ({k0, k1} : Finset (Fin dd)), (a k - b k).natAbs := hpair.symm
        _ ≤ ∑ k : Fin dd, (a k - b k).natAbs := hle2
    omega

end MSF10
