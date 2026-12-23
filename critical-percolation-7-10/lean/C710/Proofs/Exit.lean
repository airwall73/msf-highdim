module

public import C710.Proofs.ContinuousDiagrams

@[expose] public section


/-! Proposition 4.1 for the actual Bernoulli family, with no external assumptions. -/
noncomputable section
namespace C710.Bootstrap

open MeasureTheory Filter Topology Finset
open scoped ENNReal

variable {a p : unitInterval}

theorem regular_tau (hp : p < pc nnSteps) (a : unitInterval) :
    Regular a p (positiveTau nnSteps) :=
  ⟨tau nnSteps,fun _ _ => measureReal_nonneg,nn_sum hp,fun _ hq => Coupling.tau_mono _ hq.2,
    fun x _ hq => (tau_continuous nn_admissible (hq.2.trans_lt hp) x).continuousWithinAt,
    fun _ _ _ => rfl⟩

theorem regular_step (a p : unitInterval) : Regular a p (fun _ => positiveStep nnSteps) := by
  refine ⟨fun _ => stepKernel nnSteps,?_,?_,fun _ _ => le_rfl,fun _ => continuousOn_const,
    fun _ _ _ => rfl⟩
  · intro _ x
    by_cases hx : x ∈ nnSteps <;> simp [stepKernel,hx]
  apply summable_of_ne_finset_zero (s := nn_admissible.finite.toFinset)
  intro y hy
  exact Set.indicator_of_notMem (fun h => hy (nn_admissible.finite.mem_toFinset.mpr h)) _

theorem square_le (x : Site 10) : euclidean x ^ 2 ≤ 10 * bracket x ^ 2 := by
  rw [euclidean,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : Fin 10, bracket x ^ 2 := by
      apply sum_le_sum
      intro i _
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Criterion.coordinate_bound x i) 2
    _ = _ := by simp

theorem regular_weight (hp : p < pc nnSteps) (a : unitInterval) :
    Regular a p (fun q x => ENNReal.ofReal (euclidean x ^ 2) * positiveTau nnSteps q x) := by
  have hn (q x) : 0 ≤ euclidean x ^ 2 * tau nnSteps q x :=
    mul_nonneg (sq_nonneg _) measureReal_nonneg
  refine ⟨fun q x => euclidean x ^ 2 * tau nnSteps q x,hn,?_,?_,?_,?_⟩
  · refine ((weighted_sum hp 2).mul_left 10).of_nonneg_of_le (hn p) (fun x => ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (square_le x) measureReal_nonneg
  · exact fun q hq x => mul_le_mul_of_nonneg_left (Coupling.tau_mono _ hq.2 x) (sq_nonneg _)
  · exact fun x _ hq => continuousWithinAt_const.mul
      (tau_continuous nn_admissible (hq.2.trans_lt hp) x).continuousWithinAt
  · intro q _ x
    exact (ENNReal.ofReal_mul (sq_nonneg _)).symm

/-- E02, line 543. The entire family of weighted convolutions W is
dominated and continuous on each closed subcritical interval. -/
theorem regular_W (hp : p < pc nnSteps) (a : unitInterval) (n l : ℕ) :
    Regular a p (fun q => W q n l) :=
  ((regular_weight hp a).convolve ((regular_tau hp a).power n)).convolve
    ((regular_step a p).power l)

/-- E02, line 543. Evaluate the first diagram at zero and take the
five other suprema off the origin, in exactly their printed order. -/
theorem weight_continuous (hp : p < pc nnSteps) (a : unitInterval) (i : Fin 6) :
    ContinuousOn (fun q => weights q i) (Set.Icc a p) := by
  fin_cases i
  · exact (regular_W hp a 1 6).entry 0
  · exact (regular_W hp a 0 0).sup
  · exact (regular_W hp a 1 0).sup
  · exact (regular_W hp a 1 1).sup
  · exact (regular_W hp a 1 2).sup
  · exact (regular_W hp a 1 3).sup

/-- E02, line 543. Both continuity hypotheses of the first-contact argument. -/
theorem subcritical_continuity : SubcriticalContinuity :=
  ⟨fun a _ _ hp => F2_continuous hp a,fun a _ _ hp => weight_continuous hp a⟩

/-- EXIT, lines 536–543. Proposition 4.1, with subcritical decay,
all seven continuity estimates and strict symbol positivity proved. -/
theorem exit : claim_firstExit := first_exit subcritical_continuity

end C710.Bootstrap
