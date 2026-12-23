module

public import C710.Proofs.HKSFunctions
public import C710.Proofs.GeneratingWalk

@[expose] public section


/-! Section 3. Weighted continuity up to the missing frequencies of the HKS quotient. -/
noncomputable section
namespace C710.HKS

open MeasureTheory Filter Topology Finset Lace Criterion Bootstrap
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q r a : unitInterval} {T : Site d → ℝ}

open Symbol

variable {C : ℝ} {k l : Frequency d}

theorem test_control (h : Admissible S) (hne : S.Nonempty) (hc : 0 < C)
    (hg : ∀ k ∈ torusBox d, frequencyNorm k ^ 2 ≤ C*(1-stepSymbol S k))
    (hr : regular S k l) {b : ℝ} (hs : Summable (fun x => bracket x ^ 2 * |T x|))
    (hb : HasSum (fun x => T x * (Real.cos (phase l x) * (Real.cos (phase k x)-1))) b) :
    |b|/comparison S k l ≤ (d:ℝ)^2*C*∑' x, bracket x ^ 2 * |T x| := by
  have hp := hr.2.2.1.trans_le (comparison_le h hne hr)
  rw [div_le_iff₀ hp, ← Real.norm_eq_abs, ← hb.tsum_eq]
  apply (norm_tsum_le_tsum_norm hb.summable.norm).trans
  rw [mul_right_comm, ← tsum_mul_left]
  refine hb.summable.norm.tsum_le_tsum ?_ (hs.mul_left _)
  intro x
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (angular_bound h hne hc hg hr x) (abs_nonneg _)).trans_eq
    (by ring)

theorem line_continuous (h : Admissible S) (hp : p < pc S) (a : unitInterval) (x : Site d) :
    ContinuousOn (fun q => line S q x) (Set.Icc a p) := by
  simp_rw [line_finite h]
  refine continuous_subtype_val.continuousOn.mul (continuousOn_finsetSum _ fun y _ q hq => ?_)
  exact (tau_continuous h (hq.2.trans_lt hp) _).continuousWithinAt

theorem line_distance (h : Admissible S) (hp : p < pc S) (hb : Tails.ConnectionBK S p)
    (hs : Summable (tau S p)) (hr : r ∈ Set.Icc a p) :
    Tendsto (fun q => ∑' x, bracket x ^ 2 * |line S q x - line S r x|)
      (𝓝[Set.Icc a p] r) (𝓝 0) := by
  have hh := distance_continuous (f := fun q x => bracket x ^ 2 * line S q x)
    (line_second h hb hs) (fun q hq x => by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (line_pos h q x))]
      exact mul_le_mul_of_nonneg_left (line_mono h hq.2 x) (sq_nonneg _))
    (fun x => continuousOn_const.mul (line_continuous h hp a x)) hr
  simpa only [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (bracket _)),sub_self,abs_zero,mul_zero,tsum_zero]
    using (hh r hr).tendsto

/-- S13, lines 502–506. The weighted ℓ¹ modulus controls the entire regular
supremum, without a joint limit for the individual ratios at zero. -/
theorem g3_continuous (hd : 0 < d) (h : Admissible S) (hne : S.Nonempty)
    (hp : p < pc S) (hb : ∀ q, Tails.ConnectionBK S q) (hs : Summable (tau S p))
    (a : unitInterval) : ContinuousOn (g3 S) (Set.Icc a p) := by
  obtain ⟨C,hc,hg⟩ := generated_gap hd h
  have hw (q) (hq : q ∈ Set.Icc a p) := line_second h (hb q) (earlier_sum hs hq.2)
  unfold g3
  simp_rw [← Set.image_univ]
  refine continuous_sup Set.univ_nonempty (test S) ?_ ?_
  · intro q hq
    let B := (d:ℝ)^2*C*∑' x, bracket x ^ 2 * |line S q x|
    refine ⟨max B 0,?_⟩
    rintro _ ⟨⟨k,l⟩,_,rfl⟩
    by_cases hr : regular S k l
    · simp only [test,ite_eq_left hr]
      apply le_max_of_le_left
      exact test_control h hne hc hg hr (by
        simp only [abs_of_nonneg (line_pos h _ _)]; exact hw q hq)
          (delta_sum h (earlier_sum hs hq.2) k l)
    · simp [test,hr]
  intro r hr
  refine ⟨fun q => (d:ℝ)^2*C*∑' x, bracket x ^ 2 * |line S q x - line S r x|,?_,?_⟩
  · simpa using (line_distance h hp (hb p) hs hr).const_mul ((d:ℝ)^2*C)
  rintro q hq ⟨k,l⟩ _
  by_cases ht : regular S k l
  · have hu := ht.2.2.1.trans_le (comparison_le h hne ht)
    simp only [test,ite_eq_left ht,← sub_div,abs_div,abs_of_pos hu]
    apply (div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) hu.le).trans
    refine test_control (T := fun x => line S q x - line S r x) h hne hc hg ht ?_ ?_
    · simpa only [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (bracket _))] using
        ((hw q hq).sub (hw r hr)).abs
    · simp only [sub_mul]
      exact (delta_sum h (earlier_sum hs hq.2) k l).sub (delta_sum h (earlier_sum hs hr.2) k l)
  · simp only [test,ite_eq_right ht,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (tsum_nonneg fun x => by positivity)

end C710.HKS
