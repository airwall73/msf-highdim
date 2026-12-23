module

public import C710.Proofs.WeightedContinuity
public import C710.Proofs.ClusterPositive

@[expose] public section


/-! Uniform continuity estimates in the parameter for Fourier suprema. -/
noncomputable section
namespace C710.Bootstrap

open MeasureTheory Filter Topology Finset
open scoped ENNReal

open Lace Criterion

variable {d : ℕ} {S : Set (Site d)} {a p : unitInterval} {I : Set unitInterval}

/-- E02 and S13, lines 503–506 and 543. A uniform difference bound
passes to the real supremum on any nonempty index set. -/
theorem continuous_sup {X : Type*} {K : Set X} (hK : K.Nonempty)
    (f : unitInterval → X → ℝ) (hb : ∀ q ∈ I, BddAbove (f q '' K))
    (hu : ∀ r ∈ I, ∃ D : unitInterval → ℝ, Tendsto D (𝓝[I] r) (𝓝 0) ∧
      ∀ q ∈ I, ∀ x ∈ K, |f q x - f r x| ≤ D q) :
    ContinuousOn (fun q => sSup (f q '' K)) I := by
  intro r hr
  obtain ⟨D,hD,h⟩ := hu r hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,hD.eventually (gt_mem_nhds hε)] with q hq he
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_le.mpr ⟨?_,?_⟩) he
  · rw [neg_le_sub_iff_le_add]
    apply csSup_le (hK.image _)
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (h q hq x hx)).1,le_csSup (hb q hq) (Set.mem_image_of_mem (f q) hx)]
  · rw [sub_le_iff_le_add]
    apply csSup_le (hK.image _)
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (h q hq x hx)).2,le_csSup (hb r hr) (Set.mem_image_of_mem (f r) hx)]

def profile (S : Set (Site d)) (p : unitInterval) (k : Frequency d) :=
  (1-stepSymbol S k) * (fourier (tau S p) k).re

theorem profile_bdd (h : Admissible S) (hne : S.Nonempty) (p : unitInterval) :
    BddAbove (profile S p '' torusBox d) := by
  refine ⟨2 * ∑' x, ‖tau S p x‖, ?_⟩
  rintro _ ⟨l, _, rfl⟩
  obtain ⟨hl, hr⟩ := abs_le.mp (Symbol.step_abs_le h.finite hne l)
  exact (mul_le_mul_of_nonneg_left (Symbol.fourier_le _ _) (sub_nonneg.mpr hr)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (tsum_nonneg fun _ => norm_nonneg _))

theorem fourier_diff {f g : Site d → ℝ} (hf : Summable f) (hg : Summable g)
    (k : Frequency d) : |(fourier f k).re - (fourier g k).re| ≤ ∑' x, |f x - g x| := by
  have ht := (cosine_sum hf k).sub (cosine_sum hg k)
  rw [← ht.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans
    (ht.summable.norm.tsum_le_tsum ?_ (hf.sub hg).abs)
  intro x
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem norm_distance (h : Admissible S) (hp : p < pc S) (hs : Summable (tau S p))
    {r : unitInterval} (hr : r ∈ Set.Icc a p) :
    Tendsto (fun q => ∑' x, |tau S q x - tau S r x|) (𝓝[Set.Icc a p] r) (𝓝 0) := by
  have hh := distance_continuous (f := tau S) hs (fun q hq x =>
    (abs_of_nonneg (show 0 ≤ tau S q x from measureReal_nonneg)).le.trans
      (Coupling.tau_mono S hq.2 x))
    (fun x q hq => (tau_continuous h (hq.2.trans_lt hp) x).continuousWithinAt) hr
  simpa only [sub_self,abs_zero,tsum_zero] using (hh r hr).tendsto

theorem earlier_sum (hs : Summable (tau S p)) {q : unitInterval} (hq : q ≤ p) :
    Summable (tau S q) :=
  hs.of_nonneg_of_le (fun _ => measureReal_nonneg) (Coupling.tau_mono S hq)

/-- E02 and S13, lines 503–506 and 543. Bound the difference of the
normalized transforms uniformly in frequency by twice the ℓ¹ distance. -/
theorem profile_continuous (h : Admissible S) (hne : S.Nonempty)
    (hp : p < pc S) (hs : Summable (tau S p)) (a : unitInterval) :
    ContinuousOn (fun q => sSup (profile S q '' torusBox d)) (Set.Icc a p) := by
  have hK : (torusBox d).Nonempty :=
    ⟨0,fun _ => neg_nonpos.mpr Real.pi_pos.le,fun _ => Real.pi_pos.le⟩
  refine continuous_sup hK (profile S) (fun q _ => profile_bdd h hne q) ?_
  intro r hr
  refine ⟨fun q => 2 * ∑' x, |tau S q x - tau S r x|,?_,?_⟩
  · simpa using (norm_distance h hp hs hr).const_mul 2
  intro q hq k _
  rw [profile,profile,← mul_sub,abs_mul]
  have hh : |1-stepSymbol S k| ≤ 2 := by
    have ht := abs_le.mp (Symbol.step_abs_le h.finite hne k)
    exact abs_le.mpr (by constructor <;> linarith)
  exact mul_le_mul hh (fourier_diff (earlier_sum hs hq.2) (earlier_sum hs hr.2) k)
    (abs_nonneg _) (by norm_num)

theorem nn_admissible : Admissible nnSteps := Geometry.ball_admissible 10 1 (by decide)

theorem nn_sum (hp : p < pc nnSteps) : Summable (tau nnSteps p) := by
  simpa using weighted_sum hp 0

/-- E02, line 543. Continuity of the actual bootstrap function F₂. -/
theorem F2_continuous (hp : p < pc nnSteps) (a : unitInterval) :
    ContinuousOn F2 (Set.Icc a p) :=
  continuousOn_const.mul (profile_continuous nn_admissible
    ⟨_,(unit_step _).mpr ⟨0,Or.inl rfl⟩⟩ hp (nn_sum hp) a)

end C710.Bootstrap
