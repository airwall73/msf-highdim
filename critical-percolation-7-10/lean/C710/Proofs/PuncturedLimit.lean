module

public import C710.Proofs.PointLimit
public import C710.Proofs.BoxMean

@[expose] public section


/-! Weak tests on the punctured torus via finite truncation. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}

/-- D12, lines 399–401. A test supported away from zero and its first
derivative both vanish on a common smaller ball. -/
theorem away_derivative {φ ψ : Frequency d → ℝ}
    (hh : ∀ k, HasDerivAt (fun t : ℝ => φ (k + Pi.single i t)) (ψ k) 0)
    (hz : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ torusBox d, frequencyNorm k ≤ ε → φ k = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ torusBox d, frequencyNorm k ≤ ε → ψ k = 0 := by
  obtain ⟨ε,hε,he⟩ := hz
  refine ⟨min ε 1 / 2,by positivity,?_⟩
  intro k _ hk
  have hl : frequencyNorm k < min ε 1 := by linarith [show 0 < min ε 1 by positivity]
  have hc : Continuous (frequencyNorm (d := d)) := by unfold frequencyNorm; fun_prop
  have ht : Tendsto (fun t : ℝ => k + Pi.single i t) (𝓝 0) (𝓝 k) := by
    simpa only [Pi.single_zero,add_zero] using (path_smooth i k).continuous.tendsto 0
  have heq : (fun t => φ (k + Pi.single i t)) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [ht.eventually (hc.continuousAt.eventually (gt_mem_nhds hl))] with t ht'
    apply he _ _ (ht'.le.trans (min_le_left ..))
    have hq : ‖k + Pi.single i t‖ ≤ Real.pi :=
      (Marked.norm_le _).trans ((ht'.le.trans (min_le_right ..)).trans (by linarith [Real.pi_gt_three]))
    have hb (l : Fin d) := abs_le.mp ((norm_le_pi_norm (k + Pi.single i t) l).trans hq)
    exact ⟨fun l => (hb l).1,fun l => (hb l).2⟩
  rw [← (hh k).deriv,heq.deriv_eq,deriv_const]

theorem domination (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W)
    (hj : j ≤ d-2) {φ : Frequency d → ℝ} (hφ : Continuous φ)
    (hz : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ torusBox d, frequencyNorm k ≤ ε → φ k = 0) (x : Site d) :
    ∃ Z : Frequency d → ℝ, Integrable Z (torusMeasure d) ∧
      ∀ n, ∀ᵐ k ∂torusMeasure d, ‖weight φ (approx N F i (L n) j) k * mode x k‖ ≤ Z k := by
  obtain ⟨C,hC,hq⟩ := uniform hd h ht hj
  obtain ⟨ε,hε,he⟩ := hz
  obtain ⟨K,hK⟩ := (show IsCompact (torusBox d) from isCompact_Icc).exists_bound_of_continuousOn
    hφ.continuousOn
  let M := ((d:ℝ)*Real.pi)^d
  let Z (k) := C * (1+M*W k) / ε^(j+2)
  have hi : Integrable Z (torusMeasure d) :=
    (((integrable_const _).add (ht.weight.const_mul M)).const_mul _).div_const _
  refine ⟨_,hi.const_mul |K|,?_⟩
  intro n
  filter_upwards [ht.points] with k hk
  obtain ⟨p,v,hp⟩ := hk
  have hw := (hp.control n).one
  have hm : 0 ≤ M := by unfold M; positivity
  rw [norm_mul,mode_norm,mul_one,weight,norm_mul,Complex.norm_real]
  rcases le_or_gt (frequencyNorm k) ε with hr|hr
  · rw [he k hp.box hr,norm_zero,zero_mul]
    unfold Z
    positivity
  refine mul_le_mul ((hK _ hp.box).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _)
  have hu : frequencyNorm k ≤ d * Real.pi := (frequency_le (by omega) _).trans
    (mul_le_mul_of_nonneg_left (radius hp.box) (by positivity))
  unfold Z
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hr.le _) (norm_nonneg _)).trans
    ((hq k p v hp n).trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.pos.le hu _) (zero_le_one.trans hw))) hC

theorem coeff_limit (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W)
    (hj : j ≤ d-2) {φ : Frequency d → ℝ} (hφ : Continuous φ)
    (hz : ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ torusBox d, frequencyNorm k ≤ ε → φ k = 0) (x : Site d) :
    Tendsto (fun n => inverseCoeff (weight φ (approx N F i (L n) j)) x) atTop
      (𝓝 (inverseCoeff (weight φ (limit N F i L j)) x)) := by
  obtain ⟨Z,hi,hZ⟩ := domination hd h ht hj hφ hz x
  unfold inverseCoeff
  apply tendsto_integral_of_dominated_convergence Z
  · intro n
    have hc := (directional_smooth (clip_smooth (ht.ge n) (ht.cut n) N) i j).continuous
    exact (((Complex.continuous_ofReal.comp hφ).mul hc).mul (mode_continuous x)).aestronglyMeasurable
  · exact hi
  · exact hZ
  filter_upwards [ht.points] with k hk
  obtain ⟨p,v,hp⟩ := hk
  exact ((hp.converges ht _ hj).1.const_mul _).mul_const _

/-- D12, lines 399–401. The actual punctured quotient derivatives
obey the weak integration-by-parts identity for every admissible test. -/
theorem punctured (hd : 7 ≤ d) (h : Input N F a c) (ht : Sequence N F i b L W)
    (hj : j < d-2) :
    Punctured i (limit N F i L j) (limit N F i L (j+1)) := by
  intro φ ψ hφ hψ hf hd' hz x
  apply tendsto_nhds_unique (coeff_limit hd h ht hj hφ hz x)
  apply (((coeff_limit hd h ht hj.le hφ hz x).const_mul _).sub
    (coeff_limit hd h ht hj.le hψ (away_derivative hd' hz) x)).congr'
  exact .of_forall fun n => (test (clip_steps (ht.ge n) (ht.cut n) N i j)
    φ ψ hφ hψ hf hd' hz x).symm

end C710.Deconvolution.Endpt
