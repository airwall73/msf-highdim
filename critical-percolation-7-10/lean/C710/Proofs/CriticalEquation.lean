module

public import C710.Proofs.Compactness
public import C710.Proofs.Marked

@[expose] public section


/-! Zero momentum and the critical lace multipliers of §2.3. -/

noncomputable section
namespace C710.Lace

open MeasureTheory Filter Topology Finset

variable {d : ℕ} {S : Set (Site d)} {u : ℕ → Site d → ℝ}
  {f : Site d → ℝ} {p : ℕ → unitInterval}

/-- L07, lines 195–199. The outstanding subcritical lace equation along
the chosen approach. It is needed at all frequencies, including zero. -/
def Equation (S : Set (Site d)) (p : ℕ → unitInterval) (u : ℕ → Site d → ℝ) : Prop :=
  ∀ n k, fourier (denominator S (z S (p n)) (u n)) k * fourier (tau S (p n)) k =
    fourier (numerator (u n)) k

/-- LAB and G15, line 312. Susceptibility divergence on approaching the
critical parameter, together with the subcriticality and convergence
conditions on this sequence. -/
structure Approach (S : Set (Site d)) (p : ℕ → unitInterval) : Prop where
  below : ∀ n, z S (p n) < zc S
  increasing : StrictMono (fun n => z S (p n))
  limit : Tendsto (fun n => z S (p n)) atTop (𝓝 (zc S))
  divergence : Tendsto (fun n => ∑' x, tau S (p n) x) atTop atTop

/-- K06, line 312. A nonempty interval of subcritical parameters implies z_c > 0. -/
theorem Approach.positive (h : Approach S p) : 0 < zc S :=
  lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (p 0).property.1) (h.below 0)

/-- K01 and K06, lines 309–312. Both the increasing approach and
critical divergence survive subsequence selection. -/
theorem Approach.subseq (h : Approach S p) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Approach S (p ∘ φ) :=
  ⟨fun _ => h.below _, h.increasing.comp hφ, h.limit.comp hφ.tendsto_atTop,
    h.divergence.comp hφ.tendsto_atTop⟩

/-- K05, lines 309–310. Summable spatial coefficients give absolutely
summable Fourier series at every frequency. -/
theorem summable_series (hf : Summable f) (k : Frequency d) :
    Summable fun x => (f x : ℂ) * character k x := by
  apply Summable.of_norm
  simpa [character, Complex.norm_exp] using hf.norm

/-- K05, line 310. Uniform control of the multiplier error by the ℓ¹ distance. -/
theorem difference {g : Site d → ℝ} (hf : Summable f) (hg : Summable g) (k : Frequency d) :
    ‖fourier f k - fourier g k‖ ≤ ∑' x, |f x - g x| := by
  unfold fourier
  rw [← (summable_series hf k).tsum_sub (summable_series hg k)]
  refine (norm_tsum_le_tsum_norm ((summable_series hf k).sub (summable_series hg k)).norm).trans ?_
  exact le_of_eq (tsum_congr fun x => by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp [character, Complex.norm_exp])

/-- K05, line 310. Adding the origin atom preserves summability. -/
theorem numerator_sum (hf : Summable f) : Summable (numerator f) :=
  (hasSum_ite_eq (0 : Site d) (1 : ℝ)).summable.add hf

/-- K05, lines 309–310. The transformed numerator is one plus the lace series. -/
theorem numerator_eq (hf : Summable f) (k : Frequency d) :
    fourier (numerator f) k = 1 + fourier f k := by
  apply HasSum.tsum_eq
  refine ((hasSum_ite_eq (0 : Site d) (1 : ℂ)).add (summable_series hf k).hasSum).congr_fun ?_
  intro x
  by_cases hx : x = 0 <;> simp [numerator, hx, character]

/-- K02 and K05, lines 309–310. Moving a finite-range step to the Fourier side
gives the product D̂ N̂, with no positivity assumption on N. -/
theorem average_eq (hs : S.Finite) (hf : Summable f) (k : Frequency d) :
    HasSum (fun x => (average S f x : ℂ) * character k x)
      (fourier (stepKernel S) k * fourier f k) := by
  have ha (y : Site d) : HasSum (fun x => (f (x-y) : ℂ) * character k x)
      (character k y * fourier f k) := by
    have ht := (Equiv.subRight y).hasSum_iff.mpr (summable_series hf k).hasSum
    refine (ht.mul_left (character k y)).congr_fun ?_
    intro x
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [mul_left_comm, character, character, character, ← Complex.exp_add]
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib, Complex.ofReal_sub]
    congr 2
    ring
  have ht := hasSum_sum (s := hs.toFinset) (f := fun y x => (f (x-y) : ℂ) * character k x)
    (a := fun y => character k y * fourier f k) (fun y _ => ha y)
  have hd : fourier (stepKernel S) k =
      ((degree S : ℂ)⁻¹) * ∑ y ∈ hs.toFinset, character k y := by
    rw [fourier, tsum_eq_sum (s := hs.toFinset), mul_sum]
    · refine sum_congr rfl fun y hy => ?_
      simp [stepKernel, hs.mem_toFinset.mp hy]
    intro y hy
    have hn : y ∉ S := fun h => hy (hs.mem_toFinset.mpr h)
    simp [stepKernel, hn]
  rw [hd, mul_assoc, sum_mul]
  refine (ht.mul_left _).congr_fun ?_
  intro x
  rw [average_sum hs]
  push_cast
  rw [← sum_mul, mul_assoc]

/-- K02 and K05, lines 309–310. Exact multiplier of the denominator. -/
theorem denominator_eq (hs : S.Finite) (hf : Summable f) (z : ℝ) (k : Frequency d) :
    fourier (denominator S z f) k =
      1 - z * (fourier (stepKernel S) k * fourier (numerator f) k) := by
  apply HasSum.tsum_eq
  refine ((hasSum_ite_eq (0 : Site d) (1 : ℂ)).sub
    ((average_eq hs (numerator_sum hf) k).mul_left (z : ℂ))).congr_fun ?_
  intro x
  by_cases hx : x = 0 <;> simp [denominator, hx, character, mul_assoc]

/-- K06, line 312. At zero frequency the transform is the total mass. -/
theorem fourier_zero (a : Site d → ℝ) : fourier a 0 = ((∑' x, a x : ℝ) : ℂ) := by
  simp [fourier, character, Complex.ofReal_tsum]

/-- K06, line 312. The normalized step has unit Fourier value at zero. -/
theorem step_zero (hs : S.Finite) (hz : 0 < zc S) : fourier (stepKernel S) 0 = 1 := by
  have hm : 0 < (degree S : ℝ) := by
    exact pos_of_mul_pos_left hz (pc S).property.1
  rw [fourier_zero, tsum_eq_sum (s := hs.toFinset)]
  · have he (x) (hx : x ∈ hs.toFinset) : stepKernel S x = (degree S : ℝ)⁻¹ :=
      Set.indicator_of_mem (hs.mem_toFinset.mp hx) _
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hs]
    change (((degree S : ℝ) * (degree S : ℝ)⁻¹ : ℝ) : ℂ) = 1
    rw [mul_inv_cancel₀ hm.ne', Complex.ofReal_one]
  intro x hx
  exact Set.indicator_of_notMem (fun h => hx (hs.mem_toFinset.mpr h)) _

/-- K06, line 312. At zero the lace equation solves for N̂_z as
χ/(1 + zχ), written as the reciprocal of z + 1/χ when χ is positive. -/
theorem zero_equation (hs : S.Finite) (ha : Approach S p) (he : Equation S p u)
    (n : ℕ) (hu : Summable (u n)) (hc : 0 < ∑' x, tau S (p n) x) :
    (fourier (numerator (u n)) 0).re = (z S (p n) + (∑' x, tau S (p n) x)⁻¹)⁻¹ := by
  have hh := he n 0
  rw [denominator_eq hs hu, step_zero hs ha.positive, one_mul, fourier_zero,
    fourier_zero] at hh
  rw [fourier_zero, Complex.ofReal_re]
  have hr := congrArg Complex.re hh
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hr
  have hz : 0 ≤ z S (p n) := mul_nonneg (Nat.cast_nonneg _) (p n).property.1
  have hp : 0 < z S (p n) + (∑' x, tau S (p n) x)⁻¹ := by positivity
  rw [← one_div, eq_div_iff hp.ne']
  field_simp
  linarith

/-- K06, line 312. The critical numerator has strictly positive mass 1/z_c
and the critical denominator vanishes at zero. -/
theorem zero_limit (hs : S.Finite) (ha : Approach S p) (he : Equation S p u)
    (hc : Converges u f) : (fourier (numerator f) 0).re = (zc S)⁻¹ ∧
      0 < (fourier (numerator f) 0).re ∧ fourier (denominator S (zc S) f) 0 = 0 := by
  have ht : Tendsto (fun n => fourier (u n) 0) atTop (𝓝 (fourier f 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => difference (hc.source n) hc.target 0) hc.norm
  have hn : Tendsto (fun n => (fourier (numerator (u n)) 0).re) atTop
      (𝓝 (fourier (numerator f) 0).re) := by
    simp_rw [fun n => numerator_eq (hc.source n), numerator_eq hc.target]
    exact Complex.continuous_re.continuousAt.tendsto.comp (ht.const_add 1)
  have hi := ha.limit.add ha.divergence.inv_tendsto_atTop
  rw [add_zero] at hi
  have heq : (fourier (numerator f) 0).re = (zc S)⁻¹ := by
    apply tendsto_nhds_unique hn
    apply (hi.inv₀ ha.positive.ne').congr'
    filter_upwards [ha.divergence.eventually (eventually_gt_atTop 0)] with n hx
    exact (zero_equation hs ha he n (hc.source n) hx).symm
  refine ⟨heq, heq.symm ▸ inv_pos.mpr ha.positive, ?_⟩
  rw [denominator_eq hs hc.target, step_zero hs ha.positive, one_mul, fourier_zero]
  rw [fourier_zero, Complex.ofReal_re] at heq
  rw [heq, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast ha.positive.ne'), sub_self]

end C710.Lace
