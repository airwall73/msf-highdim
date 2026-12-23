module

public import Insertion.Angular

@[expose] public section


/-! S12–S14, lines 470–486, 495–511. Absolute convergence *before*
the sharp bootstrap. At z=1, the nonnegative first-step defect has
mass one. Its transform gives the coarse constant 2, enough to sum
the ordinary BCHSS blocks without assuming the Fourier test. -/
noncomputable section
namespace C710.HKS

open Filter Topology Finset Lace Criterion Bootstrap Numeric Spectral CubeStep
  MeasureTheory Diagrams
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem at_one_regular (h : Admissible S) (hs : Summable (tau S p))
    (hz : z S p = 1) (hpc : 0 < zc S) : Regular S p 2 := by
  let f := fun x => numerator (average S (tau S p)) x - tau S p x
  have hf : Summable f := (numerator_sum (average_summable h.finite hs)).sub hs
  have hn (x) : 0 ≤ f x := by
    have he := Deletion.first_step h p x
    have ha : smeared S p x = ENNReal.ofReal (average S (tau S p) x) := by
      rw [smeared,hz,ENNReal.ofReal_one,one_mul,conv,average_sum h.finite,
        tsum_eq_sum (s := h.finite.toFinset),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun y _ => show 0 ≤ tau S p (x-y) from measureReal_nonneg),mul_sum]
      · refine sum_congr rfl fun y hy => ?_
        rw [positiveStep,stepKernel,Set.indicator_of_mem (h.finite.mem_toFinset.mp hy)]
        rfl
      · intro y hy
        have hny : y ∉ S := fun h' => hy (h.finite.mem_toFinset.mpr h')
        simp [positiveStep,stepKernel,hny]
    have hav : 0 ≤ average S (tau S p) x := by
      rw [average_sum h.finite]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => measureReal_nonneg)
    have hb : 0 ≤ (if x = 0 then 1 else 0 : ℝ) := by split <;> norm_num
    have hat : Spread.atom d x = ENNReal.ofReal (if x = 0 then 1 else 0 : ℝ) := by
      unfold Spread.atom; split <;> simp
    rw [Pi.add_apply,hat,ha,← ENNReal.ofReal_add hb hav,positiveTau] at he
    exact sub_nonneg.mpr ((ENNReal.ofReal_le_ofReal_iff (add_nonneg hb hav)).mp he)
  have ht (k) : fourier f k = 1 + fourier (stepKernel S) k * fourier (tau S p) k -
      fourier (tau S p) k := by
    have ha := average_summable h.finite hs
    have hc : fourier (average S (tau S p)) k = _ := (average_eq h.finite hs k).tsum_eq
    rw [← hc,← numerator_eq ha]
    apply HasSum.tsum_eq
    refine ((summable_series (numerator_sum ha) k).hasSum.sub
      (summable_series hs k).hasSum).congr_fun fun x => ?_
    simp [f,sub_mul]
  have hsum : ∑' x, f x = 1 := by
    have hh := ht 0
    rw [fourier_zero f,step_zero h.finite hpc] at hh
    exact_mod_cast (hh.trans (by ring : (1:ℂ)+1*fourier (tau S p) 0-fourier (tau S p) 0 = 1))
  refine ⟨hs,fun k _ _ => ?_⟩
  have hb : ‖fourier f k‖ ≤ 1 := by
    refine (norm_tsum_le_tsum_norm (summable_series hf k).norm).trans ?_
    simpa [character,Complex.norm_exp,Real.norm_eq_abs,abs_of_nonneg (hn _)] using hsum.le
  rw [show ((1-stepSymbol S k : ℝ) : ℂ)*fourier (tau S p) k = 1-fourier f k by
    rw [ht,← Walk.real_step h,Complex.ofReal_sub,Complex.ofReal_one]; ring]
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

theorem coarse (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hc : Common S)
    (hr : Regular S p 2) (hz : z S p ≤ 101/100) :
    tDiagram S p ≠ ⊤ ∧ blockBound S p (1/4) := by
  have hZ := ENNReal.ofReal_le_ofReal hz
  have hv : vDiagram S p ≤ ENNReal.ofReal (1/20) := by
    rw [Diagrams.v_eq, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    have h0 := conv_mono (le_refl (positiveStep S)) (Spread.triple_le (Deletion.first_step h p)) x
    simp only [Spread.conv_add, Spread.conv_atom_right, Spread.two_steps, Pi.add_apply] at h0
    have hu' (n : ℕ) (hn : n ≤ 3) {b : ℝ} (he : walkIntegral S n ≤ b) :
        ENNReal.ofReal (z S p) *
          conv (conv (positiveStep S) (positiveStep S)) (convPow (positiveTau S p) n) x ≤
        ENNReal.ofReal (101/100) * ENNReal.ofReal (2^n*b) := by
      rw [← Spread.pow_two]
      exact mul_le_mul' hZ ((unscaled (by omega : 2*n < d) h hu hr x).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by positivity))))
    refine (mul_le_mul' hZ (h0.trans (add_le_add (add_le_add (add_le_add
      ((Spread.step_le S x).trans (ENNReal.ofReal_le_ofReal hc.step))
        (hu' 1 (by decide) hc.e1)) (hu' 2 (by decide) hc.e2)) (hu' 3 (by decide) hc.e3)))).trans ?_
    simp only [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 101/100)]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have ht := (Spread.t_le (Deletion.first_step h p)).trans
    (add_le_add le_rfl (mul_le_mul' (le_refl (3:ℝ≥0∞)) hv))
  refine ⟨ne_top_of_le_ne_top (by finiteness) ht,?_⟩
  refine (mul_le_mul' (mul_le_mul' (le_refl (2:ℝ≥0∞)) hv) ht).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem coarse_equation (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hc : Common S) (lit : Literature S)
    (hp : 1 ≤ z S p) (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p)
    {a R : ℕ → Site d → ℝ} (he : Expansion S p a R) (h0 : a 0 0 = 0) :
    Summable (kernel a) ∧ Angular.Eqn S p (kernel a) := by
  have hn := steps_exist (by omega : 0 < d) h
  have hs := lit.decay p hpc
  have hr : Regular S p 2 ∧ z S p ≤ 101/100 := by
    rcases hi with hz | hi
    · exact ⟨at_one_regular h hs hz (by linarith),by linarith⟩
    exact ⟨⟨hs,fun k hk hn' => ((hi.regular_step h hn hs).g₂ k hk hn').trans
      (by norm_num)⟩,hi.1⟩
  obtain ⟨ht,hb⟩ := coarse hd h hu hc hr.1 hr.2
  obtain ⟨ha,ha'⟩ := multiplier h hn hs (lit.bk p).double ht hb (by norm_num) he h0
  exact ⟨ha,fun k => (mul_comm _ _).trans (ha' k)⟩

end C710.HKS
