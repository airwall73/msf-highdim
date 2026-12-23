module

public import Insertion.Defect
public import Insertion.ParitySum

@[expose] public section


/-! S12 and S14. The signed bounds use one expansion with positive
order estimates. Uniqueness transfers the absolute budget to every
ordinary expansion. All line numbers refer to revision 9df3e54. -/
noncomputable section
namespace C710.HKS

open Filter Topology Finset Lace Criterion Bootstrap Symbol Spectral CubeStep
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {f g : Site d → ℝ}

theorem profile_bound {z j T N M : ℝ}
    (hz : 1 ≤ z) (hj : j ≤ 1) (ht : 0 ≤ T) (hn : 993/1000 ≤ N)
    (hm : z*M < 1) (hv : N-M ≤ 678/10000*(1-j)) (he : T*(1-z*(j*N)) = N) :
    (1-j)*T ≤ 1074/1000 := by
  have hd : (1-j)*(N-678/10000) ≤ 1-z*(j*N) := by
    have hb : (1-j)*(N-678/10000) ≤ M-j*N := by linarith
    have ha := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ z)
    have hc := mul_le_mul_of_nonneg_right hz (mul_nonneg (sub_nonneg.mpr hj)
      (by linarith : 0 ≤ N-678/10000))
    linarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < N-678/10000)
  linarith [mul_le_mul_of_nonneg_left hd ht]

theorem Budget.low (h : Admissible S) (hne : S.Nonempty)
    (hs : Summable (tau S p)) (hp : 1 ≤ z S p) (hpc : z S p < zc S)
    (hf : Summable f) (he : Angular.Eqn S p f) (hb : Budget S f) : Low S p := by
  have hM : 1-55/10000 ≤ 1+(fourier f 0).re := by
    have hv := le_of_tendsto hf.hasSum.neg (Eventually.of_forall hb.negative.mass)
    rw [fourier_zero,Complex.ofReal_re]
    linarith
  have hc : 0 < zc S := by linarith
  have ho : z S p * (1+(fourier f 0).re) < 1 := by
    have hr := (Spectral.origin h hf hc (he 0)).2
    rw [denominator_eq h.finite hf, step_zero h.finite hc,one_mul,numerator_eq hf] at hr
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero] at hr
    linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ z S p)]
  intro k hk
  have hmass := le_of_tendsto hf.abs.hasSum (Eventually.of_forall hb.absolute.mass)
  have hn : 993/1000 ≤ 1+(fourier f k).re := by
    have ht : |(fourier f k).re| ≤ ∑' x, |f x| := by
      refine (Complex.abs_re_le_norm _).trans
        ((norm_tsum_le_tsum_norm (summable_series hf k).norm).trans ?_)
      simp [character,Complex.norm_exp,Real.norm_eq_abs]
    linarith [(abs_le.mp ht).1]
  have hv : 1+(fourier f k).re - (1+(fourier f 0).re) ≤ 678/10000*(1-stepSymbol S k) := by
    have hl : -Angular.loss f k ≤ 678/10000*(1-stepSymbol S k) := by
      apply le_of_tendsto (Angular.loss_sum hf k).neg
      exact Eventually.of_forall fun s => by simpa [weight] using hb.negative.loss k hk s
    unfold Angular.loss at hl
    linarith
  exact profile_bound hp (abs_le.mp (step_abs_le h.finite hne k)).2
    (positive_fourier h hs k) hn ho hv (Angular.ratio h hf he k)

theorem equation_unique (h : Admissible S) (hf : Summable f) (hg : Summable g)
    (he : Angular.Eqn S p f) (he' : Angular.Eqn S p g) : f = g := by
  have hh : fourier f = fourier g := by
    funext k
    have ha := (mul_comm _ _).trans (he k)
    have hb := (mul_comm _ _).trans (he' k)
    rw [denominator_eq h.finite hf] at ha
    rw [denominator_eq h.finite hg] at hb
    have hu := unique_numerator ha hb
    rw [numerator_eq hf,numerator_eq hg] at hu
    exact add_left_cancel hu
  funext x
  have hi := invert hf x
  rw [hh,invert hg] at hi
  exact Complex.ofReal_injective hi.symm

/-- Open positive diagram comparison, lines 450–456, 477–506.
Only one witness needs the extra per-order estimates. The general
BCHSS majorant in Expansion by itself gives coarser bounds. -/
def Positive (S : Set (Site d)) : Prop :=
  Common S → ∀ p, 1 ≤ z S p → z S p < zc S →
    ((z S p = 1 ∧ neighbourCost S p ≤ ENNReal.ofReal (1850/10^6)) ∨
     (Inside S p ∧ MarkedBounds S p ∧
      neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6)))) →
    ∃ a R, Expansion S p a R ∧ a 0 0 = 0 ∧ Orders S a

theorem Positive.tests (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S) (hc : Common S)
    (ho : Positive S) : LowTests S ∧ Joint S := by
  have hn := steps_exist (by omega : 0 < d) h
  have key (p) (hp : 1 ≤ z S p) (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p) :
      ∃ f, Summable f ∧ Angular.Eqn S p f ∧ Budget S f := by
    obtain ⟨a,R,he,h0,ha⟩ := ho hc p hp hpc (by
      rcases hi with hz | hi
      · exact .inl ⟨hz,hc.start p hz⟩
      have hr := hi.regular_step h hn (lit.decay p hpc)
      exact .inr ⟨hi,Marked.marked hd h hu hi.1 hr,hc.next p hi.1 hr⟩)
    obtain ⟨hs,hq⟩ := coarse_equation hd h hu hc lit hp hpc hi he h0
    exact ⟨kernel a,hs,hq,ha.budget h hn he.nonneg⟩
  have low (p) (hp : 1 ≤ z S p) (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p) :
      Low S p := by
    obtain ⟨f,hs,hq,hb⟩ := key p hp hpc hi
    exact hb.low h hn (lit.decay p hpc) hp hpc hs hq
  refine ⟨⟨fun _ p hz hpc _ => low p hz.ge hpc (.inl hz),
    fun _ p hp hpc hi _ _ => low p hp hpc (.inr hi)⟩,?_⟩
  intro p hp hpc hi a R he h0
  obtain ⟨f,hs,hq,hb⟩ := key p hp hpc hi
  obtain ⟨hs',hq'⟩ := coarse_equation hd h hu hc lit hp hpc hi he h0
  rw [equation_unique h hs' hs hq' hq]
  refine ⟨7/1000,by norm_num,hb.absolute.mass,?_⟩
  rw [show (181:ℝ)/1000-7/1000 = 174/1000 by norm_num]
  exact hb.absolute.loss

end C710.HKS
