module

public import Insertion.OrdinaryMass

@[expose] public section


/-! S12 and S14, lines 450–456, 491–506. The absolute mass and
the first bootstrap test follow for the ordinary expansion before
any angular estimates for the positive orders. -/
noncomputable section
namespace C710.HKS.Ordinary
open Filter Topology Finset Blocks Lace Criterion Bootstrap C710.Symbol CubeStep
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a E : ℕ → Site d → ℝ}

theorem ready (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hc : Common S) (hs : Summable (tau S p)) (hp : 1 ≤ z S p)
    (hi : z S p = 1 ∨ Inside S p) : Stage S p := by
  refine stage hd h hu hc hp ?_
  rcases hi with hz|hi
  · exact .inl ⟨hz,hc.start p hz⟩
  have hr := hi.regular_step h ⟨_,hu ⟨0,by omega⟩⟩ hs
  exact .inr ⟨hi,Marked.marked hd h hu hi.1 hr,hc.next p hi.1 hr⟩

theorem order_mass (h : Admissible S) (hs : Stage S p) (ha : Expansion S p a E)
    (n : ℕ) (s : Finset (Site d)) : ∑ x ∈ s, a (n+1) x ≤ 4680/10^6 * rate^n := by
  have hr : 0 ≤ rate := by norm_num [rate]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4680/10^6 * rate^n),
    ENNReal.ofReal_sum_of_nonneg (fun x _ => ha.nonneg _ x)]
  have hh (x) : ENNReal.ofReal (a (n+1) x) ≤ majorant S p n x := by
    simpa only [abs_of_nonneg (ha.nonneg _ _)] using ha.bound n x
  refine (sum_le_sum fun x _ => hh x).trans ((ENNReal.sum_le_tsum _).trans ?_)
  refine (majorant_cap h hs (blocks h hs) n).trans ?_
  unfold U R
  rw [← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (pow_nonneg hr _),← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [pow_nonneg hr n])

def rest (a : ℕ → Site d → ℝ) (x : Site d) := ∑' n, a (n+1) x

theorem rest_sum (h : Admissible S) (hs : Stage S p) (ha : Expansion S p a E) (x : Site d) :
    Summable (fun n => a (n+1) x) := by
  refine Summable.of_nonneg_of_le (fun _ => ha.nonneg _ _) (fun n => ?_)
    ((hasSum_geometric_of_lt_one (by norm_num [rate] : 0 ≤ rate)
      (by norm_num [rate])).mul_left (4680/10^6)).summable
  simpa using order_mass h hs ha n {x}

theorem rest_mass (h : Admissible S) (hs : Stage S p) (ha : Expansion S p a E)
    (s : Finset (Site d)) : ∑ x ∈ s, rest a x ≤ 4775/10^6 := by
  have ht := hasSum_sum (s := s) (f := fun x n => a (n+1) x)
    (fun x _ => (rest_sum h hs ha x).hasSum)
  have hg := (hasSum_geometric_of_lt_one (by norm_num [rate] : 0 ≤ rate)
    (by norm_num [rate])).mul_left (4680/10^6)
  exact (hasSum_le (fun n => order_mass h hs ha n s) ht hg).trans (by norm_num [rate])

theorem signed_tail (h : Admissible S) (hs : Stage S p) (ha : Expansion S p a E)
    (x : Site d) : |kernel a x - a 0 x| ≤ rest a x := by
  have hh : Summable (fun n => signed a (n+1) x) := by
    apply Summable.of_abs
    simpa [signed,abs_mul,abs_of_nonneg (ha.nonneg _ _)] using rest_sum h hs ha x
  have he : kernel a x = a 0 x + ∑' n, signed a (n+1) x := by
    rw [kernel,tsum_eq_zero_add' (f := fun n => signed a n x) hh]
    simp [signed]
  rw [he,add_sub_cancel_left]
  simpa [rest,Real.norm_eq_abs,signed,abs_mul,abs_of_nonneg (ha.nonneg _ _)]
    using norm_tsum_le_tsum_norm hh.norm

theorem negative_mass (h : Admissible S) (hs : Stage S p) (ha : Expansion S p a E)
    (s : Finset (Site d)) : ∑ x ∈ s, -kernel a x ≤ 4775/10^6 := by
  refine (sum_le_sum ?_).trans (rest_mass h hs ha s)
  intro x _
  linarith [(abs_le.mp (signed_tail h hs ha x)).1,ha.nonneg 0 x]

theorem absolute_mass (h : Admissible S) (hs : Stage S p) (ha : Expansion S p a E)
    (h0 : Row S (a 0) (Cost.B/2) (Cost.v₀/2)) (s : Finset (Site d)) :
    ∑ x ∈ s, |kernel a x| ≤ 6010/10^6 := by
  have ht (x) : |kernel a x| ≤ a 0 x + rest a x := by
    have h1 := abs_le.mp (signed_tail h hs ha x)
    exact abs_le.mpr ⟨by linarith [h1.1,ha.nonneg 0 x],by linarith [h1.2]⟩
  apply (sum_le_sum fun x _ => ht x).trans
  rw [sum_add_distrib]
  exact (add_le_add (h0.mass s) (rest_mass h hs ha s)).trans
    (by linarith [Cost.substitution.2.1])

theorem z_bound (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (lit : Literature S) (finite : Exhaustion.FiniteBCH h.finite) (hc : Common S)
    (hp : 1 ≤ z S p) (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p) :
    z S p < 10048/10000 := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hs := lit.decay p hpc
  have hr := ready hd h hu hc hs hp hi
  obtain ⟨a,R,he,h0⟩ := Exhaustion.expansion h hn hs finite
  obtain ⟨hf,hq⟩ := coarse_equation hd h hu hc lit hp hpc hi he h0
  have hM : 1-4775/10^6 ≤ 1+(fourier (kernel a) 0).re := by
    have hv := le_of_tendsto hf.hasSum.neg (Eventually.of_forall (negative_mass h hr he))
    rw [Lace.fourier_zero,Complex.ofReal_re]
    linarith
  have hc' : 0 < zc S := by linarith
  have ho : z S p * (1+(fourier (kernel a) 0).re) < 1 := by
    have ht := (Spectral.origin h hf hc' (hq 0)).2
    rw [denominator_eq h.finite hf,step_zero h.finite hc',one_mul,numerator_eq hf] at ht
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.add_re,zero_mul,sub_zero] at ht
    linarith
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ z S p)]

end C710.HKS.Ordinary
