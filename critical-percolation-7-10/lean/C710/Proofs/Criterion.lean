module

public import C710.Proofs.Infrared

@[expose] public section


/-! Conditional assembly of Proposition 1.2 and application to Theorem 1.1. -/

noncomputable section
namespace C710.Criterion

open Lace Filter Topology Asymptotics Deconvolution Numeric
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {f : Site d → ℝ}
  {p : ℕ → unitInterval} {u : ℕ → Site d → ℝ} {U : Frequency d → ℂ}

/-- WEAK, lines 391–405. After IT1 supplies both weights at d−2, the
cutoff argument must provide the full-torus derivative tests for the
difference from the reference walk. This is the critical application. -/
def Derivatives (S : Set (Site d)) (f : Site d → ℝ) : Prop :=
  Data (tau S (pc S)) (numerator f) (denominator S (zc S) f) (curvature S f)
    ((d : ℝ)-2) → Nonempty (WeakModes (fun x => tau S (pc S) x -
      (fourier (numerator f) 0).re * reference S (curvature S f) x))

/-- IT2, lines 416–419. The claimed amplitude for the actual critical kernel. -/
def amplitude (S : Set (Site d)) (f : Site d → ℝ) : ℝ :=
  Real.Gamma ((d : ℝ)/2 - 1) /
    (4 * Real.pi ^ ((d : ℝ)/2) * zc S * curvature S f)

/-- IT2, lines 416–419. Identify the constant and prove strict positivity. -/
theorem amplitude_eq (hd : 7 ≤ d) (hz : 0 < zc S) (hc : 0 < curvature S f)
    (hm : (fourier (numerator f) 0).re = (zc S)⁻¹) :
    gaussianAmplitude (numerator f) (curvature S f) = amplitude S f ∧ 0 < amplitude S f := by
  have hd' : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hg := Real.Gamma_pos_of_pos (show 0 < (d : ℝ)/2 - 1 by linarith)
  unfold gaussianAmplitude amplitude
  rw [hm]
  constructor
  · simp only [div_eq_mul_inv, mul_inv]; ring
  positivity

/-- IT2, lines 413–419. The endpoint is used only after K06 has identified
the positive numerator. D14 and D15 supply the two additive errors. -/
theorem endpoint_equivalent (hd : 7 ≤ d) (hs : Admissible S) (hz : 0 < zc S)
    (hw : WalkInput S) (hh : Hara S) (hm : (fourier (numerator f) 0).re = (zc S)⁻¹)
    (he : Data (tau S (pc S)) (numerator f) (denominator S (zc S) f) (curvature S f)
      ((d : ℝ)-2)) (hweak : Derivatives S f) :
    0 < curvature S f ∧ 0 < amplitude S f ∧
      IsEquivalent (atInfinity d) (tau S (pc S))
        (fun x => amplitude S f * euclidean x ^ (2 - (d : ℝ))) := by
  have hc := he.ir.1
  obtain ⟨ha, hp⟩ := amplitude_eq hd hz hc hm
  obtain ⟨h⟩ := hweak he
  refine ⟨hc, hp, ?_⟩
  rw [← ha]
  exact Deconvolution.endpoint hd hc (hm.symm ▸ (inv_pos.mpr hz).ne')
    (difference_decay hd h) (reference_asymptotic hs hw hh _)

/-- IT2 and CRIT, lines 114–122 and 413–419. Equivalence at the spatial
filter implies the stated ratio limit for every escaping sequence. -/
theorem ratio {A : ℝ} (ha : 0 < A)
    (he : IsEquivalent (atInfinity d) (tau S (pc S))
      (fun x => A * euclidean x ^ (2 - (d : ℝ)))) : criticalAsymptotic S := by
  have ht : Tendsto (euclidean (d := d)) (atInfinity d) atTop := tendsto_comap
  have hn : ∀ᶠ x : Site d in atInfinity d, A * euclidean x ^ (2 - (d : ℝ)) ≠ 0 := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with x hx
    exact (mul_pos ha (Real.rpow_pos_of_pos hx _)).ne'
  refine ⟨A, ha, fun x hx => ?_⟩
  have hh : Tendsto x atTop (atInfinity d) := tendsto_comap_iff.mpr hx
  exact ((isEquivalent_iff_tendsto_one hn).mp he).comp hh

/-- K04, line 310. Restriction of the weak tests to the subsequence
selected by K01 preserves the same limiting transform. -/
theorem weak_subseq (h : WeakLimit S p U) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    WeakLimit S (p ∘ φ) U := by
  obtain ⟨B,hB⟩ := h.bound
  exact ⟨h.integrable, h.inverse, ⟨B, fun n => hB (φ n)⟩,
    fun g hg A hA => (h.tests g hg A hA).comp hφ.tendsto_atTop⟩

/-- CRIT, lines 114–122, 277 and 309–419. Outstanding inputs for a single
subcritical sequence. The K08, D10 and WEAK fields are restricted to
actual subsequential limits and require no choice of kernel in advance. -/
structure Inputs (S : Set (Site d)) (p : ℕ → unitInterval) (u : ℕ → Site d → ℝ)
    (U : Frequency d → ℂ) : Prop where
  /-- TAIL, lines 126–131. The three spatial estimates at criticality. -/
  tail : ∃ C, Tails.Bounds (tau S (pc S)) C
  /-- LADDER, lines 168–172 and 277. Uniform weighted moment bounds. -/
  ladder : Uniform (tau S (pc S)) u
  /-- LAB, line 312. The sequence and susceptibility divergence. -/
  approach : Approach S p
  /-- LEXP, lines 195 and 310. Subcritical summability for inversion. -/
  summable : Marked.SubcriticalSum S
  /-- L07, lines 195–199. The subcritical multiplier equation. -/
  equation : Equation S p u
  /-- K04, line 310. Weak convergence and the inverse coefficients. -/
  weak : WeakLimit S p U
  /-- K04, line 310. Positivity and the spectral upper bound. -/
  bound : SpectralBound U
  /-- G19, lines 108 and 391–392. Normalization and gap for the reference walk. -/
  walk : WalkInput S
  /-- LHARA, lines 407–410. The literature input for the reference walk. -/
  hara : Hara S
  /-- K08, lines 312–316. Moment expansion of this signed kernel. -/
  expansion : ∀ φ, StrictMono φ → ∀ f, Converges (u ∘ φ) f → Moment f (9/4) 1 →
    (fourier (numerator f) 0).re = (zc S)⁻¹ →
    fourier (denominator S (zc S) f) 0 = 0 → Taylor S f
  /-- D10, lines 379–389. Interior Fourier estimate. -/
  interior : ∀ φ, StrictMono φ → ∀ f, Converges (u ∘ φ) f →
    Interior (tau S (pc S)) (numerator f) (denominator S (zc S) f) (curvature S f)
  /-- WEAK, lines 391–405. Endpoint character tests. -/
  derivatives : ∀ φ, StrictMono φ → ∀ f, Converges (u ∘ φ) f → Derivatives S f

/-- IT1–IT2, lines 413–419. Select Π once, derive the critical equation,
iterate the envelopes, then invoke the two endpoint errors. -/
theorem from_inputs (hd : 7 ≤ d) (hs : Admissible S) (a : Inputs S p u U) :
    criticalAsymptotic S := by
  obtain ⟨f,φ,hφ,hc,hm,hP⟩ := compactness a.ladder
  have ha := a.approach.subseq hφ
  have he : Equation S (p ∘ φ) (u ∘ φ) := fun n => a.equation (φ n)
  obtain ⟨hn,_,hz⟩ := zero_limit hs.finite ha he hc
  have ht := a.expansion φ hφ f hc hm hn hz
  have hir := infrared_limit hd hs a.walk.nonempty ha hc he a.summable
    (weak_subseq a.weak hφ) a.bound ht
  obtain ⟨_,hT⟩ := a.tail
  have hd' := endpoint_data hd hs.finite hT hm hP hir (a.interior φ hφ f hc)
  obtain ⟨_, hp, heq⟩ := endpoint_equivalent hd hs ha.positive a.walk a.hara hn hd'
    (a.derivatives φ hφ f hc)
  exact ratio hp heq

/-- CRIT, lines 114–122. The remaining reductions must supply the
analytic inputs from the two uniform estimates for each admissible graph. -/
def Preparation : Prop :=
  ∀ (d : ℕ) (S : Set (Site d)), 7 ≤ d → Admissible S →
    Main.FourierInput S → Main.BlockInput S → ∃ p u U, Inputs S p u U

/-- CRIT, lines 114–122 and 413–419. Conditional assembly of the exact
statement of Proposition 1.2 from its outstanding analytic inputs. -/
theorem spatial (h : Preparation) : claim_spatialCriterion := by
  intro d S hd hs h0
  obtain ⟨a,C,ρ,ha,hC,hρ,he⟩ := h0
  obtain ⟨p,u,U,hi⟩ := h d S hd hs
    ⟨a,C,ha,hC,fun q hq hq' => (he q hq hq').1⟩
    ⟨a,ρ,ha,hρ,fun q hq hq' => (he q hq hq').2⟩
  exact from_inputs hd hs hi

/-- THM, lines 57–77 and 850. Use the reduction of CRIT in the
four-family assembly with exactly the outstanding graph estimates. -/
theorem main (h : Preparation) (hSF : Main.AllSpread Main.FourierInput)
    (hSB : Main.AllSpread Main.BlockInput) (hNF : Main.FourierInput nnSteps)
    (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000)) : claim_main :=
  Main.main_of_estimates (spatial h) hSF hSB hNF hB hV

end C710.Criterion
