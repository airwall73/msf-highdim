module

public import C710.Proofs.FiniteLace

@[expose] public section


/-! Compactness in finite volume at fixed order and fixed subcritical p. -/

noncomputable section
namespace C710.Exhaustion

open Filter Topology MeasureTheory Lace Blocks Finset
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {V : Finset (Site d)}
  {a : ℕ → Site d → ℝ}

/-- L02, line 195. Summing a nonnegative convolution over its endpoint. -/
theorem sum_conv (f g : PositiveKernel d) :
    ∑' x, conv f g x = (∑' x, f x) * ∑' y, g y := by
  unfold conv
  rw [ENNReal.tsum_comm,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  rw [ENNReal.tsum_mul_left]
  exact congrArg (f x * ·) ((Equiv.subRight x).tsum_eq g)

/-- L02, lines 191–195. Subcritical summability suffices for each fixed
order. The rate need not be smaller than one for the volume limit. -/
theorem finite_rates (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p)) :
    tDiagram S p ≠ ⊤ ∧ vDiagram S p ≠ ⊤ := by
  have ht : ∑' x, positiveTau S p x ≠ ⊤ := by
    unfold positiveTau
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (show 0 ≤ tau S p x from measureReal_nonneg)) hs]
    exact ENNReal.ofReal_ne_top
  have hpow (n : ℕ) : ∑' x, convPow (positiveTau S p) n x ≠ ⊤ := by
    induction n with
    | zero => simp [convPow]
    | succ n ih =>
      simp only [convPow,sum_conv]
      exact ENNReal.mul_ne_top ih ht
  have hx : ∑' x, smeared S p x ≠ ⊤ := by
    unfold smeared
    rw [ENNReal.tsum_mul_left,sum_conv,Walk.step_mass h.finite hne,one_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht
  have hv : ∑' x, conv (smeared S p) (convPow (positiveTau S p) 2) x ≠ ⊤ := by
    rw [sum_conv]
    exact ENNReal.mul_ne_top hx (hpow 2)
  exact ⟨ne_top_of_le_ne_top (hpow 3) (iSup_le fun i => ENNReal.le_tsum i),
    ne_top_of_le_ne_top hv (iSup_le fun i => ENNReal.le_tsum i)⟩

/-- L02, lines 176–195. The full-space envelope is finite at each fixed
positive order after summing over all sites. -/
theorem total_finite (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (n : ℕ) : ∑' x, majorant S p n x ≠ ⊤ := by
  obtain ⟨ht,hv⟩ := finite_rates h hne hs
  let r := 2 * vDiagram S p * tDiagram S p
  have hr : r ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hv) ht
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ht (ENNReal.pow_ne_top hr))
    (majorant_sum h (show blockBound S p r from le_rfl) n)

/-- L02, lines 176–195. Pointwise finiteness of each positive order. -/
theorem majorant_finite (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (n : ℕ) (x : Site d) : majorant S p n x ≠ ⊤ :=
  ne_top_of_le_ne_top (total_finite h hne hs n) (ENNReal.le_tsum x)

/-- L02, lines 195 and 275. Two disjoint witnesses inside a finite
box are also witnesses in the full configuration. -/
theorem zero_bound {hs : S.Finite} (ha : FiniteOrders hs p V a) :
    OrderZeroBound S p (a 0) := by
  intro x hx
  rw [abs_of_nonneg (ha.nonneg _ _)]
  refine (ha.double x hx).trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨A,B,hd,hA,hB,h₁,h₂⟩
  exact ⟨A,B,hd,fun _ h => (hA h).1,fun _ h => (hB h).1,h₁,h₂⟩

/-- L02, lines 176–195. One pointwise bound shared by all finite volumes. -/
def bound (S : Set (Site d)) (p : unitInterval) : ℕ → Site d → ℝ
  | 0, _ => 1
  | n+1, x => (majorant S p n x).toReal

/-- L02, lines 176–195. Uniform pointwise bounds, without control of
susceptibility uniform in p. -/
theorem bounded (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (ha : FiniteOrders h.finite p V a) (n : ℕ) (x : Site d) :
    a n x ≤ bound S p n x := by
  cases n with
  | zero =>
    by_cases hx : x = 0
    · simp [hx,ha.atZero,bound]
    exact (ha.double x hx).trans measureReal_le_one
  | succ n =>
    exact (ENNReal.ofReal_le_iff_le_toReal (majorant_finite h hne hs n x)).mp
      ((ha.positive n x).trans (diagram_le h p V n x))

/-- L02, line 195. Bound the remainder at order n+1 by precisely the
lattice convolution in LBCH3. No limit on the right side is necessary. -/
theorem residual_le (h : Admissible S) (ha : FiniteOrders h.finite p V a)
    (n : ℕ) {x : Site d} (hx : x ∈ V) :
    ENNReal.ofReal |residual h.finite p V a (n+1) x| ≤
      conv (majorant S p n) (smeared S p) x := by
  refine (ha.remainder n x hx).trans ((sum_le_sum ?_).trans (ENNReal.sum_le_tsum V))
  intro y _
  have hb := (below h p V).smeared y x
  rw [flip (even_lines h p).2 y x] at hb
  exact mul_le_mul' ((ha.positive n y).trans (diagram_le h p V n y)) hb

/-- L02, lines 176–195. A single subsequence works for all lattice sites
and all orders by compactness of a countable product of intervals. -/
theorem select (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (hb : FiniteBCH h.finite) :
    ∃ (u : ℕ → ℕ → Site d → ℝ) (a : ℕ → Site d → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ (∀ k, FiniteOrders h.finite p (region d (φ k)) (u k)) ∧
      ∀ i x, Tendsto (fun k => u k i x) atTop (𝓝 (a i x)) := by
  choose t ht using fun n => hb p (region d n) (by simp [region,Deconvolution.box])
  let f (k : ℕ) (i : ℕ × Site d) := t k i.1 i.2
  have hc : IsCompact {g : ℕ × Site d → ℝ | ∀ i, g i ∈ Set.Icc 0 (bound S p i.1 i.2)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hv (k) : f k ∈ {g : ℕ × Site d → ℝ | ∀ i, g i ∈ Set.Icc 0 (bound S p i.1 i.2)} :=
    fun i => ⟨(ht k).nonneg _ _,bounded h hne hs (ht k) _ _⟩
  obtain ⟨g,_,φ,hφ,hg⟩ := hc.tendsto_subseq hv
  exact ⟨fun k => t (φ k), fun i x => g (i,x),φ,hφ,fun k => ht _,fun i x =>
    tendsto_pi_nhds.mp hg (i,x)⟩

end C710.Exhaustion
