module

public import C710.Proofs.Chains
public import C710.Proofs.OrderZero
public import C710.Proofs.CriticalEquation

@[expose] public section


/-! Section 2.2. From the one-pivot recursion to the ordinary lace equation. -/

noncomputable section
namespace C710.Lace

open Filter Topology Finset
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a R : ℕ → Site d → ℝ}
  {f g : Site d → ℝ} {ρ : ℝ≥0∞}

/-- L07, lines 195–199. Signed order n, including the positive order zero. -/
def signed (a : ℕ → Site d → ℝ) (n : ℕ) (x : Site d) := (-1 : ℝ)^n * a n x

/-- L07, line 195. The signed lace coefficient Π_z. -/
def kernel (a : ℕ → Site d → ℝ) (x : Site d) := ∑' n, signed a n x

/-- L07, lines 195–199. Real convolution for signed summable kernels. -/
def convolution (f g : Site d → ℝ) (x : Site d) := ∑' y, f y * g (x-y)

/-- L07, lines 195–199. The factor δ₀ + zD*T_z on the right of an order. -/
def continuation (S : Set (Site d)) (p : unitInterval) : Site d → ℝ :=
  numerator (fun x => z S p * average S (tau S p) x)

/-- L02 and LBCH3, lines 176–195. Lattice version of the first pivotal
decomposition and one more pivotal split (BCHSS §3). The remainders
include their signs. These local identities still need finite witnesses. -/
structure PivotSplit (S : Set (Site d)) (p : unitInterval) (a R : ℕ → Site d → ℝ) : Prop where
  first : ∀ x, tau S p x = continuation S p x +
    convolution (signed a 0) (continuation S p) x + R 0 x
  next : ∀ n x, R n x = convolution (signed a (n+1)) (continuation S p) x + R (n+1) x

/-- L02, lines 176–195. The positive lattice coefficients and their
finite-step recursion. The two comparisons and the remainder estimate
are the infinite-lattice forms of LBCH1 and LBCH3. -/
structure Expansion (S : Set (Site d)) (p : unitInterval) (a R : ℕ → Site d → ℝ) : Prop where
  nonneg : ∀ n x, 0 ≤ a n x
  zero : OrderZeroBound S p (a 0)
  bound : Blocks.Majorized S p (fun n x => ENNReal.ofReal |a n x|)
  split : PivotSplit S p a R
  remainder : Blocks.Remainder S p R

/-- L07, lines 195–199. Finite lace identity through order m, including
the signed remainder at precisely that order. -/
theorem finite_lace (h : PivotSplit S p a R) (m : ℕ) (x : Site d) :
    tau S p x = continuation S p x +
      ∑ i ∈ range (m+1), convolution (signed a i) (continuation S p) x + R m x := by
  induction m with
  | zero => simpa using h.first x
  | succ m ih => rw [ih, h.next, sum_range_succ _ (m+1)]; ring

/-- L07, line 195. Absolute convergence jointly in order and position,
by the geometric mass bound. No cancellation in order is used. -/
theorem absolute (h : Admissible S) (ht : tDiagram S p ≠ ⊤) (hb : blockBound S p ρ)
    (hρ : ρ < 1) (hm : Blocks.Majorized S p (fun n x => ENNReal.ofReal |a n x|))
    (h0 : Summable (fun x => |a 0 x|)) :
    Summable (fun b : ℕ × Site d => signed a b.1 b.2) := by
  have he : ∑' b : ℕ × Site d, ENNReal.ofReal |a b.1 b.2| ≠ ⊤ := by
    rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
    apply ENNReal.add_ne_top.mpr
    constructor
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h0]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (Blocks.coefficient_sum h hb hm))
    simp_rw [pow_succ, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ht (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne') (hρ.trans_le le_top).ne)
  apply Summable.of_abs
  simpa [signed, abs_mul, ENNReal.toReal_ofReal (abs_nonneg _)] using
    ENNReal.summable_toReal he

/-- L07, line 195. The sum in order has finite ℓ¹ mass. -/
theorem kernel_sum (ha : Summable (fun b : ℕ × Site d => signed a b.1 b.2)) :
    Summable (kernel a) := ha.prod_symm.prod

/-- L07, lines 195–199. Each finite-range translate is summable. -/
theorem average_summable (h : S.Finite) (hf : Summable f) : Summable (average S f) := by
  simp_rw [show average S f = _ from funext (average_sum h f)]
  exact (summable_sum (s := h.toFinset) (f := fun y x => f (x-y))
    (fun y _ => (Equiv.subRight y).summable_iff.mpr hf)).mul_left _

/-- L07, line 195. Fubini for signed orders against a summable continuation. -/
theorem sum_orders (ha : Summable (fun b : ℕ × Site d => signed a b.1 b.2))
    (hg : Summable g) (x : Site d) :
    HasSum (fun n => convolution (signed a n) g x) (convolution (kernel a) g x) := by
  have hj : Summable (Function.uncurry (fun n y => signed a n y * g (x-y))) := by
    apply Summable.of_norm_bounded (ha.norm.mul_right (∑' y, ‖g y‖))
    intro b
    rw [Function.uncurry_apply_pair, norm_mul]
    exact mul_le_mul_of_nonneg_left (hg.norm.le_tsum (x-b.2) fun _ _ => norm_nonneg _)
      (norm_nonneg _)
  have hc := hj.tsum_comm
  simp_rw [tsum_mul_right] at hc
  unfold convolution kernel
  rw [hc]
  exact hj.prod.hasSum

/-- L07, lines 195–199. A vanishing absolute supremum kills the signed
remainder at each fixed vertex. -/
theorem remainder_at (hr : Tendsto (fun n => ⨆ x, ENNReal.ofReal |R (n+1) x|) atTop (𝓝 0))
    (x : Site d) : Tendsto (fun n => R (n+1) x) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => ENNReal.ofReal |R (n+1) x|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => bot_le) (fun n => le_iSup (fun y => ENNReal.ofReal |R (n+1) y|) x)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _)] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh

/-- L07, lines 195–199. The infinite spatial lace equation follows by
passing to the limit in the finite identity. -/
theorem spatial_identity (h : PivotSplit S p a R)
    (ha : Summable (fun b : ℕ × Site d => signed a b.1 b.2))
    (hg : Summable (continuation S p))
    (hr : Tendsto (fun n => ⨆ x, ENNReal.ofReal |R (n+1) x|) atTop (𝓝 0)) (x : Site d) :
    tau S p x = continuation S p x + convolution (kernel a) (continuation S p) x := by
  have ht := ((sum_orders ha hg x).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).const_add (continuation S p x)
  have hl := ht.add (remainder_at hr x)
  rw [add_zero] at hl
  exact tendsto_nhds_unique tendsto_const_nhds
    (hl.congr (fun n => (finite_lace h (n+1) x).symm))

/-- L07, line 195. Reindex by endpoint and first displacement. -/
def displacements (d : ℕ) : Site d × Site d ≃ Site d × Site d where
  toFun b := (b.2, b.1 - b.2)
  invFun b := (b.2 + b.1, b.1)
  left_inv b := by simp
  right_inv b := by simp

/-- L07, lines 195–199. Summability of the signed convolution. -/
theorem convolution_sum (hf : Summable f) (hg : Summable g) :
    Summable (convolution f g) :=
  ((hf.norm.mul_norm hg.norm).of_norm.comp_injective (displacements d).injective).prod

/-- L07, lines 195–199. Multiplication of the absolutely convergent
Fourier series gives the transform of the signed convolution. -/
theorem convolution_eq (hf : Summable f) (hg : Summable g) (k : Frequency d) :
    fourier (convolution f g) k = fourier f k * fourier g k := by
  have h₁ := summable_series hf k
  have h₂ := summable_series hg k
  have hj := (h₁.norm.mul_norm h₂.norm).of_norm
  unfold fourier
  rw [h₁.tsum_mul_tsum h₂ hj, ← (displacements d).tsum_eq]
  refine Eq.trans ?_ (hj.comp_injective (displacements d).injective).tsum_prod.symm
  refine tsum_congr fun x => ?_
  rw [convolution, Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun y => ?_
  change _ = (f y * character k y) * (g (x-y) * character k (x-y))
  have hc : character k y * character k (x-y) = character k x := by
    rw [character, character, character, ← Complex.exp_add]
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, sum_sub_distrib, Complex.ofReal_sub]
    congr 2
    ring
  rw [Complex.ofReal_mul, ← hc]
  ring

/-- L07, lines 195–199. The multiplier identity, including at k = 0.
Only the two pivot splits and the absolute majorants enter from L02. -/
theorem equation_of_expansion (hd : 7 ≤ d) (h : Admissible S) (hne : S.Nonempty)
    {C : ℝ} (hC : 0 < C) (hf : fourierBound S p C)
    (hs : Marked.SubcriticalSum S) (hp : z S p < zc S)
    (hb : blockBound S p ρ) (hρ : ρ < 1)
    (he : Expansion S p a R) (h0 : Summable (fun x => |a 0 x|)) (k : Frequency d) :
    fourier (denominator S (z S p) (kernel a)) k * fourier (tau S p) k =
      fourier (numerator (kernel a)) k := by
  have ht := hs p hp
  have ha := absolute h (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Marked.triangle hd hC hf hs hp)) hb hρ he.bound h0
  have hk := kernel_sum ha
  have hav := (average_summable h.finite ht).mul_left (z S p)
  have hg : Summable (continuation S p) := numerator_sum hav
  have hr := Blocks.remainder_limit hd h hne hC hf hs hp hb hρ he.remainder
  have hc : fourier (continuation S p) k =
      1 + z S p * (fourier (stepKernel S) k * fourier (tau S p) k) := by
    rw [continuation, numerator_eq hav]
    congr 1
    exact (((average_eq h.finite ht k).mul_left (z S p : ℂ)).congr_fun
      (fun x => by simp [mul_assoc])).tsum_eq
  have hT : fourier (tau S p) k = fourier (continuation S p) k +
      fourier (convolution (kernel a) (continuation S p)) k := by
    apply HasSum.tsum_eq
    refine ((summable_series hg k).hasSum.add
      (summable_series (convolution_sum hk hg) k).hasSum).congr_fun fun x => ?_
    rw [spatial_identity he.split ha hg hr, Complex.ofReal_add, add_mul]
  rw [convolution_eq hk hg, hc] at hT
  rw [denominator_eq h.finite hk, numerator_eq hk]
  linear_combination hT

end C710.Lace
