module

public import C710.Proofs.OrderBounds

@[expose] public section


/-! The finite-box limit of the signed pivotal decomposition, §2.2. -/

noncomputable section
namespace C710.Exhaustion

open Lace Blocks Finset MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}
  {u : ℕ → ℕ → Site d → ℝ} {a : ℕ → Site d → ℝ} {φ : ℕ → ℕ}

/-- L02, lines 176–195. A uniform bound for the coefficient at a fixed
order, also for the order-zero correction. -/
theorem uniform_bound (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, bound S p i y ≤ B := by
  cases i with
  | zero => exact ⟨1,zero_le_one,fun _ => le_rfl⟩
  | succ n => exact ⟨_,ENNReal.toReal_nonneg,fun y =>
      ENNReal.toReal_mono (total_finite h hne hs n) (ENNReal.le_tsum y)⟩

/-- L02, line 195. Dominated convergence of each order against δ + Jτ.
The integrable majorant is a constant times the full continuation. -/
theorem convolution_limit (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (hφ : StrictMono φ) (hu : ∀ k, FiniteOrders h.finite p (region d (φ k)) (u k))
    (ha : ∀ i x, Tendsto (fun k => u k i x) atTop (𝓝 (a i x))) (i : ℕ) (x : Site d) :
    Tendsto (fun k => ∑ y ∈ region d (φ k), signed (u k) i y * tail h.finite p (region d (φ k)) y x)
      atTop (𝓝 (convolution (signed a i) (continuation S p) x)) := by
  obtain ⟨B,hB,hb⟩ := uniform_bound h hne hs i
  have hc : Summable (continuation S p) :=
    numerator_sum ((average_summable h.finite hs).mul_left _)
  have hh : Summable (fun y => B * continuation S p (x-y)) :=
    ((Equiv.subLeft x).summable_iff.mpr hc).mul_left _
  have he (k : ℕ) :
      ∑ y ∈ region d (φ k), signed (u k) i y * tail h.finite p (region d (φ k)) y x =
      ∑' y, signed (u k) i y * tail h.finite p (region d (φ k)) y x := by
    symm
    apply tsum_eq_sum
    intro y hy
    simp [signed,(hu k).support i y hy]
  simp_rw [he]
  apply tendsto_tsum_of_dominated_convergence hh
  · intro y
    exact ((ha i y).const_mul _).mul ((tail_limit h hne p y x).comp hφ.tendsto_atTop)
  refine Eventually.of_forall fun k y => ?_
  simp only [Real.norm_eq_abs,abs_mul,signed,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg ((hu k).nonneg _ _)]
  exact mul_le_mul ((bounded h hne hs (hu k) i y).trans (hb y))
    (tail_le h hne p _ y x) (abs_nonneg _) hB

/-- L02, lines 195–199. The signed residual on the full lattice. -/
def remainder (S : Set (Site d)) (p : unitInterval) (a : ℕ → Site d → ℝ)
    (m : ℕ) (x : Site d) :=
  tau S p x - (continuation S p x + ∑ i ∈ range (m+1),
    convolution (signed a i) (continuation S p) x)

/-- L02 and LBCH3, line 195. The finite remainders converge for each
fixed number of pivotal splits. -/
theorem remainder_limit (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (hφ : StrictMono φ) (hu : ∀ k, FiniteOrders h.finite p (region d (φ k)) (u k))
    (ha : ∀ i x, Tendsto (fun k => u k i x) atTop (𝓝 (a i x))) (m : ℕ) (x : Site d) :
    Tendsto (fun k => residual h.finite p (region d (φ k)) (u k) m x) atTop
      (𝓝 (remainder S p a m x)) := by
  have ht := (prob_limit h p 0 x).comp hφ.tendsto_atTop
  have hc := (tail_limit h hne p 0 x).comp hφ.tendsto_atTop
  rw [sub_zero] at ht hc
  exact ht.sub (hc.add (tendsto_finsetSum _ fun i _ => convolution_limit h hne hs hφ hu ha i x))

/-- L02, lines 195–199. Taking consecutive differences of the finite
sums gives the one-pivot recursion, with the signs in the residual. -/
theorem splits (S : Set (Site d)) (p : unitInterval) (a : ℕ → Site d → ℝ) :
    PivotSplit S p a (remainder S p a) := by
  constructor
  · intro x
    simp [remainder]
  intro n x
  rw [remainder,remainder,sum_range_succ _ (n+1)]
  abel

/-- L02, lines 176–195 and 275. Produce one common lattice family,
including every signed split, positive majorant and remainder bound.
Only finite BCHSS data and subcritical summability are used. -/
theorem expansion (h : Admissible S) (hne : S.Nonempty) (hs : Summable (tau S p))
    (hb : FiniteBCH h.finite) :
    ∃ a R, Expansion S p a R ∧ a 0 0 = 0 := by
  obtain ⟨u,a,φ,hφ,hu,ha⟩ := select h hne hs hb
  have hn (i x) := ge_of_tendsto (ha i x) (Eventually.of_forall fun k => (hu k).nonneg i x)
  refine ⟨a,remainder S p a,⟨hn,?_,?_,splits _ _ _,?_⟩,?_⟩
  · intro x hx
    exact le_of_tendsto (ha 0 x).abs (Eventually.of_forall fun k => zero_bound (hu k) x hx)
  · intro n x
    simp only [abs_of_nonneg (hn _ _)]
    exact le_of_tendsto (ENNReal.tendsto_ofReal (ha (n+1) x)) (Eventually.of_forall fun k =>
      ((hu k).positive n x).trans (diagram_le h p _ n x))
  · intro n x
    apply le_of_tendsto (ENNReal.tendsto_ofReal (remainder_limit h hne hs hφ hu ha (n+1) x).abs)
    filter_upwards [hφ.tendsto_atTop.eventually (enters x)] with k hx
    exact residual_le h (hu k) n hx
  exact tendsto_nhds_unique (ha 0 0) (tendsto_const_nhds.congr fun k => (hu k).atZero.symm)

/-- L02, lines 176–195. Discharge the lattice field of the Round 5
criterion along every subcritical approach, using LBCH1, LBCH3 and LEXP. -/
theorem lattice (hd : 7 ≤ d) (h : Admissible S) (hs : Marked.SubcriticalSum S)
    (hb : FiniteBCH h.finite) : Criterion.LatticeExpansion S := by
  intro q hq
  choose a R ha using fun n => expansion h (Criterion.steps_exist (by omega) h)
    (hs _ (hq.below n)) hb
  exact ⟨a,R,fun n => (ha n).1,fun n => by simp [(ha n).2]⟩

end C710.Exhaustion
