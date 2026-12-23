module

public import Insertion.LacePrices

@[expose] public section


/-! S12 and S14, lines 176–195, 450–456 and 477–506. A finite-volume
version of the remaining HKS tests. Only the full box sums through
a growing order are needed, for a common choice of BCHSS coefficients. -/
noncomputable section
namespace C710.HKS

open Exhaustion Lace Filter Topology Finset Criterion Bootstrap CubeStep
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- One finite unweighted test and its cosine counterpart. -/
structure BoxRow (S : Set (Site d)) (V : Finset (Site d)) (u : Site d → ℝ) (b v : ℝ) : Prop where
  mass : ∑ x ∈ V, u x ≤ b
  loss : ∀ k ∈ torusBox d, ∑ x ∈ V, u x * weight k x ≤ v*(1-stepSymbol S k)

structure BoxOrders (S : Set (Site d)) (N : ℕ) (u : ℕ → Site d → ℝ) : Prop where
  one : BoxRow S (region d N) (u 1) (Cost.C^2*Cost.r) Cost.first
  even : ∀ n < N, BoxRow S (region d N) (u (2*(n+1)))
    (Cost.C^2*Cost.r*Cost.ρ*(Cost.ρ^2)^n) (Cost.evenCost n)
  odd : ∀ n < N, BoxRow S (region d N) (u (2*(n+1)+1))
    (Cost.C^2*Cost.r*Cost.ρ^2*(Cost.ρ^2)^n) (Cost.oddCost n)

/-- Open positive comparisons in boxes. The tests must use the same
finite coefficients as the pivotal recursion, lines 176–195,
450–456 and 477–506. The finite BCHSS statements alone give no such
numerical estimates. -/
def BoxTests (S : Set (Site d)) : Prop :=
  ∀ hf : S.Finite, Common S → ∀ p, 1 ≤ z S p → z S p < zc S →
    ((z S p = 1 ∧ neighbourCost S p ≤ ENNReal.ofReal (1850/10^6)) ∨
     (Inside S p ∧ MarkedBounds S p ∧
      neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6)))) →
    ∀ N, ∃ a, FiniteOrders hf p (region d N) a ∧ BoxOrders S N a

theorem row_limit {φ : ℕ → ℕ} {u : ℕ → ℕ → Site d → ℝ} {a : ℕ → Site d → ℝ}
    {b v : ℝ} (h : Admissible S) (hφ : StrictMono φ)
    (hu : ∀ n, FiniteOrders h.finite p (region d (φ n)) (u n))
    (ha : ∀ i x, Tendsto (fun n => u n i x) atTop (𝓝 (a i x))) (i : ℕ)
    (hh : ∀ᶠ n in atTop, BoxRow S (region d (φ n)) (u n i) b v) : Row S (a i) b v := by
  have he (s : Finset (Site d)) : ∀ᶠ n in atTop, s ⊆ region d (φ n) := by
    have E : ∀ᶠ m in atTop, ∀ x ∈ s, x ∈ region d m :=
      (eventually_all_finset s).mpr fun x _ => enters x
    exact (hφ.tendsto_atTop.eventually E).mono fun _ h _ hx => h _ hx
  constructor
  · intro s
    refine le_of_tendsto (tendsto_finsetSum s fun x _ => ha i x) ?_
    filter_upwards [he s,hh] with n hn ht
    exact (sum_le_sum_of_subset_of_nonneg hn (fun x _ _ => (hu n).nonneg i x)).trans ht.mass
  intro k hk s
  refine le_of_tendsto (tendsto_finsetSum s fun x _ => (ha i x).mul_const (weight k x)) ?_
  filter_upwards [he s,hh] with n hn ht
  exact (sum_le_sum_of_subset_of_nonneg hn
    (fun x _ _ => mul_nonneg ((hu n).nonneg i x) (weight_nonneg k x))).trans (ht.loss k hk)

theorem BoxTests.comparisons (hd : 7 ≤ d) (h : Admissible S)
    (lit : Literature S) (prices : BoxTests S) : Comparisons S := by
  intro hc p hp hpc hi
  have hs := lit.decay p hpc
  have hn := steps_exist (by omega : 0 < d) h
  choose u hu hv using prices h.finite hc p hp hpc hi
  let f (k : ℕ) (i : ℕ × Site d) := u k i.1 i.2
  have H : IsCompact {g : ℕ × Site d → ℝ | ∀ i, g i ∈ Set.Icc 0 (bound S p i.1 i.2)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hb (k) : f k ∈ {g : ℕ × Site d → ℝ | ∀ i, g i ∈ Set.Icc 0 (bound S p i.1 i.2)} :=
    fun i => ⟨(hu k).nonneg _ _,bounded h hn hs (hu k) _ _⟩
  obtain ⟨g,_,φ,hφ,hg⟩ := H.tendsto_subseq hb
  let a := fun i x => g (i,x)
  have ha (i x) : Tendsto (fun k => u (φ k) i x) atTop (𝓝 (a i x)) :=
    tendsto_pi_nhds.mp hg (i,x)
  have ht (n) := hu (φ n)
  have hp' (i x) := ge_of_tendsto (ha i x) (Eventually.of_forall fun k => (ht k).nonneg i x)
  refine ⟨a,Exhaustion.remainder S p a,⟨hp',?_,?_,splits _ _ _,?_⟩,?_,?_,?_,?_⟩
  · intro x hx
    exact le_of_tendsto (ha 0 x).abs (Eventually.of_forall fun k => zero_bound (ht k) x hx)
  · intro n x
    simp only [abs_of_nonneg (hp' _ _)]
    exact le_of_tendsto (ENNReal.tendsto_ofReal (ha (n+1) x)) (Eventually.of_forall fun k =>
      ((ht k).positive n x).trans (diagram_le h p _ n x))
  · intro n x
    apply le_of_tendsto (ENNReal.tendsto_ofReal (remainder_limit h hn hs hφ ht ha (n+1) x).abs)
    filter_upwards [hφ.tendsto_atTop.eventually (enters x)] with k hx
    exact residual_le h (ht k) n hx
  · exact tendsto_nhds_unique (ha 0 0) (tendsto_const_nhds.congr fun k => (ht k).atZero.symm)
  · exact row_limit h hφ ht ha 1 (Eventually.of_forall fun k => (hv (φ k)).one)
  · intro n
    refine row_limit h hφ ht ha _ ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop n)] with k hk
    exact (hv (φ k)).even n hk
  · intro n
    refine row_limit h hφ ht ha _ ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop n)] with k hk
    exact (hv (φ k)).odd n hk

/-- Both ordinary lattice tests, lines 495–506. The remaining
positive estimates are for finite orders in the induced boxes. -/
theorem BoxTests.tests (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S) (hc : Common S)
    (prices : BoxTests S) : LowTests S ∧ Joint S :=
  ((prices.comparisons hd h lit).positive hd h hu lit).tests hd h hu lit hc

end C710.HKS

namespace C710.Criterion

/-- THM at finite box tests for the spread-out branch, lines
176–195, 450–456 and 477–506. The NoBLE inputs are at 576, 707–738,
749–755, 769–795 and 1577–1592. -/
theorem main_of_boxes
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (pos : Main.AllSpread HKS.BoxTests)
    (init : NoBLE.StartPrices) (rates : Continuation.PivotPrices) (rows : NoBLE.RowPrices) :
    claim_main :=
  main_of_comparisons lit finite nw (HKS.allSpread_map
    (fun d S hd h _ hbox => HKS.BoxTests.comparisons hd h (lit d S hd h) hbox) pos)
    init rates rows

end C710.Criterion
