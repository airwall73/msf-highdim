module

public import Insertion.OrdinaryZ

@[expose] public section


/-! S12, S14. Two finite cosine sums suffice (lines 176–195,
450–456 and 491–506). No unweighted test is needed. The ordinary
BCHSS mass estimate is valid for a common subsequence of boxes. -/
noncomputable section
namespace C710.HKS
open Exhaustion Lace Criterion Bootstrap CubeStep Filter Topology Finset
open scoped ENNReal
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a : ℕ → Site d → ℝ}

def charge (k : Frequency d) (s : Finset (Site d)) (a : ℕ → Site d → ℝ)
    (j : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, ∑ x ∈ s, a (j i) x * weight k x

def oddIndex (i : ℕ) := 2*i+1
def evenIndex (i : ℕ) := 2*(i+1)

structure Charges (S : Set (Site d)) (V : Finset (Site d)) (a : ℕ → Site d → ℝ)
    (n : ℕ) : Prop where
  odd : ∀ k ∈ torusBox d, charge k V a oddIndex n ≤ 678/10000 * (1-stepSymbol S k)
  even : ∀ k ∈ torusBox d, charge k V a evenIndex n ≤ 76/1000 * (1-stepSymbol S k)

/-- Open finite-volume angular estimates at lines 176–195, 450–456
and 477–506. Both sums use the same orders as the pivotal residual. -/
def CosineBoxes (S : Set (Site d)) : Prop :=
  ∀ hf : S.Finite, Common S → ∀ p, 1 ≤ z S p → z S p < zc S →
    ((z S p = 1 ∧ neighbourCost S p ≤ ENNReal.ofReal (1850/10^6)) ∨
     (Inside S p ∧ MarkedBounds S p ∧
      neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6)))) →
    ∀ N, ∃ a, FiniteOrders hf p (region d N) a ∧ Charges S (region d N) a N

theorem Charges.restrict {V : Finset (Site d)} {n : ℕ} (ha : ∀ i x, 0 ≤ a i x)
    (hh : Charges S V a n) {s : Finset (Site d)} (hs : s ⊆ V) {m : ℕ} (hm : m ≤ n) :
    Charges S s a m := by
  have h (k : Frequency d) (j : ℕ → ℕ) : charge k s a j m ≤ charge k V a j n := by
    have ht (i x) := mul_nonneg (ha (j i) x) (weight_nonneg k x)
    exact (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hs
      (fun x _ _ => ht i x)).trans (sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (fun i _ _ => sum_nonneg fun x _ => ht i x))
  exact ⟨fun k hk => (h k _).trans (hh.odd k hk),fun k hk => (h k _).trans (hh.even k hk)⟩

theorem Charges.limit {u : ℕ → ℕ → Site d → ℝ} {φ : ℕ → ℕ} (h : Admissible S)
    (hφ : StrictMono φ) (hu : ∀ n, FiniteOrders h.finite p (region d (φ n)) (u n))
    (hv : ∀ n, Charges S (region d (φ n)) (u n) (φ n))
    (ha : ∀ i x, Tendsto (fun n => u n i x) atTop (𝓝 (a i x)))
    (s : Finset (Site d)) (m : ℕ) : Charges S s a m := by
  have he : ∀ᶠ n in atTop, Charges S s (u n) m := by
    have E : ∀ᶠ l in atTop, ∀ x ∈ s, x ∈ region d l :=
      (eventually_all_finset s).mpr fun x _ => enters x
    filter_upwards [hφ.tendsto_atTop.eventually E,
      hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn hm
    exact (hv n).restrict (hu n).nonneg (fun _ hx => hn _ hx) hm
  have ht (k j) : Tendsto (fun n => charge k s (u n) j m) atTop (𝓝 (charge k s a j m)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun x _ =>
      (ha (j i) x).mul_const (weight k x)
  exact ⟨fun k hk => le_of_tendsto (ht k _) (he.mono fun _ h => h.odd k hk),
    fun k hk => le_of_tendsto (ht k _) (he.mono fun _ h => h.even k hk)⟩

theorem CosineBoxes.expansion (h : Admissible S) (hn : S.Nonempty)
    (hs : Summable (tau S p)) (hc : Common S) (hp : 1 ≤ z S p) (hpc : z S p < zc S)
    (hi : (z S p = 1 ∧ neighbourCost S p ≤ ENNReal.ofReal (1850/10^6)) ∨
     (Inside S p ∧ MarkedBounds S p ∧
      neighbourCost S p ≤ ENNReal.ofReal ((101/100)^2*(109/100)*(1850/10^6))))
    (prices : CosineBoxes S) :
    ∃ a E, Expansion S p a E ∧ a 0 0 = 0 ∧ ∀ s m, Charges S s a m := by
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
  refine ⟨a,Exhaustion.remainder S p a,⟨hp',?_,?_,splits _ _ _,?_⟩,?_,?_⟩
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
  exact Charges.limit h hφ ht (fun n => hv (φ n)) ha

end C710.HKS
