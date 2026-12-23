module

public import C710.Proofs.ClusterPositive

@[expose] public section


/-! Splitting a simple connecting path at a separating slab in §2.1. -/

noncomputable section
namespace C710.Tails

open MeasureTheory ProbabilityTheory Percolation
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}
  {x y : Site d} {R s : ℝ} {g : Site d → ℝ}

/-- LBK, lines 147–150 and 195. Two finite, bond-disjoint witnesses. -/
def separated (x y u v : Site d) : Set (Configuration d) :=
  {ω | ∃ A B : Finset (Sym2 (Site d)), Disjoint A B ∧ (A : Set _) ⊆ ω ∧ (B : Set _) ⊆ ω ∧
    (A : Set _) ∈ connection x y ∧ (B : Set _) ∈ connection u v}

/-- LBK, lines 149–150 and 195. The external BK inequality restricted
to connection events on the infinite graph, with finite witnesses. -/
def ConnectionBK (S : Set (Site d)) (p : unitInterval) : Prop :=
  ∀ x y u v, (bondLaw S p).real (separated x y u v) ≤
    (bondLaw S p).real (connection x y) * (bondLaw S p).real (connection u v)

/-- L15, lines 195 and 275–276. The same BK input covers order zero. -/
theorem ConnectionBK.double (h : ConnectionBK S p) : Lace.DoubleBK S p :=
  fun x _ => h 0 x 0 x

/-- T07, lines 147–149. A height increasing by at most R at each step.
Both a signed coordinate and the box distance can be used. -/
structure Height (S : Set (Site d)) (g : Site d → ℝ) (R : ℝ) : Prop where
  zero : g 0 = 0
  jump : ∀ a b : Site d, b-a ∈ S → g b ≤ g a + R

/-- T07, lines 147–149. In the paper's coordinate orientation the
slabs are exactly s ≤ yᵢ < s+R. -/
theorem coordinate_height (i : Fin d) (hr : ∀ z ∈ S, ‖z‖ ≤ R) :
    Height S (fun z => (z i : ℝ)) R := by
  refine ⟨by simp, fun a b hab => ?_⟩
  have hi := (norm_le_pi_norm (b-a) i).trans (hr _ hab)
  rw [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub] at hi
  linarith [(abs_le.mp hi).2]

/-- T07, lines 147–149. For averaging one can also use concentric
box shells, with the same width and no choice of maximizing axis. -/
theorem radial_height (hr : ∀ z ∈ S, ‖z‖ ≤ R) : Height S (fun z => ‖z‖) R := by
  refine ⟨norm_zero, fun a b hab => ?_⟩
  have hh := norm_add_le a (b-a)
  rw [add_sub_cancel] at hh
  exact hh.trans (add_le_add le_rfl (hr _ hab))

/-- T07, lines 148–149. The first crossing of the lower level is
strictly below the upper level, including for long range steps. -/
theorem crossing {ω : Configuration d} (h : Admissible S) (hω : ω ⊆ (graph S).edgeSet)
    (hg : Height S g R) (w : (openGraph ω).Walk y x) (hy : g y < s) (hx : s ≤ g x) :
    ∃ z ∈ w.support, s ≤ g z ∧ g z < s + R := by
  induction w with
  | nil => exact (hx.not_gt hy).elim
  | @cons a b c hab w ih =>
    have he := (graph_adj h.nonzero h.symmetric a b).mp
      ((graph S).mem_edgeSet.mp (hω ((openGraph_adj _ _ _).mp hab).1))
    rw [SimpleGraph.Walk.support_cons]
    by_cases hb : g b < s
    · obtain ⟨z,hz,hz'⟩ := ih hb hx
      exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩
    exact ⟨b,List.mem_cons_of_mem _ w.start_mem_support, le_of_not_gt hb,
      (hg.jump _ _ he).trans_lt (add_lt_add_left hy R)⟩

/-- T07, line 149. The edges of any finite open walk form a finite
witness for its connection, without taking the rest of the cluster. -/
theorem witness {ω : Configuration d} (w : (openGraph ω).Walk x y) :
    (w.edges.toFinset : Set _) ⊆ ω ∧ (w.edges.toFinset : Set _) ∈ connection x y := by
  constructor
  · intro e he
    have ht := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet] at ht
    exact ht.1
  refine ⟨w.transfer _ ?_⟩
  intro e he
  have ht := w.edges_subset_edgeSet he
  rw [openGraph, SimpleGraph.edgeSet_fromEdgeSet] at ht ⊢
  exact ⟨List.mem_toFinset.mpr he, ht.2⟩

/-- T07, lines 148–150. Cutting at the visited site gives disjoint
bond witnesses because the chosen path is a trail. -/
theorem split_path {ω : Configuration d} (h : Admissible S) (hω : ω ⊆ (graph S).edgeSet)
    (hg : Height S g R) (hs : 0 < s) (hx : s ≤ g x) (he : ω ∈ connection 0 x) :
    ∃ y, (s ≤ g y ∧ g y < s+R) ∧ ω ∈ separated 0 y y x := by
  obtain ⟨w,hw⟩ := (show (openGraph ω).Reachable 0 x from he).exists_isPath
  obtain ⟨y,hy,hy'⟩ := crossing h hω hg w (hg.zero.symm ▸ hs) hx
  obtain ⟨ha,ha'⟩ := witness (w.takeUntil y hy)
  obtain ⟨hb,hb'⟩ := witness (w.dropUntil y hy)
  refine ⟨y,hy',_,_,Finset.disjoint_left.mpr ?_,ha,hb,ha',hb'⟩
  intro e he hf
  exact hw.isTrail.disjoint_edges_takeUntil_dropUntil hy
    (List.mem_toFinset.mp he) (List.mem_toFinset.mp hf)

/-- T07, lines 149–150. The separating-slab convolution, with nonnegative
extended sums so the estimate holds even before any integrability bound. -/
theorem slab (h : Admissible S) (hb : ConnectionBK S p)
    (hg : Height S g R) (hs : 0 < s) (hx : s ≤ g x) :
    ENNReal.ofReal (tau S p x) ≤ ∑' y, if s ≤ g y ∧ g y < s+R then
      ENNReal.ofReal (tau S p y * tau S p (x-y)) else 0 := by
  let A := fun y => if s ≤ g y ∧ g y < s+R then separated 0 y y x else ∅
  have he : connection 0 x ≤ᵐ[bondLaw S p] ⋃ y, A y := by
    have ho : ∀ᵐ ω ∂bondLaw S p, ω ⊆ (graph S).edgeSet := setBernoulli_ae_subset
    filter_upwards [ho] with ω hω hw
    obtain ⟨y,hy,hy'⟩ := split_path h hω hg hs hx hw
    exact Set.mem_iUnion.mpr ⟨y, by simpa [A,hy] using hy'⟩
  rw [tau, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (measure_mono_ae he).trans ((measure_iUnion_le A).trans (ENNReal.tsum_le_tsum ?_))
  intro y
  by_cases hy : s ≤ g y ∧ g y < s+R
  · simp only [A, ite_eq_left hy]
    have ht := hb 0 y y x
    rw [Lace.translate h p y x] at ht
    rw [← ENNReal.ofReal_toReal (measure_ne_top (bondLaw S p) (separated 0 y y x))]
    exact ENNReal.ofReal_le_ofReal ht
  simp [A,hy]

end C710.Tails
