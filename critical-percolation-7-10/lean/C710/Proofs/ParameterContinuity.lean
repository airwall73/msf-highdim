module

public import C710.Vendor.Percolation.SharpBase
public import C710.Proofs.Coupling
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section


/-! Pointwise continuity below the infinite-cluster threshold. -/
noncomputable section
namespace C710.Bootstrap

open MeasureTheory Filter Topology Finset
open scoped ENNReal

open Coupling Percolation

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

theorem labels_avoid (d : ℕ) (p : unitInterval) :
    ∀ᵐ u ∂uniforms d, ∀ e, u e ≠ p := by
  apply ae_all_iff.mpr
  intro e
  rw [ae_iff]
  simp only [ne_eq,not_not]
  change uniforms d ((fun u : Labels d => u e) ⁻¹' {p}) = 0
  rw [← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton p),uniforms,
    Measure.infinitePi_map_eval,← Set.Icc_self,unitInterval.volume_Icc,sub_self,ENNReal.ofReal_zero]

theorem finite_cluster (hp : p < pc S) :
    ∀ᵐ u ∂uniforms d, (openCluster (atLevel S p u) 0).Finite := by
  have h := theta_eq_zero_of_lt_criticalProb_holds (graph S) 0 p hp
  change (bondLaw S p).real (percolatesAt 0) = 0 at h
  rw [measureReal_def,ENNReal.toReal_eq_zero_iff] at h
  rw [ae_iff]
  change uniforms d (atLevel S p ⁻¹' percolatesAt 0) = 0
  rw [← Measure.map_apply (measurable_level S p) (measurableSet_percolatesAt _),law]
  exact h.resolve_right (measure_ne_top _ _)

/-- E01, line 543. A change away from every edge incident to the
origin cluster preserves all connections out of the origin. -/
theorem cluster_congr {ω η : Configuration d}
    (h : ∀ x ∈ openCluster ω 0, ∀ y, (openGraph ω).Adj x y ↔ (openGraph η).Adj x y)
    (z : Site d) :
    (openGraph ω).Reachable 0 z ↔ (openGraph η).Reachable 0 z := by
  constructor
  · intro hz
    rw [SimpleGraph.reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact .refl _
    | @tail x y hx he ih =>
      have h₀ : (openGraph ω).Reachable 0 x := by rw [SimpleGraph.reachable_iff_reflTransGen]; exact hx
      exact ih.trans ((h x h₀ y).mp he).reachable
  · intro hz
    rw [SimpleGraph.reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact .refl _
    | @tail x y _ he ih => exact ih.trans ((h x ih y).mpr he).reachable

/-- E01, line 543. A finite origin cluster and the labels of all its
incident bonds are stable on a random neighbourhood of p. -/
theorem stable (h : Admissible S) {u : Labels d}
    (hc : (openCluster (atLevel S p u) 0).Finite) (hu : ∀ e, u e ≠ p) :
    ∀ᶠ q in 𝓝 p, ∀ x, u ∈ atLevel S q ⁻¹' connection 0 x ↔
      u ∈ atLevel S p ⁻¹' connection 0 x := by
  have he : ∀ᶠ q in 𝓝 p, ∀ x ∈ openCluster (atLevel S p u) 0, ∀ t ∈ S,
      u s(x,x+t) < p ↔ u s(x,x+t) < q := by
    apply hc.eventually_all.mpr
    intro x _
    apply h.finite.eventually_all.mpr
    intro t _
    rcases lt_or_gt_of_ne (hu s(x,x+t)) with hl|hr
    · filter_upwards [lt_mem_nhds hl] with q hq using iff_of_true hl hq
    filter_upwards [gt_mem_nhds hr] with q hq using iff_of_false hr.not_gt (not_lt.mpr hq.le)
  filter_upwards [he] with q hq x
  apply Iff.symm
  apply cluster_congr
  intro a ha b
  simp only [openGraph_adj,mem_level,SimpleGraph.mem_edgeSet,graph_adj h.nonzero h.symmetric]
  by_cases hba : b - a ∈ S
  · have hh := hq a ha (b-a) hba
    rw [add_sub_cancel] at hh
    rw [hh]
  simp [hba]

/-- E01 and S13, lines 503–506 and 543. The two-point function is
continuous at every subcritical parameter for any admissible graph. -/
theorem tau_continuous (h : Admissible S) (hp : p < pc S) (x : Site d) :
    ContinuousAt (fun q => tau S q x) p := by
  let A := fun q => atLevel S q ⁻¹' connection 0 x
  let f := fun q => (A q).indicator (fun _ => (1:ℝ))
  have ha (q) : MeasurableSet (A q) := (measurableSet_connection _ _).preimage (measurable_level _ _)
  have he (q) : tau S q x = ∫ u, f q u ∂uniforms d := by
    rw [tau,← law,measureReal_def,Measure.map_apply (measurable_level _ _)
      (measurableSet_connection _ _)]
    exact (integral_indicator_one (μ := uniforms d) (ha q)).symm
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact .of_forall fun q => (measurable_const.indicator (ha q)).aestronglyMeasurable
  · refine .of_forall fun q => .of_forall fun u => ?_
    by_cases hu : u ∈ A q <;> simp [f,hu]
  · exact integrable_const _
  filter_upwards [finite_cluster hp,labels_avoid d p] with u hc hu
  apply tendsto_const_nhds.congr'
  filter_upwards [stable h hc hu] with q hq
  have hh : u ∈ A q ↔ u ∈ A p := hq x
  by_cases hy : u ∈ A p
  · simp [f,hy,hh.mpr hy]
  simp [f,hy,mt hh.mp hy]

end C710.Bootstrap
