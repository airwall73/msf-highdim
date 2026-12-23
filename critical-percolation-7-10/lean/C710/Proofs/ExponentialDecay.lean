module

public import C710.Vendor.Percolation.Sharpness
public import C710.Proofs.MaxScale
public import C710.Proofs.FirstExit

@[expose] public section


/-! E01. Transfer the finite-box sharpness theorem to the exact C710 graph. -/
noncomputable section
namespace C710.Bootstrap

open MeasureTheory Filter Topology Finset
open scoped ENNReal

open Percolation Percolation.LatticeModels Percolation.DCT16

theorem unit_step (x : Site 10) : x ∈ nnSteps ↔
    ∃ i : Fin 10, x = Pi.single i 1 ∨ x = - Pi.single i 1 := by
  constructor
  · rintro ⟨hl,hu⟩
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      simp [l1,h] at hl
    let f := fun j => (x j).natAbs
    have he : (∑ j ∈ univ.erase i, f j) + (x i).natAbs = l1 x :=
      sum_erase_add _ f (mem_univ i)
    have hzero (j : Fin 10) (hji : j ≠ i) : x j = 0 := by
      have hh := single_le_sum (f := f) (fun j _ => Nat.zero_le _) (mem_erase.mpr ⟨hji,mem_univ j⟩)
      change (x j).natAbs ≤ _ at hh
      omega
    refine ⟨i,?_⟩
    rcases (show x i = 1 ∨ x i = -1 by omega) with h|h
    · left
      funext j
      by_cases hj : j = i
      · simp [hj,h]
      simp [hzero j hj,hj]
    · right
      funext j
      by_cases hj : j = i
      · simp [hj,h]
      simp [hzero j hj,hj]
  · rintro ⟨i,rfl|rfl⟩ <;> simp [nnSteps,ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs]

/-- E01, line 543. The nearest-neighbour graph in the sharpness proof
and the graph used for every bootstrap quantity coincide. -/
theorem graph_eq : graph nnSteps = zdGraph 10 := by
  have h : Admissible nnSteps := Geometry.ball_admissible 10 1 (by decide)
  ext x y
  rw [graph_adj h.nonzero h.symmetric,unit_step,zdGraph_adj_iff]
  apply exists_congr
  intro i
  constructor
  · rintro (ha|ha)
    · left; exact sub_eq_iff_eq_add'.mp ha
    · right; exact sub_eq_iff_eq_add'.mp (by rw [← neg_sub,ha,neg_neg])
  · rintro (ha|ha)
    · left; rw [ha,add_sub_cancel_left]
    · right; rw [ha]; abel

def radius (x : Site 10) := ⌊‖x‖⌋₊

theorem radius_eq (x : Site 10) : (radius x : ℝ) = ‖x‖ := by
  obtain ⟨i,hi⟩ := Deconvolution.maximal (by decide) x
  have hx : ((x i).natAbs : ℝ) = ‖x‖ := by simpa using hi
  unfold radius
  rw [← hx,Nat.floor_natCast]

theorem in_box (x : Site 10) : x ∈ box 10 (radius x) := by
  rw [mem_box]
  intro i
  have hh : |(x i : ℝ)| ≤ (radius x : ℝ) := by
    rw [radius_eq,← Int.norm_eq_abs]
    exact norm_le_pi_norm x i
  exact_mod_cast (abs_le.mp hh)

/-- E01, line 543. A connection to x reaches the inner boundary
of the box of radius ‖x‖, including the trivial path at the origin. -/
theorem arm_bound (p : unitInterval) (x : Site 10) :
    tau nnSteps p x ≤ (bondPercolation (zdGraph 10) p).real (siteToBoundary 10 (radius x)) := by
  rw [tau,bondLaw,graph_eq]
  apply real_mono_of_forall_subset_edgeSet
  intro ω hω hx
  obtain ⟨i,hi⟩ := Deconvolution.maximal (by decide) x
  have he : (x i).natAbs = radius x := by
    have hh : ((x i).natAbs : ℝ) = (radius x : ℝ) := by rw [radius_eq]; simpa using hi
    exact_mod_cast hh
  rw [← armEvent_zero]
  exact armEvent_of_pathIn hω (pathIn_univ_of_reachable hx)
    (Or.inr (by rw [sub_zero]; exact mem_innerBoundary_box_of_natAbs_eq (in_box x) he))

/-- E01, line 543. One exponential bound controls the entire
subcritical interval up to p, by sharpness at p and the monotone coupling. -/
theorem exponential {p : unitInterval} (hp : p < pc nnSteps) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ≤ p, ∀ x, tau nnSteps q x ≤ Real.exp (-c * ‖x‖) := by
  change (p:ℝ) < criticalProb (graph nnSteps) 0 at hp
  rw [graph_eq] at hp
  obtain ⟨c,hc,h⟩ := perc_sharpness_holds (by decide : 2 ≤ 10) p hp
  refine ⟨c,hc,fun q hq x => (Coupling.tau_mono nnSteps hq x).trans
    ((arm_bound p x).trans ?_)⟩
  simpa only [radius_eq] using h (radius x)

end C710.Bootstrap
