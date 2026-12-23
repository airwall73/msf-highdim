module

public import Insertion.MeanSteady

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Both physical masses at every order, with
a separate check of the first segment at order four. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

theorem finite_mass_prices (h : Zone p j) (hw : pinned p j) (hr : Strong p j) {A : Finset Point} (hz : 0 ∈ A)
    (n : ℕ) (S : Finset Point) :
    (∑ y ∈ S, rootCost p A (n+1) y * 1) ≤ massFloor j n ∧
    (∑ y ∈ S, directedCost p A (n+1) firstDir y * 1) ≤ 37/500*massFloor j n := by
  have he {w : Feed} (hn : 0 ≤ w) {f : Point → ℝ}
      (hf : ∀ y, f y ≤ transfer A w (output p A (n+1) y)) :
      (∑ y ∈ S, f y * 1) ≤ decay j n * transfer A w (steady p j) := by
    apply (sum_le_sum (s:=S) fun y _ => mul_le_mul_of_nonneg_right (hf y) zero_le_one).trans
    rw [transfer_sum]
    rw [← transfer_factor]
    exact transfer_mono hn (fun i u _ b _ => steady_output h hw hr A n S i u b)
  obtain ⟨ha,hb⟩ := (steady_caps h hw hr A).rows h hw hz
  constructor
  · exact (he (outgoing_nn h) (root_as_transfer h A (n+1))).trans
      ((mul_le_mul_of_nonneg_left ha (decay_nn j n)).trans_eq (by unfold massFloor; ring))
  exact (he (direct_nn_row h) (direct_as_transfer h hz (n+1))).trans
    ((mul_le_mul_of_nonneg_left hb (decay_nn j n)).trans_eq (by unfold massFloor; ring))

open Filter

theorem mass_floor_physical (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (n : ℕ) (S : Finset Point) :
    (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * 1) ≤ massFloor j n ∧
    (∑ y ∈ S, |((actual h.sub (n+2)).directed firstDir).fn y| * 1) ≤
      37/500*massFloor j n := by
  have ht (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * 1) < massFloor j n + δ ∧
      (∑ y ∈ S, |((actual h.sub (n+2)).directed firstDir).fn y| * 1) <
        37/500*massFloor j n + δ := by
    obtain ⟨A,⟨hu,hv,_⟩,ha⟩ := ((finite_prices h.sub h.half (n+1) S firstDir hd).and
      (eventually_ge_atTop ({0} : Finset Point))).exists
    obtain ⟨a,b⟩ := finite_mass_prices h hw hr (ha (mem_singleton_self _)) n S
    exact ⟨hu.trans_le (add_le_add a le_rfl),hv.trans_le (add_le_add b le_rfl)⟩
  constructor
  · by_contra! hh
    linarith only [(ht _ (sub_pos.mpr hh)).1]
  by_contra! hh
  linarith only [(ht _ (sub_pos.mpr hh)).2]

theorem matrix_masses (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (n : ℕ) :
    MassAt h.sub j n := by
  intro S
  obtain ⟨ha,hb⟩ := mass_floor_physical h hw hr n S
  obtain ⟨hr,hd,_⟩ := Finite.Floor.allowance j n
  exact ⟨ha.trans hr,hb.trans hd⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
theorem first_segment_four :
    massFloor 1 2 ≤ rate 1 2 0 ∧ rate 1 2 0 < 105/10^7 := by
  refine ⟨(Finite.Floor.allowance 1 2).1,?_⟩
  norm_num [rate,Finite.atOrder,Finite.exactTerm,Finite.inputs,Finite.m1,Finite.exactState,
    Finite.step,Finite.start,Finite.vm,Finite.mv,Finite.dot,Finite.vector,Finite.units,Finite.scale,
    Fin.sum_univ_three,Finite.tr,Finite.Vec.atFin,Finite.Mat.atFin]

end C710.NoBLE.Directed.Spatial.Cut.Strip
