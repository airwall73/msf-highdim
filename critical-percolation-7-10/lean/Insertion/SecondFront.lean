module

public import Insertion.SecondStep

@[expose] public section


/-! M17–M19 (1571–1575). Price both entrances from the
unweighted recurrence at any order. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

namespace Factors

def large (v : Factors) (j : Fin 6) := max (v.same j) (v.other j)
def rootPrice (v : Factors) (j : Fin 6) := v.same j + rootBill (v.large j) 0 0
def dirPrice (v : Factors) (j : Fin 6) := deletedBill (v.large j) 0 0 + v.same j /20

theorem faces (h : Zone p j) (hw : pinned p j) (hr : Strong p j) {A : Finset Point} (hz : 0 ∈ A)
    {v : Factors} (hv : v.Good) :
    transfer A (outgoing p) (v.value p) ≤ v.rootPrice j ∧
    transfer A (directRow p) (v.value p) ≤ v.dirPrice j := by
  have hh := response h hw hr A hv
  have hn : 0 ≤ v.large j := hh.sp.trans (le_max_left _ _)
  let q : Quote p (v.large j) 0 0 :=
    ⟨fun _ => 0,le_rfl,fun _ => le_rfl,fun _ => by simp,hn⟩
  have hg (a : Point) : admission p A (v.value p) q a := by
    intro B u z
    simp only [q,Quote.atSite,mul_zero,add_zero]
    by_cases he : z = u
    · subst z
      exact (hh.same B u).trans (le_max_left _ _)
    exact (hh.other B u z he).trans (le_max_right _ _)
  constructor
  · apply (q.initial h hz hh.nn (hg _)).trans
    exact add_le_add (by unfold stripCharge; rw [← mul_sum]; exact hh.same _ _) le_rfl
  apply (q.directed h hw hz hh.nn (hg _)).trans
  exact add_le_add le_rfl ((two h hw hr A hv).same _ _ _)

theorem finite_masses (h : Zone p j) (hw : pinned p j) (hr : Strong p j) {A : Finset Point} (hz : 0 ∈ A)
    (n : ℕ) (S : Finset Point) :
    (∑ y ∈ S, rootCost p A (n+1) y * 1) ≤ (sequence j (n+1)).rootPrice j ∧
    (∑ y ∈ S, directedCost p A (n+1) firstDir y * 1) ≤ (sequence j (n+1)).dirPrice j := by
  have he {w : Feed} (hn : 0 ≤ w) {f : Point → ℝ}
      (hf : ∀ y, f y ≤ transfer A w (output p A (n+1) y)) :
      (∑ y ∈ S, f y * 1) ≤ transfer A w ((sequence j (n+1)).value p) := by
    apply (sum_le_sum (s:=S) fun y _ => mul_le_mul_of_nonneg_right (hf y) zero_le_one).trans
    rw [transfer_sum]
    exact transfer_mono hn (fun i u _ b _ => output_bound h hw hr A (n+1) S i u b)
  obtain ⟨ha,hb⟩ := faces h hw hr hz (sequence_good h hw hr (n+1))
  exact ⟨(he (outgoing_nn h) (root_as_transfer h A (n+1))).trans ha,
    (he (direct_nn_row h) (direct_as_transfer h hz (n+1))).trans hb⟩

open Filter

theorem physical_masses (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (n : ℕ) (S : Finset Point) :
    (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * 1) ≤ (sequence j (n+1)).rootPrice j ∧
    (∑ y ∈ S, |((actual h.sub (n+2)).directed firstDir).fn y| * 1) ≤
      (sequence j (n+1)).dirPrice j := by
  have ht (δ : ℝ) (hd : 0 < δ) :
      (∑ y ∈ S, |(actual h.sub (n+2)).xi.fn y| * 1) < (sequence j (n+1)).rootPrice j + δ ∧
      (∑ y ∈ S, |((actual h.sub (n+2)).directed firstDir).fn y| * 1) <
        (sequence j (n+1)).dirPrice j + δ := by
    obtain ⟨A,⟨hu,hv,_⟩,ha⟩ := ((finite_prices h.sub h.half (n+1) S firstDir hd).and
      (eventually_ge_atTop ({0} : Finset Point))).exists
    obtain ⟨a,b⟩ := finite_masses h hw hr (ha (mem_singleton_self _)) n S
    exact ⟨hu.trans_le (add_le_add a le_rfl),hv.trans_le (add_le_add b le_rfl)⟩
  constructor
  · by_contra! hh
    linarith only [(ht _ (sub_pos.mpr hh)).1]
  by_contra! hh
  linarith only [(ht _ (sub_pos.mpr hh)).2]

end Factors
end C710.NoBLE.Directed.Spatial.Cut.Strip
