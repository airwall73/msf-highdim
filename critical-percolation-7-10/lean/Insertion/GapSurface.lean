module

public import Insertion.GapVisit
public import Insertion.GapBand

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Take the limit of the finite estimates, capping the value before the limit. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}
variable {H : Feed} {v : Finset Point → ℕ → Test} {k l : ℝ}

structure SpreadCost (p : unitInterval) (A : Finset Point) (H : Feed) (k l : ℝ) where
  slope : Test
  pos : 0 ≤ slope
  ceiling : ∀ x, slope x ≤ k
  along : ∀ S : Finset Point, ∀ x, ∑ y ∈ S, puncture p y * slope (x-y) ≤ l
  any : ∀ B u z, visit p A H B u z ≤ slope (u-z)

theorem SpreadCost.surface (hs : SpreadCost p A H k l) : Surface p A H k l := by
  have ht (S : Finset Point) : ∑ y ∈ S, puncture p y * hs.slope y ≤ l := by
    have hv := hs.along (S.map (Equiv.neg Point).toEmbedding) 0
    simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.neg_apply,zero_sub,neg_neg,puncture_neg] using hv
  exact ⟨⟨hs.slope,hs.pos,hs.ceiling,ht,le_rfl⟩,hs.any⟩

theorem Cover.spread (h : Zone p j) (hv : Cover A H v) (hl : ∀ D, Layers p (v D))
    (hm : Monotone v) (hb : ∀ D, Band (v D) l) (hk : 0 ≤ k)
    (ht : ∀ B u z, visit p A H B u z ≤ k) :
    Nonempty (SpreadCost p A H k (zMax*l)) := by
  let f := fun x D => min k (shellAvg p (v D) x)
  have hd (x) : BddAbove (Set.range (f x)) := by
    exact ⟨k,by rintro _ ⟨D,rfl⟩; exact min_le_left _ _⟩
  have hf (x) : Monotone (f x) := by
    intro B D he
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) p.property.1)
    exact add_le_add (hm he 0 _) (hm he 1 _)
  let q := fun x => ⨆ D, f x D
  refine ⟨⟨q,fun x => le_trans (le_min hk ((hl ∅).shell_nn x)) (le_ciSup (hd x) ∅),
    fun x => ciSup_le (fun _ => min_le_left _ _),?_,?_⟩⟩
  · intro S x
    have hx (y) : Tendsto (f y) atTop (𝓝 (q y)) := tendsto_atTop_ciSup (hf y) (hd y)
    apply le_of_tendsto' (tendsto_finsetSum S fun y _ => (hx (x-y)).const_mul (puncture p y))
    intro D
    apply (sum_le_sum (s:=S) fun y _ => mul_le_mul_of_nonneg_left
      (show f (x-y) D ≤ shellAvg p (v D) (x-y) from min_le_right _ _) (puncture_nn _ _)).trans
    apply ((hl D).shell_shift S x).trans
    have hn : 0 ≤ adj (v D 1) x + adj (v D 2) x :=
      add_nonneg (sum_nonneg fun i _ => (hl D).nn 1 _) (sum_nonneg fun i _ => (hl D).nn 2 _)
    exact (mul_le_mul h.rate (hb D x) hn (by norm_num)).trans_eq (by unfold zMax; ring)
  intro B u z
  by_cases hx : k ≤ q (u-z)
  · exact (ht B u z).trans hx
  apply (hv.price hl B u z).upper
  intro K Z
  have hi : min k (shellAvg p (v K) (u-z)) ≤ q (u-z) := le_ciSup (hd _) K
  exact (min_le_iff.mp hi).resolve_left hx

end C710.NoBLE.Directed.Spatial.Cut.Strip
