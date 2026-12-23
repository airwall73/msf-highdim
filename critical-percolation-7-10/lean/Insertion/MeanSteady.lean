module

public import Insertion.MeanPrices

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). An invariant mass profile after the first
transition. Scale by the certified lower rate at all later orders. -/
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

def steady (p : unitInterval) (j : Fin 6) := (Factors.initial j).value p

theorem steady_first (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) :
    nextFeed p A (massEnd p j) ≤ steady p j := by
  rw [← Factors.last_value]
  exact Factors.feed_le h hw hr A (Factors.last_good j)

theorem steady_step (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) :
    nextFeed p A (steady p j) ≤ scaled (rho j) (steady p j) :=
  (Factors.feed_le h hw hr A (Factors.advance_good h hw hr (Factors.last_good j))).trans
    (Factors.within_value (Factors.mass_decay j) p)

theorem steady_caps (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point) :
    MassCaps p A (steady p j) (Finite.Floor.base j) := by
  have hg : (Factors.initial j).Good := Factors.advance_good h hw hr (Factors.last_good j)
  have ht := Factors.pair_costs h hw hr A hg
  obtain ⟨hu,hv⟩ := Factors.mass_entrance j
  have hn := NNReal.coe_nonneg (Finite.Floor.base j)
  refine ⟨ht.nn,hn,?_,?_⟩
  · intro i
    apply (ht.same ∅ 0 i).trans
    linarith only [hu,hn]
  intro B u z
  by_cases he : z = u
  · subst z
    apply (diagonal_total ht.same B u).trans
    linarith only [hu,hn]
  apply (ht.off B u z he).trans
  linarith only [hv,hn]

theorem steady_output (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (A : Finset Point)
    (n : ℕ) (S : Finset Point) :
    (fun i u b => ∑ y ∈ S, output p A (n+1) y i u b * 1) ≤ scaled (decay j n) (steady p j) := by
  induction n with
  | zero =>
    intro i u b
    have he := (push_control h (end_control h A) (weights_nn h (incoming i u) b) S b).1
    exact (he.trans (steady_first h hw hr A i u b)).trans_eq (by simp [scaled,decay])
  | succ n ih =>
    intro i u b
    change ∑ y ∈ S, transfer A (body p i u b) (output p A (n+1) y) * 1 ≤ _
    rw [transfer_sum]
    apply (transfer_mono (w:=body p i u b) (weights_nn h _ _) (fun k x _ z _ => ih k x z)).trans
    unfold scaled
    rw [transfer_factor]
    exact (mul_le_mul_of_nonneg_left (steady_step h hw hr A i u b) (decay_nn _ _)).trans_eq
      (by rw [scaled,decay,decay,pow_succ,mul_assoc])

end C710.NoBLE.Directed.Spatial.Cut.Strip
