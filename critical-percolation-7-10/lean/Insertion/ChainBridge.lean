module

public import Insertion.ChainStep

@[expose] public section


/-! M17–M19 (1159–1205 and 1571–1575). Keep both deletions at
coincident visits. Translate the bridge estimate to each directed
outgoing bond before integrating the next coefficient. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

theorem pin_each (h : Zone p j) (hw : pinned p j) (i : Dir) (S : Finset Point) :
    (∑ b ∈ S, bridge p i b) ≤ coreMass j / 20 := by
  let T := S.map (align i).a.symm.toEquiv.toEmbedding
  have hr (k : Dir) (x : Point) : bridge p k ((align k).a x) = bridge p firstDir x := by
    simpa only [maps_first] using rotate p (align k) firstDir x
  obtain ⟨t,ht⟩ := averaged T (bridge p) (bridge_nn p) hr
  have he : (∑ b ∈ S, bridge p i b) = ∑ b ∈ T, bridge p firstDir b := by
    unfold T
    rw [sum_map]
    refine sum_congr rfl fun b _ => ?_
    simpa using hr i ((align i).a.symm b)
  rw [he,le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
  exact ht.trans ((bridge_bound h.sub h.lo h.hi h.ir h.win h.detour hw t).1.trans (fit_mass j))

theorem shift_removal (p : unitInterval) (x r b v : Point) :
    restricted p (touch {r}) x b = restricted p (touch {r-v}) (x-v) (b-v) := by
  have ht (a c y : Point) : restricted p (touch {c}) a y =
      (law p).real (removed 0 (c-a) (y-a)) := by
    rw [← translation p a (c-a) y,show a+(c-a)=c by abel]
    rfl
  rw [ht,ht (x-v),sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]

theorem pinned_pair (h : Zone p j) (hw : pinned p j) (i : Dir) (u : Point) (A : Finset Point) :
    (p:ℝ)*∑ b ∈ A, restricted p (touch {next i u}) u b *
      restricted p (touch {u}) (next i u) b ≤ coreMass j/20 := by
  have ht := pin_each h hw (rev i) (A.map (Equiv.subRight u).toEmbedding)
  rw [sum_map] at ht
  rw [mul_sum]
  apply le_trans _ ht
  refine sum_le_sum fun b _ => ?_
  rw [shift_removal p u (next i u) b u,shift_removal p (next i u) u b u,
    sub_self,show next i u-u = edge (rev i) by rw [next,opposite]; abel,
    mul_comm (restricted _ _ _ _),← mul_assoc]
  exact le_rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
