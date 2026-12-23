module

public import Insertion.PivotLinks

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Allow both finite truncations of an unweighted output to rotate along with the attachment. -/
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

namespace Pivot
variable {i : Dir} {r : Point} {H G : Feed} {B D : Config} {a b : MarkPrice}

theorem moves.arrival (hh : moves i r H G) (hb : Agrees i r B D)
    (p : unitInterval) (A : Finset Point) (u z : Point) (k : Dir) :
    arrive p (carry i r A) G D (act i r u) (act i r z) ((align i).dir k) =
      arrive p A H B u z k := by
  simp only [arrive,carry,sum_map,Equiv.coe_toEmbedding,move,(act i r).injective.eq_iff,
    (hb.add (next k u)).res,hh k u]

theorem moves.see (hh : moves i r H G) (hb : Agrees i r B D)
    (p : unitInterval) (A : Finset Point) (u z : Point) :
    visit p (carry i r A) G D (act i r u) (act i r z) = visit p A H B u z := by
  rw [visit,visit,← Equiv.sum_comp (align i).dir]
  simp only [hh.arrival hb]

theorem moves.before (hh : moves i r H G) (p : unitInterval) (A : Finset Point) (u z : Point) :
    previous p (carry i r A) G (act i r u) (act i r z) = previous p A H u z := by
  rw [previous,previous,← Equiv.sum_comp (align i).dir]
  simp only [carry,sum_map,Equiv.coe_toEmbedding,move,(act i r).injective.eq_iff,ne_eq]
  simp only [moves] at hh
  simp only [hh]

theorem moves.line (hh : moves i r H G) (he : sync i r a b)
    (p : unitInterval) (A Z : Finset Point) (g w u : Point) (k : Dir) :
    lineToll p (carry i r A) G (act i r g) (incoming ((align i).dir k) (act i r w))
      (act i r w) (act i r u) b (carry i r Z) =
    lineToll p A H g (incoming k w) w u a Z := by
  simp only [lineToll,toll,oldToll,he.1,retain,hh.before,incoming,after,move]
  congr 1
  rw [show carry i r Z = Z.map (act i r).toEmbedding from rfl,sum_map]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding,retain,he.point]
  rw [hh.see (one i r w)]

theorem moves.push (hh : moves i r H G) (p : unitInterval) (D : Finset Point) (g : Point)
    (k : Dir) (w a : Point) :
    impulse p (carry i r D) G (act i r g) (carry i r D) (carry i r D)
      ((align i).dir k) (act i r w) (act i r a) = impulse p D H g D D k w a := by
  simp only [impulse,(act i r).injective.eq_iff,jointToll,branchToll,erase_carry,sum_carry,
    forkToll,ne_eq,hh.line (common i r p k w a _),hh.line (branch i r p k w a _ _)]

theorem moves.diagonal (hh : moves i r H G) (p : unitInterval) (D : Finset Point) :
    arrive p (carry i r D) (impulse p (carry i r D) G r (carry i r D) (carry i r D)) ∅ r r i =
      arrive p D (impulse p D H r D D) ∅ r r firstDir := by
  have he (k : Dir) (w : Point) :
      arrive p (carry i r D) (impulse p (carry i r D) G (act i r w) (carry i r D) (carry i r D))
        ∅ (act i r w) (act i r w) ((align i).dir k) =
      arrive p D (impulse p D H w D D) ∅ w w k := by
    simp only [arrive,sum_carry,move,(act i r).injective.eq_iff,((empty i r).add (next k w)).res,
      hh.push]
  simpa only [fix,maps_first] using he firstDir r

theorem travels (p : unitInterval) (i : Dir) (r : Point) (A S : Finset Point) (n : ℕ) :
    moves i r (massAtEnd p A S n) (massAtEnd p (carry i r A) (carry i r S) n) := by
  induction n with
  | zero =>
    intro k w a
    simp only [massAtEnd,sum_carry,output,products,last_rotate]
  | succ n ih =>
    rw [massAtEnd_succ,massAtEnd_succ]
    intro k w a
    rw [nextFeed,nextFeed,transfer,transfer,← Equiv.sum_comp (align i).dir]
    simp only [sum_carry,link i r p k w a _ _ _,ih _ _ _]

end Pivot

end C710.NoBLE.Directed.Spatial.Cut.Strip
