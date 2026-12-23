module

public import Insertion.PivotMap

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Carry every attachment probability and shift through the same change of coordinates. -/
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

variable {i : Dir} {r : Point} {B D : Config} {H : Feed}

def carry (i : Dir) (r : Point) (S : Finset Point) := S.map (act i r).toEmbedding

theorem stable.arrival (hh : stable i r H) (hb : Agrees i r B D)
    (p : unitInterval) (A : Finset Point) (u z : Point) (k : Dir) :
    arrive p (carry i r A) H D (act i r u) (act i r z) ((align i).dir k) =
      arrive p A H B u z k := by
  simp only [arrive,carry,sum_map,Equiv.coe_toEmbedding,move,(act i r).injective.eq_iff,
    (hb.add (next k u)).res,hh k u]

theorem stable.see (hh : stable i r H) (hb : Agrees i r B D)
    (p : unitInterval) (A : Finset Point) (u z : Point) :
    visit p (carry i r A) H D (act i r u) (act i r z) = visit p A H B u z := by
  rw [visit,visit,← Equiv.sum_comp (align i).dir]
  simp only [hh.arrival hb]

theorem stable.before (hh : stable i r H) (p : unitInterval) (A : Finset Point) (u z : Point) :
    previous p (carry i r A) H (act i r u) (act i r z) = previous p A H u z := by
  rw [previous,previous,← Equiv.sum_comp (align i).dir]
  simp only [carry,sum_map,Equiv.coe_toEmbedding,move,(act i r).injective.eq_iff,ne_eq]
  simp only [stable] at hh
  simp only [hh]

def sync (i : Dir) (r : Point) (e f : MarkPrice) :=
  f.plain = e.plain ∧ ∀ z, f.marked (act i r z) = e.marked z

variable {a b c d : MarkPrice}

theorem sync.join (ha : sync i r a b) (hb : sync i r c d) :
    sync i r (combine a c) (combine b d) := by
  simp [sync,combine,ha.1,hb.1,ha.2,hb.2]

theorem sync.point (ha : sync i r a b) (x z : Point) :
    pointPrice b (act i r x) (act i r z) = pointPrice a x z := by
  simp only [pointPrice,ha.1,ha.2,(act i r).injective.eq_iff]

theorem Agrees.single (h : Agrees i r B D) (p : unitInterval) (x y : Point) :
    sync i r (singleLine p B x y) (singleLine p D (act i r x) (act i r y)) := by
  simp [sync,singleLine,h.res]

theorem twin (i : Dir) (r : Point) (p : unitInterval) (x y : Point) :
    sync i r (twinLine p x y) (twinLine p (act i r x) (act i r y)) := by
  simp only [sync,twinLine,sub,(align i).root_node.stopped,(empty i r).res,and_self,forall_const,eq_self]

theorem retain (i : Dir) (r g x y : Point) :
    shiftFee (act i r g) (act i r x) (act i r y) = shiftFee g x y := by
  simp only [shiftFee,R,sub,rotation_length]

theorem stable.line (hh : stable i r H) (he : sync i r a b)
    (p : unitInterval) (A Z : Finset Point) (g w u : Point) (k : Dir) :
    lineToll p (carry i r A) H (act i r g) (incoming ((align i).dir k) (act i r w))
      (act i r w) (act i r u) b (carry i r Z) =
    lineToll p A H g (incoming k w) w u a Z := by
  simp only [lineToll,toll,oldToll,he.1,retain,hh.before,incoming,after,move]
  congr 1
  rw [show carry i r Z = Z.map (act i r).toEmbedding from rfl,sum_map]
  refine sum_congr rfl fun y _ => ?_
  simp only [Equiv.coe_toEmbedding,retain,he.point]
  rw [hh.see (one i r w)]

end Pivot

end C710.NoBLE.Directed.Spatial.Cut.Strip
