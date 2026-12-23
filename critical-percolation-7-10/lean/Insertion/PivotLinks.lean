module

public import Insertion.PivotAverage

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Rotate the coefficient of each transition, including its two infinite marked sums. -/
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
variable {i : Dir} {r : Point}

def moves (i : Dir) (r : Point) (H G : Feed) :=
  ∀ k u a, G ((align i).dir k) (act i r u) (act i r a) = H k u a

theorem sync.charge {e f : MarkPrice} (hs : sync i r e f) (p : unitInterval)
    (k : Dir) (x v b : Point) :
    charged p f (incoming ((align i).dir k) (act i r x)) (act i r v) (act i r b) =
      charged p e (incoming k x) v b := by
  simp only [charged,incoming,after,Set.mem_singleton_iff,(act i r).injective.eq_iff,hs.1,move]
  rw [← (act i r).tsum_eq]
  simp only [hs.point,((one i r x).add v).res]

theorem splits (i : Dir) (r : Point) (p : unitInterval) (k : Dir) (x a u v b : Point) :
    splitCost p (incoming ((align i).dir k) (act i r x)) (act i r a) (act i r u)
      (act i r v) (act i r b) = splitCost p (incoming k x) a u v b := by
  rw [splitCost,splitCost,← (act i r).tsum_eq]
  simp only [viaSplit,ne_eq,(act i r).injective.eq_iff,(branch i r p k x a u _).charge p k x v b]

theorem link (i : Dir) (r : Point) (p : unitInterval) (k : Dir) (x a : Point) :
    moves i r (body p k x a) (body p ((align i).dir k) (act i r x) (act i r a)) := by
  intro d u b
  have he (l : Dir) (y : Point) : (incoming l y).old ≠ ∅ := Set.singleton_ne_empty _
  have hh (l : Dir) (y z t v b : Point) :
      allowed (incoming l y) z t v b ↔ s(t,v) ∉ touch {y} ∧ b ≠ v ∧ t ≠ next l y := by
    simp only [allowed,he,false_and,or_false]
    rfl
  simp only [body,upperLink,move,hh,ne_eq,(act i r).injective.eq_iff,one i r x _ _,
    markedCost,he,false_and,ite_false,(common i r p k x a u).charge p k x,
    splits i r p k x a u]

theorem last_rotate (i : Dir) (r : Point) (p : unitInterval) (k : Dir) (w a y : Point) :
    lastCost p (tagged (incoming ((align i).dir k) (act i r w)) (act i r a))
      (act i r y) (act i r a) = lastCost p (tagged (incoming k w) a) y a := by
  rw [lastCost,lastCost,forkSum,forkSum,← (act i r).tsum_eq]
  simp only [forkTerm,tagged,incoming,after,move,(one i r w).res,sub,(align i).root_node.stopped,
    Set.mem_singleton_iff,ne_eq,(act i r).injective.eq_iff]

end Pivot

end C710.NoBLE.Directed.Spatial.Cut.Strip
