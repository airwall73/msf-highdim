module

public import Insertion.PivotPrices

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Simultaneous transport of every truncation in the two contributions to the charge. -/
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

variable {i : Dir} {r : Point} {H : Feed}

theorem common (i : Dir) (r : Point) (p : unitInterval) (k : Dir) (w a u : Point) :
    sync i r (commonLine p (incoming k w) a u)
      (commonLine p (incoming ((align i).dir k) (act i r w)) (act i r a) (act i r u)) := by
  simp only [commonLine,incoming,after,move]
  exact ((one i r w).single p _ _).join (twin i r p a u)

theorem branch (i : Dir) (r : Point) (p : unitInterval) (k : Dir) (w a u t : Point) :
    sync i r (splitLine p (incoming k w) u a t)
      (splitLine p (incoming ((align i).dir k) (act i r w)) (act i r u) (act i r a) (act i r t)) := by
  simp only [splitLine,incoming,after,move]
  have h := (one i r w).single p
  exact (h _ _).join (((h _ _).join (h _ _)).join (h _ _))

theorem sum_carry (i : Dir) (r : Point) (D : Finset Point) (f : Point → ℝ) :
    ∑ u ∈ carry i r D, f u = ∑ u ∈ D, f (act i r u) := by
  rw [carry,sum_map]
  rfl

theorem erase_carry (i : Dir) (r : Point) (D : Finset Point) (a : Point) :
    (carry i r D).erase (act i r a) = carry i r (D.erase a) :=
  (map_erase (act i r).toEmbedding D a).symm

theorem stable.push (hh : stable i r H) (p : unitInterval) (D : Finset Point) (g : Point)
    (k : Dir) (w a : Point) :
    impulse p (carry i r D) H (act i r g) (carry i r D) (carry i r D)
      ((align i).dir k) (act i r w) (act i r a) = impulse p D H g D D k w a := by
  simp only [impulse,(act i r).injective.eq_iff,jointToll,branchToll,erase_carry,sum_carry,
    forkToll,ne_eq,hh.line (common i r p k w a _),hh.line (branch i r p k w a _ _)]

theorem stable.diagonal (hh : stable i r H) (p : unitInterval) (D : Finset Point) :
    arrive p (carry i r D) (impulse p (carry i r D) H r (carry i r D) (carry i r D)) ∅ r r i =
      arrive p D (impulse p D H r D D) ∅ r r firstDir := by
  have he (k : Dir) (w : Point) :
      arrive p (carry i r D) (impulse p (carry i r D) H (act i r w) (carry i r D) (carry i r D))
        ∅ (act i r w) (act i r w) ((align i).dir k) =
      arrive p D (impulse p D H w D D) ∅ w w k := by
    simp only [arrive,sum_carry,move,(act i r).injective.eq_iff,((empty i r).add (next k w)).res,
      hh.push]
  simpa only [fix,maps_first] using he firstDir r

end Pivot

end C710.NoBLE.Directed.Spatial.Cut.Strip
