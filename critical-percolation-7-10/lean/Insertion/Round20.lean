module

public import Insertion.Round16
public import Insertion.ClearCut

@[expose] public section


/-! THM (57–77). The stopped-event estimates at 1159–1533 and 1556–1575
are proved in the imported comparison modules. The explicit arguments
are the same seven literature inputs as for the spatial criterion. -/
noncomputable section
namespace C710.Criterion
open NoBLE.Directed.Spatial

variable
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)

include lit finite nw

theorem main_of_literature : claim_main :=
  main_of_event_estimates lit finite nw Cut.event_estimates

end C710.Criterion
