module

public import Insertion.Round15
public import Insertion.CutRemainder

@[expose] public section


/-! THM, lines 57–77. The leading comparisons are consequences of the
stopped-event bounds at 1159–1533 and 1556–1575. The latter remain open. -/
noncomputable section
namespace C710.Criterion
open NoBLE.Directed.Spatial

variable
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)

include lit finite nw

theorem main_of_stopped_diagrams (b : Cut.StoppedDiagrams) : claim_main :=
  main_of_percolation_estimates lit finite nw b.start.initial b.continueRows

theorem main_of_event_estimates (b : Cut.EventEstimates) : claim_main :=
  main_of_stopped_diagrams lit finite nw
    (b.stopped (lit 10 nnSteps (by decide) Bootstrap.nn_admissible).bk)

end C710.Criterion
