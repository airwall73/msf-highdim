module

public import Insertion.Round14
public import Insertion.CutClose
public import Insertion.CutExact

@[expose] public section


/-! THM, lines 57–77. Initial and row diagram estimates are open at
576, 664–677, 749–755, 769–795, 1558–1592. The finite expansion uses
the actual Bernoulli percolation law and needs no FH premise. -/
noncomputable section
namespace C710.Criterion
open NoBLE.Directed.Spatial

theorem main_of_percolation_estimates
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (init : Cut.Initial) (steps : Cut.Rows) : claim_main :=
  main_of_spatial_tests lit finite nw init.spatial steps.spatial

end C710.Criterion
