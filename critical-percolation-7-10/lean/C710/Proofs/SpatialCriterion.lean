module

public import C710.Proofs.AnalyticCut
public import C710.Proofs.CriticalEndpoint

@[expose] public section


/-! Proposition 1.2 with only the cited literature as inputs. -/

noncomputable section
namespace C710.Criterion

open Numeric Deconvolution
open scoped ENNReal

/-- CRIT, lines 114–122 and 413–419. LAB, LEXP, LBK and LHARA are
the four fields of Literature. LBCH1 and LBCH3 refer to a common
finite expansion. LNW supplies spanning-tree packing. -/
theorem spatial_of_literature
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams) :
    claim_spatialCriterion :=
  spatial_of_estimates lit finite nw (fun _ _ => critical_interior)
    (fun _ _ => Endpt.critical_endpoint)

/-- THM, lines 57–77 and 850. The remaining internal inputs at the
graph-specific boundary are SF, SB, NF and the two NB6 inequalities. -/
theorem main_of_graph_estimates
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (nw : Packing.NashWilliams)
    (hSF : Main.AllSpread Main.FourierInput) (hSB : Main.AllSpread Main.BlockInput)
    (hNF : Main.FourierInput nnSteps)
    (hB : barTriangle < ENNReal.ofReal (38464 / 100000))
    (hV : openTriangle < ENNReal.ofReal (29280 / 100000)) : claim_main :=
  Main.main_of_estimates (spatial_of_literature lit finite nw) hSF hSB hNF hB hV

end C710.Criterion
