module

public import MSF.Highdim.ProofCompeting
public import MSF.Highdim.ProofCompletedPrefix
public import MSF.Highdim.ProofExactMoment
public import MSF.Highdim.ProofInvasionLower
public import MSF.Highdim.ProofOneSoftSet
public import MSF.Highdim.ProofPrefixTransfer
public import MSF.Highdim.ProofTargetFewEdges
public import MSF.Highdim.ProofUnusedLabels

@[expose] public section


/-! The high-dimensional criterion and the main theorem from the literature inputs. -/

namespace MSF.Highdim

/-- The criterion from the percolation estimates and the forest-meeting criterion. -/
theorem criterion_of_literature
    (percolation : paperLemPercolationInputs) (meeting : ForestMeetingInput) :
    paperThmCriterion := by
  have exploration := exploration_proved
  have localBound := local_proved percolation
  have unusedLabels := unusedLabels_proved
  have clusterTests := clusterTests_of_inputs percolation
  have transfer := prefixTransfer_of_inputs (weakEscape_proved referenceExits_proved)
    targetManyEdges_proved targetFewEdges_proved
  have moments := exactMoment_of_lemmas transfer
    (prefixEnergy_of_inputs percolation flaggedCubes_proved)
    (targetDensity_proved percolation (localTests_proved percolation))
  have dyadicDensity := dyadicDensity_of_exploration_and_radius exploration moments
  have prefixRadius := prefixRadius_of_inputs percolation (clusterTests moments)
  have point := propPoint_of_inputs moments exploration prefixRadius dyadicDensity localBound
  have upper := propUpper_of_inputs point unusedLabels percolation meeting
  have completedLocation := completedLocation_proved percolation moments
  have completedPrefix := completedPrefix_proved percolation moments
  have competing := competing_of_percolationInputs percolation
  have forestLower := forestLower_of_inputs percolation completedLaw_proved completedLocation
    completedPrefix twoSoftSets_proved oneSoftSet_proved competing
  have invasionLower := invasionLower_of_inputs percolation completedPrefix oneSoftSet_proved
    competing completedLaw_proved completedLocation
  exact criterion_of_upper_and_lowers upper forestLower invasionLower

/-- The main theorem using the criterion and the two cited mean-field results. -/
theorem main_of_literature
    (percolation : paperLemPercolationInputs) (meeting : ForestMeetingInput)
    (nearestNeighbor : FitznerVanderHofstadInput) (spreadOut : HaraVanderHofstadSladeInput) :
    paperThmMain :=
  main_of_criterion nearestNeighbor spreadOut (criterion_of_literature percolation meeting)

end MSF.Highdim
