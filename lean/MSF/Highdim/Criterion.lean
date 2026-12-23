module

public import MSF.Highdim.ProofForestLower
public import MSF.Highdim.ProofInvasionLower
public import MSF.Highdim.ProofPropUpper
public import MSF.Highdim.Skeleton

@[expose] public section


/-! Compose the proved bounds into the criterion and the main theorem. -/

namespace MSF.Highdim

/-- The high-dimensional criterion from the remaining inputs to the three bounds. -/
theorem criterion_of_all_inputs
    (point : paperPropPoint) (unusedLabels : paperLemUnusedLabels)
    (percolation : paperLemPercolationInputs) (meeting : ForestMeetingInput)
    (completedLaw : paperLemCompletedLaw) (completedLocation : paperLemCompletedLocation)
    (completedPrefix : paperLemCompletedPrefix) (twoSoft : paperLemTwoSoftSets)
    (oneSoft : paperLemOneSoftSet) (competing : paperLemCompeting) : paperThmCriterion :=
  criterion_of_upper_and_lowers
    (propUpper_of_inputs point unusedLabels percolation meeting)
    (forestLower_of_inputs percolation completedLaw completedLocation completedPrefix
      twoSoft oneSoft competing)
    (invasionLower_of_inputs percolation completedPrefix oneSoft competing completedLaw
      completedLocation)

/-- The main theorem from the criterion inputs and the two mean-field results. -/
theorem main_of_all_inputs
    (point : paperPropPoint) (unusedLabels : paperLemUnusedLabels)
    (percolation : paperLemPercolationInputs) (meeting : ForestMeetingInput)
    (completedLaw : paperLemCompletedLaw) (completedLocation : paperLemCompletedLocation)
    (completedPrefix : paperLemCompletedPrefix) (twoSoft : paperLemTwoSoftSets)
    (oneSoft : paperLemOneSoftSet) (competing : paperLemCompeting)
    (nearestNeighbor : FitznerVanderHofstadInput) (spreadOut : HaraVanderHofstadSladeInput) :
    paperThmMain :=
  main_of_criterion nearestNeighbor spreadOut
    (criterion_of_all_inputs point unusedLabels percolation meeting completedLaw
      completedLocation completedPrefix twoSoft oneSoft competing)

end MSF.Highdim
