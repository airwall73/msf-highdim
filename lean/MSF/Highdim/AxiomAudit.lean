module

public import MSF.Highdim.ProofCountCap
public import MSF.Highdim.ProofCorPrefixEnergy
public import MSF.Highdim.ProofPrefixTransfer
public import MSF.Highdim.ProofCapacityVolume
public import MSF.Highdim.ProofExactMoment
public import MSF.Highdim.ProofDyadicDensity
public import MSF.Highdim.ProofForestLower
public import MSF.Highdim.ProofInvasionLower
public import MSF.Highdim.ProofPropUpper
public import MSF.Highdim.Criterion
public import MSF.Highdim.ProofPropPoint
public import MSF.Highdim.ProofExploration
public import MSF.Highdim.ProofLocal
public import MSF.Highdim.ProofClusterTests
public import MSF.Highdim.ProofPrefixRadius
public import MSF.Highdim.ProofCompletedLocation
public import MSF.Highdim.ProofTargetDensity
public import MSF.Highdim.ProofLocalTests
public import MSF.Highdim.ProofPrefixEnergy
public import MSF.Highdim.ProofFlaggedCubes
public import MSF.Highdim.ProofCompletedLaw
public import MSF.Highdim.ProofCompletedPrefix
public import MSF.Highdim.ProofTwoSoftSets
public import MSF.Highdim.ProofOneSoftSet
public import MSF.Highdim.ProofCompeting
public import MSF.Highdim.ProofSoftFarHit
public import MSF.Highdim.ProofReferenceExits
public import MSF.Highdim.ProofWeakEscape
public import MSF.Highdim.ProofTargetManyEdges
public import MSF.Highdim.ProofTargetFewEdges
public import MSF.Highdim.ProofUnusedLabels
public import MSF.Highdim.ProofCorVolume
public import MSF.Highdim.MainTheorem
public import MSF.Highdim.Skeleton

@[expose] public section


/-! Axiom profile of every proved entry point of the high-dimensional verification.
Each line must report only propext, Classical.choice, Quot.sound. -/

#print axioms MSF.Highdim.lemCountCap
#print axioms MSF.Highdim.corPrefixEnergy_of_inputs
#print axioms MSF.Highdim.corPrefixEnergyAtCutoffs_of_inputs
#print axioms MSF.Highdim.prefixTransfer_of_inputs
#print axioms MSF.Highdim.capacityVolume_of_prefixTransfer
#print axioms MSF.Highdim.paperLemCapacityVolume_of_prefixTransfer
#print axioms MSF.Highdim.exactMoment_of_lemmas
#print axioms MSF.Highdim.dyadicDensity_of_exploration_and_radius
#print axioms MSF.Highdim.forestLower_of_inputs
#print axioms MSF.Highdim.invasionLower_of_inputs
#print axioms MSF.Highdim.propUpper_of_inputs
#print axioms MSF.Highdim.propPoint_of_inputs
#print axioms MSF.Highdim.exploration_proved
#print axioms MSF.Highdim.local_proved
#print axioms MSF.Highdim.clusterTests_of_inputs
#print axioms MSF.Highdim.prefixRadius_of_inputs
#print axioms MSF.Highdim.completedLocation_proved
#print axioms MSF.Highdim.targetDensity_proved
#print axioms MSF.Highdim.localTests_proved
#print axioms MSF.Highdim.prefixEnergy_of_inputs
#print axioms MSF.Highdim.flaggedCubes_proved
#print axioms MSF.Highdim.completedLaw_proved
#print axioms MSF.Highdim.completedPrefix_proved
#print axioms MSF.Highdim.twoSoftSets_proved
#print axioms MSF.Highdim.oneSoftSet_proved
#print axioms MSF.Highdim.competing_of_percolationInputs
#print axioms MSF.Highdim.softFarHit_proved
#print axioms MSF.Highdim.referenceExits_proved
#print axioms MSF.Highdim.weakEscape_proved
#print axioms MSF.Highdim.targetManyEdges_proved
#print axioms MSF.Highdim.targetFewEdges_proved
#print axioms MSF.Highdim.unusedLabels_proved
#print axioms MSF.Highdim.corVolume_proved
#print axioms MSF.Highdim.criterion_of_upper_and_lowers
#print axioms MSF.Highdim.main_of_criterion
#print axioms MSF.Highdim.criterion_of_all_inputs
#print axioms MSF.Highdim.main_of_all_inputs
#print axioms MSF.Highdim.criterion_of_literature
#print axioms MSF.Highdim.main_of_literature
