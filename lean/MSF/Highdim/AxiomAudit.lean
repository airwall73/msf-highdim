import MSF.Highdim.ProofCountCap
import MSF.Highdim.ProofCorPrefixEnergy
import MSF.Highdim.ProofPrefixTransfer
import MSF.Highdim.ProofCapacityVolume
import MSF.Highdim.ProofExactMoment
import MSF.Highdim.ProofDyadicDensity
import MSF.Highdim.ProofForestLower
import MSF.Highdim.ProofInvasionLower
import MSF.Highdim.ProofPropUpper
import MSF.Highdim.Criterion
import MSF.Highdim.ProofPropPoint
import MSF.Highdim.ProofExploration
import MSF.Highdim.ProofLocal
import MSF.Highdim.ProofClusterTests
import MSF.Highdim.ProofPrefixRadius
import MSF.Highdim.ProofCompletedLocation
import MSF.Highdim.ProofTargetDensity
import MSF.Highdim.ProofLocalTests
import MSF.Highdim.ProofPrefixEnergy
import MSF.Highdim.ProofFlaggedCubes
import MSF.Highdim.ProofCompletedLaw
import MSF.Highdim.ProofCompletedPrefix
import MSF.Highdim.ProofTwoSoftSets
import MSF.Highdim.ProofOneSoftSet
import MSF.Highdim.ProofCompeting
import MSF.Highdim.ProofSoftFarHit
import MSF.Highdim.ProofReferenceExits
import MSF.Highdim.ProofWeakEscape
import MSF.Highdim.ProofTargetManyEdges
import MSF.Highdim.ProofTargetFewEdges
import MSF.Highdim.ProofUnusedLabels
import MSF.Highdim.ProofCorVolume
import MSF.Highdim.MainTheorem
import MSF.Highdim.Skeleton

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
