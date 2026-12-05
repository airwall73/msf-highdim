import MSF.Highdim.ProofCountCap
import MSF.Highdim.ProofCorPrefixEnergy
import MSF.Highdim.ProofPrefixTransfer
import MSF.Highdim.ProofCapacityVolume
import MSF.Highdim.ProofExactMoment
import MSF.Highdim.ProofDyadicDensity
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
#print axioms MSF.Highdim.criterion_of_upper_and_lowers
#print axioms MSF.Highdim.main_of_criterion