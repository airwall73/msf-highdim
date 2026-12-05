/-
The axiom profile of every entry point of this formalization.

Run `lake env lean MainAxioms.lean`. Each line must end in the three standard
axioms only — `propext`, `Classical.choice`, `Quot.sound` — and nothing else.
A line mentioning `sorryAx` would mean an unproved step slipped in.
-/
import MSF.Highdim.ProofCountCap
import MSF.Highdim.ProofCorPrefixEnergy
import MSF.Highdim.ProofPrefixTransfer
import MSF.Highdim.ProofCapacityVolume
import MSF.Highdim.ProofExactMoment
import MSF.Highdim.ProofDyadicDensity
import MSF.Highdim.Skeleton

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