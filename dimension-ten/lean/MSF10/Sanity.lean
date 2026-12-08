/- Dependency probe: the released `msf-highdim` formalization is on the import path, its criterion
   theorem (which is `[BGP]` Theorem 2 for the dimension-ten manuscript) is kernel-checked, and its
   axiom profile is the expected one. This module is the `lake build` smoke test for phase R4. -/
import Mathlib
import MSF.Highdim.MainTheorem

namespace MSF10

#check MSF.Highdim.criterion_of_literature
#print axioms MSF.Highdim.criterion_of_literature

/-- Placeholder so the module exports something. -/
def sanity : Nat := 0

end MSF10