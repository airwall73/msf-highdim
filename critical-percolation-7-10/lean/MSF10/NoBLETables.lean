module

public import Mathlib

@[expose] public section


namespace MSF10.NoBLE

/-- [NUMERICAL] Rational ceilings on the five positive order sums and on the
inverse ratio evaluated with the rounded directed mass ceiling. -/
structure DiagramEnclosure where
  mass : ℚ
  moment : ℚ
  directedMass : ℚ
  directedShiftedMoment : ℚ
  directedMoment : ℚ
  inverseRatio : ℚ

def diagramEnclosure (mass directedMass moment directedShiftedMoment directedMoment
    inverseRatio : ℚ) : DiagramEnclosure where
  mass := mass / 10^12
  moment := moment / 10^12
  directedMass := directedMass / 10^12
  directedShiftedMoment := directedShiftedMoment / 10^12
  directedMoment := directedMoment / 10^12
  inverseRatio := inverseRatio / 10^12

/-- [NUMERICAL] Outward endpoints for the positive matrix sums at the pivot,
from the `Absolut` cells of `support/noble_arb_run.py` with the pivot inputs of
`support/verify_five_bins.py`. -/
def initialDiagramEnclosure : DiagramEnclosure :=
  diagramEnclosure 25720352591 5394991581 128339467047 10582679848 25368741673 6008567581

/-- [NUMERICAL] The same outward endpoints for the five prescribed bin rows. -/
def binDiagramEnclosure (row : Fin 5) : DiagramEnclosure :=
  ![diagramEnclosure 26699880920 5533970903 144536139673 12039522765 27983460848 6172554402,
    diagramEnclosure 27305809945 5616065989 159940357481 13480212235 30543677548 6273978579,
    diagramEnclosure 27962666608 5704141555 177622119824 15146457208 33477887242 6382377445,
    diagramEnclosure 28697170808 5801307427 198701679991 17151185768 36971640965 6501274087,
    diagramEnclosure 29525593976 5909164529 224173494461 19596170770 41186917015 6632520263] row

end MSF10.NoBLE
