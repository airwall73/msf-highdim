module

public import Insertion.DownMatrix
public import Insertion.ArcCut

@[expose] public section


/-! M17–M19 (1529–1533 and 1571–1575). Check polynomial charges against both lower matrix columns using integer arithmetic only. -/
namespace C710.NoBLE.Finite.Down
open Finset
open scoped NNReal

def speed (j : Fin 6) : ℕ := ![722935,772065,799425,828828,863730,903903] j
def topR (j : Fin 6) : Vec := ⟨![293821090,362624650,409814030,464507130,530485520,611005490] j,![411390667,572867764,642930416,725588302,824430994,946164519] j,![132151213,194862072,217824136,245137531,277669718,317904230] j⟩
def topD (j : Fin 6) : Vec := ⟨![29728346,35344002,39333557,43948452,49490334,56227666] j,![33223198,45283915,50555124,56770666,64196885,73334347] j,![8778206,12915637,14441951,16258121,18422890,21101476] j⟩

def poly (v : Vec) (n : ℕ) := v.x+n*v.y+n*n*v.z

def pays (j : Fin 6) (n : ℕ) : Bool :=
  let v := amount (inputs j) n
  decide (poly (topR j) n * speed j ^ n * scale ≤ v.1 * (10^10 * (10^7)^n)) &&
  decide (poly (topD j) n * speed j ^ n * scale ≤ v.2 * (10^10 * (10^7)^n))

def gap (j : Fin 6) (n : ℕ) : Bool :=
  (j == 1 && decide (n ≤ 6)) || ((j == 2 || j == 3) && (n == 2 || n == 4)) ||
    (j == 4 && n == 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem checked (j : Fin 6) {n : ℕ} (ha : 2 ≤ n)
    (hb : n < C710.NoBLE.Directed.Spatial.Cut.Strip.Arc.limit j)
    (hc : gap j n = false) : pays j n = true := by
  fin_cases j <;> norm_num [C710.NoBLE.Directed.Spatial.Cut.Strip.Arc.limit] at hb
  all_goals interval_cases n <;> first | exact (absurd hc (by decide)) | decide +kernel

end C710.NoBLE.Finite.Down
