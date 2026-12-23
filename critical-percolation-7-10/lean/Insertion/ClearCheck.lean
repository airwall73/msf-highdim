module

public import Insertion.RapidCut

@[expose] public section


/-! M17–M19 (1529–1533 and 1571–1575). Ten additional pairs with separate allowances for the two arrival sites. -/
namespace C710.NoBLE.Finite.Down
open Finset
open scoped NNReal

def newR (j : Fin 6) : Vec := ⟨![274813030,311206480,354708050,404732770,465052510,538395850] j,![371221830,504499293,567912115,642475402,731753332,841608601] j,![116983607,173492378,194070922,218525938,247713054,283828884] j⟩
def newD (j : Fin 6) : Vec := ⟨![27854161,30895676,34540224,38724706,43746722,49828977] j,![30069107,40072550,44826163,50413710,57097671,65314487] j,![7770690,11499234,12867090,14493175,16435319,18839662] j⟩
def clears (j : Fin 6) (n : ℕ) : Bool :=
  let v := amount (inputs j) n
  decide (poly (newR j) n * speed j ^ n * scale ≤ v.1 * (10^10 * (10^7)^n)) &&
  decide (poly (newD j) n * speed j ^ n * scale ≤ v.2 * (10^10 * (10^7)^n))


open C710.NoBLE.Directed.Spatial.Cut.Strip

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
theorem finished (j : Fin 6) {n : ℕ} (h : n ∈ Rapid.positions j) : clears j n = true := by
  have hn : n ≤ 6 := by fin_cases j <;> simp [Rapid.positions] at h <;> omega
  fin_cases j <;> interval_cases n <;> first | exact (absurd h (by decide)) | decide +kernel

noncomputable section
theorem both_new (j : Fin 6) {n : ℕ} (hc : clears j n = true) :
    envelope j (newR j) n ≤ (atOrder (inputs j) n 2:ℝ) ∧
    envelope j (newD j) n ≤ (atOrder (inputs j) n 3:ℝ) := by
  simp only [clears,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hr,hd⟩ := bounds (inputs j) n
  exact ⟨(translate _ _ _ _ hc.1).trans (NNReal.coe_le_coe.mpr hr),
    (translate _ _ _ _ hc.2).trans (NNReal.coe_le_coe.mpr hd)⟩

end

end C710.NoBLE.Finite.Down
