module

public import Insertion.ConcreteDecay

@[expose] public section


/-! INIT and P04, lines 576, 749–755, 769–795, 1577–1592.
This checks the scalar margins separately from the coefficient estimates. -/
noncomputable section
namespace C710.NoBLE.Finite
open Continuation

/-- Bounds on the constant numerator, its two errors, the linear
denominator coefficient and the negative signed trace, in units of 10⁻¹⁸. -/
structure Limits where
  floor : ℕ
  cap : ℕ
  linear : ℕ
  rest : ℕ
  slope : ℕ
  trace : ℕ

def startLimits : Limits :=
  ⟨995808226346094358,1000000000000000000,1793393594383487,19815327406259668,1049433318134235559,92067131166671544⟩

def limits : Fin 5 → Limits :=
  ![⟨995738969086558804,1000000000000000000,1857686391783508,20825854140188678,1046870176754319960,103620968233517673⟩,
    ⟨995701054449695122,1000000000000000000,1882661496643728,21436901318214530,1046798655733569305,113701942868627287⟩,
    ⟨995662128463437044,1000000000000000000,1908660004965645,22104752730012465,1046725129108488342,125270847088608505⟩,
    ⟨995621400817406715,1000000000000000000,1936510768233652,22858998224212149,1046647972126198681,139076122672226303⟩,
    ⟨995578990684710494,1000000000000000000,1966077355160199,23717986584042060,1046567442204319592,155761916763732164⟩]

def val (n : ℕ) := (n : ℝ) / 10^18
def error (l : Limits) := val l.linear + val l.rest
def lower (l : Limits) := val l.slope - val l.trace

theorem start_margin :
    error startLimits < val startLimits.floor ∧
    19*10^6*(val startLimits.cap + error startLimits) < 18*1126388*lower startLimits := by
  norm_num [error,val,startLimits,lower]

set_option maxHeartbeats 900000 in
theorem row_margins (j : Fin 5) :
    969/1000 < val (limits j).floor - error (limits j) ∧
    890/1000 ≤ lower (limits j) ∧
    19 * (val (limits j).cap + error (limits j)) ≤ 18*inner j*lower (limits j) ∧
    0 < inner j := by
  fin_cases j <;> norm_num [val,error,lower,limits,Continuation.inner]

/-- The comparisons still needed at lines 749–755, 1571–1592.
u and v must give an actual expansion with the stated truncation error.
The arithmetic of the last spectral inequality is independent of this step. -/
def ExpansionAt (p : unitInterval) (B : ℝ) (l : Limits) : Prop :=
  ∃ u v a S c e, OrderChecks p u v B a S c e ∧
    val l.floor ≤ c ∧ c ≤ val l.cap ∧ e ≤ error l ∧ val l.slope ≤ a ∧ S ≤ val l.trace

/-- Open, lines 576, 749–755, 784 and 1571–1592. -/
def StartExpansion := ∃ B, ExpansionAt StartingPoint.start B startLimits

/-- Open, lines 749–755, 769–795 and 1571–1592. -/
def RowExpansion := ∃ B, 0 < B ∧ ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    ExpansionAt p B (limits j)

theorem initial_checks (hx : StartExpansion) : StartChecks := by
  obtain ⟨B,u,v,a,S,c,e,ho,hc,hc',he,ha,hs⟩ := hx
  have hd : lower startLimits ≤ a-S := sub_le_sub ha hs
  refine ⟨u,v,B,a,S,c,e,ho,he.trans_lt (start_margin.1.trans_le hc),?_⟩
  linarith only [start_margin.2,hc',he,hd]

theorem continuation_checks (hx : RowExpansion) : RowChecks := by
  obtain ⟨B,hB,h⟩ := hx
  refine ⟨B,hB,fun j hj p hp hseg => ?_⟩
  obtain ⟨u,v,a,S,c,e,ho,hc,hc',he,ha,hs⟩ := h j hj p hp hseg
  obtain ⟨hl,hd,hu,hi⟩ := row_margins j
  have hgap : lower (limits j) ≤ a-S := sub_le_sub ha hs
  refine ⟨u,v,a,S,c,e,ho,hl.trans_le (sub_le_sub hc he),hd.trans hgap,?_⟩
  apply le_trans _ (hu.trans (mul_le_mul_of_nonneg_left hgap (by positivity)))
  exact mul_le_mul_of_nonneg_left (add_le_add hc' he) (by norm_num)

end C710.NoBLE.Finite
