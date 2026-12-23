module

public import Insertion.StripMissWeight

@[expose] public section


/-! M14–M16 (1558–1569). The histories whose initial cut has
source zero are fully priced. State exactly how much is left
for the initial cuts away from zero in all four columns. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped ENNReal

def reserve (j : Fin 6) (i : Fin 5) :=
  remaining j i - ![1880/10^6,94/10^6,20*distinctCost j,2*(distinctCost j+94/10^6),0] i

set_option maxHeartbeats 2400000 in
theorem reserve_minima (j : Fin 6) :
    2122/10^6 ≤ reserve j 0 ∧ 593/10^6 ≤ reserve j 1 ∧
    4387/10^6 ≤ reserve j 2 ∧ 2896/10^6 ≤ reserve j 3 := by
  fin_cases j <;> norm_num [reserve,remaining,amount,spread,coreMass,coreSquare,distinctCost,
    fullCap,openCap,Finite.lowOne,Finite.lowZero,Finite.diagramBudget,
    Finite.values,Finite.units,Finite.scale]

def away (p : unitInterval) (x : Point) := ∑' k, awayCut p x k

def balances (hp : p < pc nnSteps) (j : Fin 6) := ∀ s : Finset Point,
    (∑ x ∈ s, |(actual hp 1).xi.fn x| * 1) - Finite.lowOne j 0 ≤
      (∑ x ∈ s, away p x) - reserve j 0 ∧
    (∑ x ∈ s, |((actual hp 1).directed firstDir).fn x| * 1) - Finite.lowOne j 1 ≤
      (∑ x ∈ s, future p 1 (start firstDir) x) - reserve j 1 ∧
    (∑ x ∈ s, |(actual hp 1).xi.fn x| * R x) - Finite.lowOne j 2 ≤
      (∑ x ∈ s, away p x * R x) - reserve j 2 ∧
    (∑ x ∈ s, |((actual hp 1).directed firstDir).fn x| * displaced firstDir x)
      - Finite.lowOne j 3 ≤
      (∑ x ∈ s, future p 1 (start firstDir) x * displaced firstDir x) - reserve j 3

theorem zero_cut (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : weights p 2 ≤ ENNReal.ofReal (openCap j)) (hb : (p:ℝ) ≤ 1/2)
    (hc : priced p j) : balances hp j := by
  intro s
  have hm (i) := missing_mass hp h hu hf hb i s
  have ht (i) := missing_weight hp h hu hf hw hb i s
  have hd := missing_shift hp h hu hf hw hb s
  have ha : ∑ x ∈ s, ∑ i, missing p i x ≤ 1880/10^6 := by
    rw [sum_comm]
    apply (sum_le_sum fun i _ => hm i).trans
    norm_num [Dir]
  have he : ∑ x ∈ s, (∑ i, missing p i x) * R x ≤ 20*distinctCost j := by
    simp only [sum_mul]
    rw [sum_comm]
    apply (sum_le_sum fun i _ => ht i).trans
    norm_num [Dir]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := overrun hp hc s
  simp only [rootRest,branchRest,add_mul,sum_add_distrib] at h₀ h₁ h₂ h₃
  unfold away
  rw [show reserve j 0 = remaining j 0 - 1880/10^6 from rfl,
    show reserve j 1 = remaining j 1 - 94/10^6 from rfl,
    show reserve j 2 = remaining j 2 - 20*distinctCost j from rfl,
    show reserve j 3 = remaining j 3 - 2*(distinctCost j+94/10^6) from rfl]
  exact ⟨by linarith only [h₀,ha],by linarith only [h₁,hm firstDir],
    by linarith only [h₂,he],by linarith only [h₃,hd]⟩

theorem balance_start : balances NoSquare.start_below 0 := by
  have hw : weights StartingPoint.start 2 ≤ ENNReal.ofReal (openCap 0) :=
    Continuation.checked_shells.columns.weights_le 2
  exact zero_cut NoSquare.start_below le_rfl (by norm_num [StartingPoint.start,Numeric.endpoint])
    (.inl rfl) hw (by norm_num [StartingPoint.start,pTwo]) priced_start

theorem balance_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    balances h.2.2 i.succ := by
  have hb : (p:ℝ) ≤ 1/2 := by linarith [(row_window h s).hi]
  have he : openCap i.succ = Continuation.limits i 2 := by
    fin_cases i <;> norm_num [openCap,Continuation.limits]
  exact zero_cut h.2.2 (row_lo h) h.2.1 (.inr (row_hi h s))
    (by rw [he]; exact ((s p ⟨h.1,le_rfl⟩).2 2).2) hb (priced_row h s)

end C710.NoBLE.Directed.Spatial.Cut.Strip
