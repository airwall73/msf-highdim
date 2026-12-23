module

public import Insertion.CutNear

@[expose] public section


/-! M13, line 1556. The nearest shell in each box. All endpoints of
this shell have squared length one, so the same price pays its mass
and its second moment. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness
open Continuation
open scoped ENNReal

def nearPrice (j : Fin 6) : ℝ :=
  ![4356324151,4428187950,4500346656,4572800343,4645549086,4718592955] j / 10^12

def nearDetour (j : Fin 6) : ℝ :=
  ![3861313971,3915975475,3970646064,4025325739,4080014504,4134712359] j / 10^12

def estimate (t : ℝ) := 56409867/10^9 + 20*(t-pTwo)*(827/10000)

theorem numbers (j : Fin 6) :
    0 ≤ nearDetour j ∧ estimate (Numeric.endpoint j) ≤
      Numeric.endpoint j + (1-Numeric.endpoint j)*nearDetour j ∧
    20*estimate (Numeric.endpoint j)*nearDetour j ≤ nearPrice j := by
  fin_cases j <;> norm_num [nearPrice,nearDetour,estimate,Numeric.endpoint,pTwo,width]

def Near (p : unitInterval) (j : Fin 6) : Prop :=
  ∀ i, 20*(law p).real (doubleEvent (edge i)) ≤ nearPrice j

theorem near (hp : p < pc nnSteps) (h : Window p) (h₁ : (p:ℝ) ≤ Numeric.endpoint j)
    (ht : tau nnSteps p axis0 ≤ estimate p) : Near p j := by
  obtain ⟨hd,hu,hc⟩ := numbers j
  have hm : estimate p ≤ (p:ℝ)+(1-p)*nearDetour j := by
    unfold estimate at *
    linarith only [hu,h₁,mul_nonneg (sub_nonneg.mpr h₁) hd]
  have hb := Detour.of_tau hp h.range.lo _ (ht.trans hm)
  have hr : (p:ℝ)+(1-p)*u0 p ≤ estimate (Numeric.endpoint j) := by
    have ht' : (p:ℝ)+(1-p)*u0 p = tau nnSteps p axis0 := by
      have heq := mul_left_cancel₀ h.range.lo.ne' ((mu_atom hp).symm.trans (mu_formula p))
      have hpos : 0 < 1-(p:ℝ) := sub_pos.mpr (lt_of_lt_of_le hp (pc nnSteps).property.2)
      rw [eq_div_iff hpos.ne'] at heq
      linarith only [heq]
    have : estimate p ≤ estimate (Numeric.endpoint j) := by unfold estimate; linarith only [h₁]
    exact (ht'.trans_le ht).trans this
  intro i
  apply (mul_le_mul_of_nonneg_left (adjacent hp (by linarith [h.hi]) i) (by norm_num : (0:ℝ) ≤ 20)).trans
  rw [show 20*((p:ℝ)*u0 p+(1-p)*(u0 p)^2) = 20*((p:ℝ)+(1-p)*u0 p)*u0 p by ring]
  have hn : 0 ≤ u0 p := measureReal_nonneg
  have he : 0 ≤ estimate (Numeric.endpoint j) :=
    (add_nonneg p.property.1 (mul_nonneg (sub_nonneg.mpr p.property.2) hn)).trans hr
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hb hn (by positivity)).trans hc

theorem near_start : Near StartingPoint.start 0 :=
  near NoSquare.start_below start_window (by norm_num [StartingPoint.start,Numeric.endpoint])
    (by simpa [estimate,StartingPoint.start] using Detour.start_tau)

theorem near_row {i : Fin 5} (h : OnRow i p) (s : Segment i p) (bk : Tails.ConnectionBK nnSteps p) :
    Near p i.succ := by
  have hl : StartingPoint.start ≤ p := by
    apply le_trans _ h.1
    change pTwo ≤ (left i:ℝ)
    fin_cases i <;> norm_num [left,Numeric.endpoint,pTwo,width]
  have hu : (p:ℝ) ≤ pTwo + width/20 := by
    apply h.2.1.trans
    fin_cases i <;> norm_num [right,Numeric.endpoint,pTwo,width]
  have hf : F2 p ≤ 5/4 := by
    apply (s p ⟨h.1,le_rfl⟩).1.trans
    fin_cases i <;> norm_num [Continuation.outer]
  exact near h.2.2 (row_window h s) h.2.1 (Detour.rise hl h.2.2 hu hf bk)

end Witness

end C710.NoBLE.Directed.Spatial.Cut
