module

public import Insertion.CutMaxima
public import C710.Proofs.Detours

@[expose] public section


/-! M21, M24 and P11–P15, lines 749–755, 769–795 and 1577–1592.
A common lower bound for the slope and row-specific upper bounds. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Continuation

theorem slope_range (t : FiveTests hp j) (h : Window p) :
    105/100 ≤ linear p ∧ linear p ≤ 10661/10000 := by
  obtain ⟨hm,hm'⟩ := h.mu hp
  obtain ⟨_,hv,hv'⟩ := Prices.inv_bounds h hp
  have hu : u0 p ≤ 42/10000 := by
    apply (zero_u t).trans
    fin_cases j <;> norm_num [Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]
  constructor
  · unfold linear
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hv)
    rw [mu_atom hp]
    have hc := mul_le_mul h.lo (sub_le_sub_left hu 1) (by norm_num) p.property.1
    linarith only [hc]
  unfold linear
  apply le_trans (b:=20*(5315/100000:ℝ)*(100284/100000))
  · gcongr
  norm_num

theorem center_range (t : FiveTests hp j) (h : Window p) :
    99581/100000 ≤ central p ∧ central p ≤ 1 := by
  obtain ⟨hl,hu⟩ := slope_range t h
  have ha : 0 ≤ linear p := by linarith
  have hc : 0 ≤ reserved p := le_min measureReal_nonneg (by norm_num)
  have hd : reserved p ≤ 392/10^5 := min_le_right _ _
  exact ⟨by unfold central; linarith only [mul_le_mul hu hd hc (by norm_num)],
    sub_le_self _ (mul_nonneg ha hc)⟩

theorem row_linear {i : Fin 5} (h : OnRow i p) : linear p ≤ fine (budget i).a := by
  have hl : pTwo ≤ (p:ℝ) := by
    apply le_trans _ (show (left i:ℝ) ≤ p from h.1)
    fin_cases i <;> norm_num [left,Numeric.endpoint,pTwo,width]
  have ht := (scaled_mu_lt p hl (Detours.mu_le p hl h.2.2)).le.trans h.2.1
  have hd : mu p ≤ right i / cMu := by
    rw [le_div_iff₀ (by norm_num [cMu] : 0 < cMu),mul_comm]
    exact ht
  have hm := (mu_range h.2.2).1
  have hb : 0 < 1-(right i/cMu)^2 := by
    fin_cases i <;> norm_num [right,Numeric.endpoint,pTwo,width,cMu]
  unfold linear
  apply le_trans (b:=20*(right i/cMu)*(1-(right i/cMu)^2)⁻¹)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
      (by
        simpa only [one_div] using one_div_le_one_div_of_le hb (sub_le_sub_left (pow_le_pow_left₀ hm hd 2) 1)) (vpos h.2.2).le (mul_nonneg (by norm_num) (hm.trans hd))
  fin_cases i <;> norm_num [right,Numeric.endpoint,pTwo,width,cMu,fine,budget]


end C710.NoBLE.Directed.Spatial.Cut
