module

public import Insertion.CutLedgers

@[expose] public section


/-! M24–M25, lines 1586–1592. Monotone evaluation on the common parameter interval. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Prices

def current (j : Fin 6) (p : unitInterval) (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :=
  f p (mu p) (1-mu p)⁻¹ (1-mu p^2)⁻¹ ((figures j).q p) (1-(figures j).q p)⁻¹

theorem inv_bounds (h : Window p) (hp : p < pc nnSteps) :
    (1-mu p)⁻¹ ≤ 10562/10000 ∧
    1 ≤ (1-mu p^2)⁻¹ ∧ (1-mu p^2)⁻¹ ≤ 100284/100000 := by
  obtain ⟨hm,hd⟩ := h.mu hp
  have hv : 0 < 1-mu p^2 := inv_pos.mp (vpos hp)
  refine ⟨?_,?_,?_⟩
  · rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (mu_range hp).2)]
    linarith
  · rw [← one_div,le_div_iff₀ hv]
    nlinarith
  rw [inv_le_iff_one_le_mul₀ hv]
  nlinarith [pow_le_pow_left₀ hm.le hd 2]

theorem ratio_bounds (t : FiveTests hp j) (h : Window p) :
    (figures j).q p ≤ 68/10000 ∧ (1-(figures j).q p)⁻¹ ≤ 1007/1000 := by
  have hd := t.axis.diagrams
  have hi : (figures j).I ≤ 3/500 := by
    linarith only [hd.branchCap,(Finite.uniform_prices j).2]
  have hq : (figures j).q p ≤ 68/10000 := by
    rw [Figures.q,ratio,div_eq_mul_inv]
    have hn := hd.pos
    have hu := inv_pos.mpr (sub_pos.mpr (mu_range hp).2)
    have ha := h.hi
    have hb := (inv_bounds h hp).1
    have hc := p.property.1
    apply le_trans (b:=20 * (5315/100000) * (3/500:ℝ) * (10562/10000))
    · gcongr
    norm_num
  refine ⟨hq,?_⟩
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (hd.q_range h.range).2)]
  linarith

set_option maxHeartbeats 2400000 in
theorem maximize (t : FiveTests hp j) (h : Window p) :
    current j p (rad j) ≤ ceiling (rad j) ∧
    current j p (phi j) ≤ ceiling (phi j) ∧
    current j p (absDen j) ≤ ceiling (absDen j) ∧
    current j p (signDen j) ≤ ceiling (signDen j) := by
  have hp₀ := p.property.1
  have hp₁ := h.hi
  obtain ⟨hm,hm'⟩ := h.mu hp
  have hu := inv_pos.mpr (sub_pos.mpr (mu_range hp).2)
  have hv := vpos hp
  obtain ⟨hu',_,hv'⟩ := inv_bounds h hp
  obtain ⟨hq',hw'⟩ := ratio_bounds t h
  obtain ⟨hq,hq₁⟩ := t.axis.diagrams.q_range h.range
  have hw := inv_pos.mpr (sub_pos.mpr hq₁)
  obtain ⟨hx,ht⟩ := (root_abs t).nonneg
  obtain ⟨hi,hz⟩ := (t.axis.diagrams.both.here firstDir).nonneg
  have he := (t.axis.diagrams.both.moved firstDir).nonneg.2
  have tr := (root_charge t true).nonneg.2
  obtain ⟨ox,ot⟩ := (root_charge t false).nonneg
  obtain ⟨ei,ez⟩ := ((dir_charge t true).here firstDir).nonneg
  have ee := ((dir_charge t true).moved firstDir).nonneg.2
  obtain ⟨oi,oz⟩ := ((dir_charge t false).here firstDir).nonneg
  have oe := ((dir_charge t false).moved firstDir).nonneg.2
  have hr : 0 ≤ (figures j).I-392/10^5+Finite.lowZero j 3 := by
    have h₀ := reserve_size t (t.axis.diagrams.tests.bounds h.range.lo h.range.hi) firstDir
    exact le_trans (tsum_nonneg (fun _ => abs_nonneg _)) h₀
  dsimp only [current,ceiling,rad,phi,absDen,signDen,first,tail,coeff,incr,oneCap]
  refine ⟨?_,?_,?_,?_⟩ <;> gcongr

end Prices

end C710.NoBLE.Directed.Spatial.Cut
