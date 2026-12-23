module

public import Insertion.CutMaxima

@[expose] public section


/-! M22–M25 (1577–1592). Evaluation of the geometric remainders
and the two denominator terms in the same variables. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Prices

variable (t : FiveTests hp j) (h : Window p)

include t h in
theorem radius_eq :
    mainRad j p + ((figures j).radius p).rest ((figures j).q p) 1 = current j p (rad j) := by
  rw [Series.one _ (t.axis.diagrams.q_range h.range).2]
  simp only [mainRad,current,rad,Figures.radius,Figures.massSeries,Figures.L,div_eq_mul_inv,
    zero_mul,add_zero]

include t h in
theorem phi_eq :
    mainPhi j p + ((figures j).phi p).rest ((figures j).q p) 1 = current j p (phi j) := by
  obtain ⟨hl,hu⟩ := t.axis.diagrams.q_range h.range
  rw [Series.one _ hu]
  simp only [mainPhi,current,phi,Figures.phi,Figures.momentSeries,Figures.L,Figures.T,
    (figures j).slope_I p hl]
  simp only [div_eq_mul_inv,← inv_pow]

theorem first_le (hp : p < pc nnSteps) (h : Window p) (a b : Figures) :
    mainDen a b p ≤ first a b p (mu p) (1-mu p^2)⁻¹ := by
  have hv := (inv_bounds h hp).2.1
  unfold mainDen first
  linarith only [hv]

theorem incr_eq (hl : 0 < (figures j).q p) :
    ((figures j).den p).d * (figures j).q p = incr j p (mu p) (1-mu p)⁻¹ (1-mu p^2)⁻¹ := by
  let d := figures j
  have he : d.slope p * d.q p = 20*(p:ℝ)*(d.Ie + mu p*d.I₀)/(1-mu p^2) :=
    div_mul_cancel₀ _ hl.ne'
  simp only [Figures.den,Figures.momentSeries,Figures.L,incr]
  rw [show ∀ a b : ℝ, a*(20*(d.slope p*b))*d.q p =
      a*(20*(d.slope p*d.q p*b)) from fun _ _ => by ring,he]
  unfold d
  ring

theorem coeff_eq :
    ((figures j).den p).c = coeff j p (mu p) (1-mu p)⁻¹ (1-mu p^2)⁻¹ := by
  simp [Figures.den,Figures.momentSeries,Figures.T,Figures.L,coeff]

theorem tail_eq (hl : 0 < (figures j).q p) (hu : (figures j).q p < 1) :
    ((figures j).den p).rest ((figures j).q p) 2 = current j p (tail j) := by
  rw [Series.two _ hu,coeff_eq,incr_eq hl]
  simp only [current,tail,div_eq_mul_inv,← inv_pow]

include t h in
theorem abs_le :
    mainDen (figures j) (figures j) p + ((figures j).den p).term ((figures j).q p) 1 +
    ((figures j).den p).rest ((figures j).q p) 2 ≤ current j p (absDen j) := by
  obtain ⟨hl,hu⟩ := t.axis.diagrams.q_range h.range
  simp only [Series.term,one_mul,Nat.cast_one,pow_one,add_mul,coeff_eq,incr_eq hl,tail_eq hl hu]
  exact add_le_add (add_le_add (first_le hp h _ _) le_rfl) le_rfl

include t h in
theorem signed_le :
    mainDen (sideCost j true) (sideCost j false) p + mainOne j p +
    ((figures j).den p).rest ((figures j).q p) 2 ≤ current j p (signDen j) := by
  obtain ⟨hl,hu⟩ := t.axis.diagrams.q_range h.range
  rw [tail_eq hl hu]
  apply add_le_add _ le_rfl
  apply add_le_add (first_le hp h _ _)
  have he : (figures j).slope p * (figures j).q p =
      20*(p:ℝ)*((figures j).Ie + mu p*(figures j).I₀)/(1-mu p^2) :=
    div_mul_cancel₀ _ hl.ne'
  apply le_of_eq
  simp only [mainOne,Figures.value,Figures.trace,Nat.cast_one,one_mul,pow_one,
    mul_zero,add_zero,one_div,add_mul]
  rw [mul_right_comm ((figures j).slope p),he]
  simp only [div_eq_mul_inv]

end Prices

end C710.NoBLE.Directed.Spatial.Cut
