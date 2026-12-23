module

public import Insertion.CutControl

@[expose] public section


/-! M22–M23, lines 1577–1584. The conversion tail prices agree with the two closed forms in the paper. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

namespace Series
variable (s : Series) {q : ℝ}

theorem one (h : q < 1) :
    s.rest q 1 = s.c * (q/(1-q)) + s.d * (q/(1-q)^2) := by
  simp only [rest,price,sum_range_succ,sum_range_zero,zero_add,term,Nat.cast_zero,
    zero_mul,add_zero,pow_zero,mul_one]
  have := sub_pos.mpr h
  field_simp
  ring

theorem two (h : q < 1) :
    s.rest q 2 = s.c * (q^2/(1-q)) + s.d * q * (q/(1-q)^2 + q/(1-q)) := by
  simp only [rest,price,sum_range_succ,sum_range_zero,zero_add,term,Nat.cast_zero,
    zero_mul,add_zero,pow_zero,mul_one,Nat.cast_one,one_mul,pow_one]
  have := sub_pos.mpr h
  field_simp
  ring

end Series

namespace Figures
variable (d : Figures) (p : unitInterval)

def data : Data := ⟨20,mu p,p,d.X,d.I,d.X',d.Ie,d.I₀⟩

theorem adjusted (hm : 0 < mu p) :
    mu p * (1+(p:ℝ)/mu p*d.X) = d.L p := by
  rw [L,mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hm.ne']

theorem slope_I (h : 0 < d.q p) :
    d.slope p * (d.I / (1 - mu p)) = (d.Ie + mu p*d.I₀) / (1-mu p^2) := by
  apply mul_right_cancel₀ h.ne'
  rw [mul_right_comm,slope,div_mul_cancel₀ _ h.ne',q,ratio]
  ring

theorem phi_exact (hm : 0 < mu p) (h : 0 < d.q p) (hu : d.q p < 1) :
    (d.phi p).rest (d.q p) 1 = (d.data p).phiCost := by
  rw [Series.one _ hu]
  simp only [phi,momentSeries,T,Data.phiCost,Data.r,Data.u,Data.q,Data.v,Data.E,data,
    d.slope_I p h]
  rw [← d.adjusted p hm]
  conv_lhs => rw [q,ratio]
  generalize he : (p:ℝ)/mu p = r
  have hv : mu p * r = (p:ℝ) := by rw [← he,mul_div_cancel₀ _ hm.ne']
  rw [mul_assoc (20:ℝ) (mu p) r,hv]
  ring

theorem den_exact (hm : 0 < mu p) (h : 0 < d.q p) (hu : d.q p < 1) :
    (d.den p).rest (d.q p) 2 = (d.data p).fCost := by
  rw [Series.two _ hu]
  simp only [den,momentSeries,T,Data.fCost,Data.r,Data.u,Data.q,Data.v,Data.E,data]
  rw [← d.adjusted p hm]
  have he : d.slope p * d.q p = 20*(p:ℝ)*(d.Ie + mu p*d.I₀)/(1-mu p^2) :=
    div_mul_cancel₀ _ h.ne'
  rw [show ∀ a b : ℝ, a*(20*(d.slope p*b))*d.q p =
      a*(20*(d.slope p*d.q p*b)) from fun _ _ => by ring,he,q,ratio]
  generalize hr : (p:ℝ)/mu p = r
  have hv : mu p * r = (p:ℝ) := by rw [← hr,mul_div_cancel₀ _ hm.ne']
  rw [mul_assoc (20:ℝ) (mu p) r,hv]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Figures

end Cut

end C710.NoBLE.Directed.Spatial
