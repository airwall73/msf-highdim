module

public import Insertion.CutFlip
public import Insertion.CutPhiZero

@[expose] public section


/-! M23L (1584). Order-one signed and absolute denominator moments. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def mainOne (j : Fin 6) (p : unitInterval) :=
  let d := figures j
  let z := (1-mu p^2)⁻¹
  let m := d.value p 1 (1/(1-mu p))
  let r := d.trace p 1 (1/(1-mu p)) ((1+mu p*0)/(1-mu p^2))
  mu p * (20 * (z*(z*((p:ℝ)*oneCap (sideCost j true) (sideCost j false) (mu p))))) +
    ((p:ℝ)*d.X'*(20*m)+(p:ℝ)*d.X*(20*r))

variable (t : FiveTests hp j) (z : Bounds p (actual hp) (3/500))

theorem den_one (x : Point) :
    correction (V z) (linear p) 1 x = -(output p z.full 1 sourceVector).fn x := by
  simp [correction,V,denominator,K.delta,K.sub,atom]

include t in
theorem den_one_abs (h : Window p) (s : Finset Point) :
    ∑ x ∈ s, |correction (V z) (linear p) 1 x| * euclidean x^2 ≤
      ((figures j).den p).term ((figures j).q p) 1 := by
  simp only [den_one,abs_neg]
  exact ((t.axis.diagrams.controls z h.range).den 1).trace s

include t in
theorem den_one_signed (h : Window p) (s : Finset Point) :
    ∑ x ∈ s, correction (V z) (linear p) 1 x * euclidean x^2 ≤ mainOne j p := by
  let v := iter p z.full sourceVector 1
  have hm := (h.mu hp).1
  have hv := (vpos hp).le
  have hc := t.axis.diagrams.controls z h.range
  have hi := hc.iterated hp (fun g => g.rotates_full z) (v:=sourceVector)
    (fun g _ => g.fixed 1) source_charge 1
  have hh := psi_tensor t z hm hi (iter_symm (fun g => g.rotates_full z)
    (v:=sourceVector) (fun g _ => g.fixed 1) p 1)
  have H (i : Dir) : ∑ x ∈ s, -(v i).fn x * euclidean x^2 ≤
      (1-mu p^2)⁻¹*((1-mu p^2)⁻¹*((p:ℝ)*oneCap (sideCost j true) (sideCost j false) (mu p))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (one_trace t i s) p.property.1) hv) hv)
    simp only [mul_sum,← mul_assoc]
    exact sum_le_sum fun x _ => by
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (one_point t z i x)
        (sq_nonneg (euclidean x))
  have hs := sum_le_sum (s:=univ) fun i _ => H i
  rw [sum_const,card_univ,show Fintype.card Dir = 20 by decide,nsmul_eq_mul,
    Nat.cast_ofNat,sum_comm] at hs
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hs hm.le) (hh.trace s))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change _ ≤ mu p * ∑ i, -(v i).fn x * euclidean x^2 +
    |(tensor (psiP z) v).fn x| * euclidean x^2
  rw [den_one,← sum_mul,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change -(tensor (lead p z.full) v).fn x ≤ _
  rw [lead_split,neg_add,← mul_neg,sum_neg_distrib]
  exact add_le_add le_rfl (neg_le_abs _)


end C710.NoBLE.Directed.Spatial.Cut
