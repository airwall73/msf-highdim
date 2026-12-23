module

public import Insertion.CutFactors

@[expose] public section


/-! M22 and M23L, lines 1577–1584. The constant and both leading
numerator costs, with the direct-edge atom clipped before summation. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Plaquette
variable (t : FiveTests hp j) (z : Bounds p (actual hp) (3/500))

def portion (z : Bounds p (actual hp) (3/500)) (i : Dir) :=
  K.scale (1-mu p^2)⁻¹ ((K.push (rev i) ((z.full.directed i).sub (K.push i (K.delta (reserved p))))).sub
    (K.scale (mu p) (z.full.directed (rev i))))

def mainRad (j : Fin 6) (p : unitInterval) :=
  let d := figures j
  d.X - 676/10^5 + (mu p * (20*((1-mu p^2)⁻¹ *
    (d.I-392/10^5+Finite.lowZero j 3 + mu p*d.I))) + (p:ℝ)*d.X*(20*(d.I/(1-mu p))))

def mainPhi (j : Fin 6) (p : unitInterval) :=
  (figures j).X' - 676/10^5 + ((figures j).phi p).c

include t in
theorem portion_le (i : Dir) :
    (portion z i).size ≤ (1-mu p^2)⁻¹ * ((figures j).I-392/10^5+
      Finite.lowZero j 3+mu p*(figures j).I) := by
  rw [portion,K.size_scale,abs_of_pos (vpos hp)]
  apply mul_le_mul_of_nonneg_left _ (vpos hp).le
  apply (K.triangle_sub _ _).trans
  rw [K.size_push,K.size_scale,abs_of_nonneg (mu_range hp).1]
  exact add_le_add (reserve_size t z i) (mul_le_mul_of_nonneg_left
    ((t.axis.diagrams.directed z).here (rev i)).size (mu_range hp).1)

theorem atom_part (x : Point) (i : Dir) :
    (inverse p z.full.directed i).fn x = (portion z i).fn x +
      (1-mu p^2)⁻¹ * atom (reserved p) x := by
  simp only [portion,inverse,K.sub,K.scale,K.push,K.delta,opposite,sub_neg_eq_add,add_sub_cancel_right]
  ring

theorem centered_eq (x : Point) :
    center (U z) (central p) 0 x = z.full.xi.fn x - (mu p * (∑ i, (portion z i).fn x) +
      (tensor (psiP z) (inverse p z.full.directed)).fn x) := by
  simp only [center,U,numerator,ite_true,K.add,K.sub,K.delta,output,Function.iterate_zero_apply,
    lead_split,atom_part,sum_add_distrib,sum_const,card_univ,show Fintype.card Dir = 20 by decide,
    nsmul_eq_mul,central,linear]
  unfold atom
  push_cast
  split <;> ring

include t in
theorem center_price (h : Window p) (s : Finset Point) :
    ∑ x ∈ s, |center (U z) (central p) 0 x| ≤ mainRad j p := by
  let v := inverse p z.full.directed
  have hn := (h.mu hp).1
  have hs := psi_tensor t z hn ((t.axis.diagrams.directed z).inv hp)
    (all_symmetric fun g => (g.rotates_full z).directed.inverse p)
  let F := z.full.xi.sub ((K.scale (mu p) (K.collect univ (portion z))).add (tensor (psiP z) v))
  have he (x) : center (U z) (central p) 0 x = F.fn x := centered_eq z x
  simp_rw [he]
  apply (F.sum.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans
  apply (K.triangle_sub _ _).trans
  apply add_le_add (xi_charge t z h).size
  apply (K.triangle _ _).trans
  apply add_le_add _ hs.size
  rw [K.size_scale,abs_of_pos hn]
  apply mul_le_mul_of_nonneg_left _ hn.le
  exact (K.size_collect _ _).trans ((sum_le_sum (s:=univ) fun i _ => portion_le t z i).trans_eq
    (by rw [sum_const,card_univ,show Fintype.card Dir = 20 by decide,nsmul_eq_mul]; norm_num))

include t in
theorem phi_price (h : Window p) (s : Finset Point) :
    ∑ x ∈ s, |U z 0 x| * euclidean x^2 ≤ mainPhi j p := by
  have ht := (t.axis.diagrams.controls z h.range).phi 0
  simp only [Series.term,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one] at ht
  have hh := ((delta_charge.plus (xi_charge t z h)).diff ht).trace s
  rw [zero_add] at hh
  exact hh

end C710.NoBLE.Directed.Spatial.Cut
