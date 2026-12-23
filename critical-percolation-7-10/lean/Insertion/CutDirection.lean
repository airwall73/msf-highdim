module

public import Insertion.CutCharge

@[expose] public section


/-! M21, lines 1577–1584. Origin and directed moments across one inverse block. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {p : unitInterval} {f : K} {v w : Family} {a b m t u : ℝ}

theorem pushed_major (hw : ∀ i x, |(w i).fn x| ≤ f.fn x) (i : Dir) (x : Point) :
    |(K.push i (tensor w v)).fn x| ≤ ((K.push i f).prod (allDir v)).fn x := by
  apply (major (v:=v) hw (x-edge i)).trans_eq
  change (∑' y, f.fn y * (allDir v).fn (x-edge i-y)) =
    ∑' y, f.fn (y-edge i) * (allDir v).fn (x-y)
  rw [← (Equiv.subRight (edge i)).tsum_eq]
  refine tsum_congr fun y => ?_
  change f.fn (y-edge i) * (allDir v).fn (x-edge i-(y-edge i)) = _
  rw [sub_sub_sub_cancel_right]

structure Both (v : Family) (m t u : ℝ) : Prop where
  here : ∀ i, Charge (v i) m t
  moved : ∀ i, Charge (K.push (rev i) (v i)) m u

theorem Both.inv (hv : Both v m t u) (hp : p < pc nnSteps) (i : Dir) :
    Charge (inverse p v i) (m/(1-mu p)) ((u + mu p*t)/(1-mu p^2)) := by
  obtain ⟨hl,hu⟩ := mu_range hp
  have hd : 0 < 1 - mu p^2 := by nlinarith
  have h := ((hv.moved i).diff ((hv.here (rev i)).smul hl)).smul (inv_pos.mpr hd).le
  have he : (1 - mu p^2)⁻¹ * (m + mu p*m) = m/(1-mu p) := by
    have hu' := sub_pos.mpr hu
    field_simp
    ring
  rw [he,← div_eq_inv_mul (u + mu p*t)] at h
  exact h

theorem delta_charge : Charge (K.delta 1) 1 0 := by
  refine ⟨by simp [K.size_delta],fun s => ?_⟩
  simp [K.delta,atom,apply_ite abs,ite_mul,euclidean]

theorem source_charge : Both sourceVector 1 0 1 := by
  refine ⟨fun _ => delta_charge,fun i => ⟨by simp [sourceVector,K.size_push,K.size_delta],?_⟩⟩
  intro s
  have he : euclidean (edge (rev i))^2 = 1 := by
    simp [edge,euclidean,Pi.single_apply,ite_pow]
  simp only [sourceVector,K.push,K.delta,atom,sub_eq_zero,apply_ite abs,ite_mul,
    abs_zero,abs_one,zero_mul,one_mul,sum_ite_eq',he]
  split <;> norm_num

theorem transfer_charge {r : Family} {M T U : ℝ} {d : Dir → Family}
    (hr : Both r M T U) (hb : ∀ i j x, |(d i j).fn x| ≤ (r i).fn x)
    (hv : ∀ i, Charge (v i) a b) (he : Symmetric (allDir v)) :
    Both (fun i => K.scale (-1) (tensor (d i) v)) (M*(20*a)) (T*(20*a)+M*(20*b))
      (U*(20*a)+M*(20*b)) := by
  constructor
  · intro i
    apply ((hr.here i).prod (all_size hv) he).mono
    intro x
    simp only [K.scale,abs_mul,abs_neg,abs_one,one_mul]
    exact (major (hb i) _).trans (le_abs_self _)
  intro i
  apply ((hr.moved i).prod (all_size hv) he).mono
  intro x
  change |-1 * (K.push (rev i) (tensor (d i) v)).fn x| ≤ _
  rw [abs_mul,abs_neg,abs_one,one_mul]
  exact (pushed_major (hb i) _ _).trans (le_abs_self _)

end Cut

end C710.NoBLE.Directed.Spatial
