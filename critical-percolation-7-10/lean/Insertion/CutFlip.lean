module

public import Insertion.CutDenZero

@[expose] public section


/-! M23L (1584). Keep track of which sign survives the two inverse blocks. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem translated {m r : ℝ} {f : K} (hf : Charge f m r) (hn : ∀ x, 0 ≤ f.fn x)
    (s : Finset Point) :
    ∑ x ∈ s, (∑ k, f.fn (x-edge (rev k))) * euclidean x^2 ≤ 20*(r+m) := by
  let D (i) := s.map (Equiv.subRight (edge (rev i))).toEmbedding
  let T := univ.biUnion D
  apply le_trans _ (charge_disp hf T)
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have hd : D i ⊆ T := fun x hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hd
    (fun x _ _ => mul_nonneg (hn x) (show 0 ≤ displaced i x from sq_nonneg _)))
  unfold D
  rw [sum_map]
  simp [displaced]

theorem plain {m r : ℝ} {f : K} (hf : Charge f m r) (s : Finset Point) :
    ∑ x ∈ s, f.fn x * euclidean x^2 ≤ r :=
  (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (le_abs_self (f.fn x)) (sq_nonneg _))).trans (hf.trace s)

variable (t : FiveTests hp j) (z : Bounds p (actual hp) (3/500))

def oneBound (t : FiveTests hp j) (i : Dir) (x : Point) :=
  (∑ k, (K.push (rev i) (dirPart t true i)).fn (x-edge (rev k))) +
  mu p * (20 * (K.push (rev i) (dirPart t false i)).fn x) +
  mu p * (∑ k, (dirPart t false (rev i)).fn (x-edge (rev k))) +
  mu p ^ 2 * (20 * (dirPart t true (rev i)).fn x)

def oneCap (a b : Figures) (u : ℝ) :=
  20*(a.Ie+a.I) + u*(20*b.Ie) + u*(20*(b.I₀+b.I)) + u^2*(20*a.I₀)

theorem one_trace (i : Dir) (s : Finset Point) :
    ∑ x ∈ s, oneBound t i x * euclidean x^2 ≤
      oneCap (sideCost j true) (sideCost j false) (mu p) := by
  have hm := (mu_range hp).1
  have ha := translated ((dir_charge t true).moved i) (fun x => component_nn _ _ _) s
  have hb := plain ((dir_charge t false).moved i) s
  have hc := translated ((dir_charge t false).here (rev i)) (fun x => component_nn _ _ _) s
  have hd := plain ((dir_charge t true).here (rev i)) s
  simp only [oneBound,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  exact add_le_add (add_le_add (add_le_add ha (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by norm_num)) hm)) (mul_le_mul_of_nonneg_left hc hm))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by norm_num)) (sq_nonneg _))

set_option maxHeartbeats 750000 in
theorem one_point (i : Dir) (x : Point) :
    -(iter p z.full sourceVector 1 i).fn x ≤
      (1-mu p^2)⁻¹*((1-mu p^2)⁻¹*((p:ℝ)*oneBound t i x)) := by
  have hm := (mu_range hp).1
  have hv := (vpos hp).le
  let A := dirPart t true
  let B := dirPart t false
  have he : oneBound t i x = ∑ k,
      ((A i).fn (x-edge (rev i)-edge (rev k)) + mu p*(B i).fn (x-edge (rev i)) +
       mu p*(B (rev i)).fn (x-edge (rev k)) + mu p^2*(A (rev i)).fn x) := by
    simp only [oneBound,A,B,K.push,sum_add_distrib,← mul_sum,sum_const,card_univ,
      show Fintype.card Dir = 20 by decide,nsmul_eq_mul,Nat.cast_ofNat]
    simp_rw [sub_right_comm x (edge (rev i))]
  rw [he]
  simp only [iter,Function.iterate_one,step,inverse,K.scale,K.sub,K.push]
  change -(_ * (-1 * (tensor _ (inverse p sourceVector)).fn _ - _ *
    (-1 * (tensor _ (inverse p sourceVector)).fn _))) ≤ _
  simp only [tensor,K.collect,point_inverse,mul_sum,← sum_sub_distrib,← sum_neg_distrib]
  refine sum_le_sum fun k _ => ?_
  have h₁ := (pi_sides z t i k (x-edge (rev i)-edge (rev k))).1
  have h₂ := mul_le_mul_of_nonneg_left (pi_sides z t i k (x-edge (rev i))).2 hm
  have h₃ := mul_le_mul_of_nonneg_left (pi_sides z t (rev i) k (x-edge (rev k))).2 hm
  have h₄ := mul_le_mul_of_nonneg_left (pi_sides z t (rev i) k x).1 (sq_nonneg (mu p))
  unfold A B
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)) hv) hv]


end C710.NoBLE.Directed.Spatial.Cut
