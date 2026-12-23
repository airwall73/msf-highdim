module

public import Insertion.BoundCube

@[expose] public section


/-! M14–M19 (1558–1575). Finite translated sum bounds, uniform
in the truncation sets. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal

theorem reduce_one (p : unitInterval) : reduced p 1 = puncture p := by
  ext x
  simp [reduced,Spread.pow_one,U,ENNReal.toReal_ofReal (puncture_nn _ _)]

theorem fold_open (hp : p < pc nnSteps) (n : ℕ) (s : Finset Point) (a b : Point) :
    ∑ x ∈ s, puncture p (x-a) * reduced p n (b-x) ≤ reduced p (n+1) (b-a) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (reduced_nn _ _ _),
    ← show convPow (U p) (n+1) (b-a) = ENNReal.ofReal (reduced p (n+1) (b-a)) from
      congrFun (reduced_eq hp _) _,convPow,conv_comm,conv,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _))]
  apply le_trans _ (ENNReal.sum_le_tsum (s.map (Equiv.subRight a).toEmbedding))
  rw [sum_map]
  refine sum_le_sum fun x _ => ?_
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,U,reduced_eq hp,
    ENNReal.ofReal_mul (puncture_nn _ _),show b-a-(x-a)=b-x by abel,le_refl]

theorem fold_full (hp : p < pc nnSteps) (n : ℕ) (s : Finset Point) (a b : Point) :
    ∑ x ∈ s, T p (x-a) * reduced p n (b-x) ≤ reduced p n (b-a) + reduced p (n+1) (b-a) := by
  simp only [K_delta,add_mul,sum_add_distrib]
  apply add_le_add _ (fold_open hp _ _ _ _)
  by_cases ha : a ∈ s
  · rw [sum_eq_single_of_mem a ha (fun x _ hx => by simp [atom,sub_eq_zero,hx])]
    simp [atom]
  rw [sum_eq_zero fun x hx => by simp [atom,sub_eq_zero,show x ≠ a from fun e => ha (e ▸ hx)]]
  exact reduced_nn _ _ _

theorem open_two (hp : p < pc nnSteps) (s : Finset Point) (a b : Point) :
    ∑ x ∈ s, puncture p (x-a) * puncture p (b-x) ≤ reduced p 2 (b-a) := by
  simpa only [reduce_one] using fold_open hp 1 s a b

theorem open_square (h : Zone p j) (s : Finset Point) (a : Point) :
    ∑ x ∈ s, puncture p (x-a)^2 ≤ 9/100 := by
  have ht := open_two h.sub s a a
  simp only [sub_self,show ∀ x, puncture p (a-x) = puncture p (x-a) from
    fun x => by rw [← neg_sub,puncture_neg],← sq] at ht
  exact ht.trans (bubble_zero h)

def loopPrice (p : unitInterval) (a u z : Point) :=
  puncture p (z-a) * puncture p (u-z) * puncture p (u-a)

theorem loop_nn (p : unitInterval) (a u z : Point) : 0 ≤ loopPrice p a u z :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)) (puncture_nn _ _)

theorem loop_bound (h : Zone p j) (s t : Finset Point) (a : Point) :
    ∑ u ∈ s, ∑ z ∈ t, loopPrice p a u z ≤ closedPrice j := by
  have ht := fold_open h.sub 2 s a a
  rw [sub_self] at ht
  have he (u : Point) : reduced p 2 (a-u) = reduced p 2 (u-a) := by
    suffices hv : ∀ x, reduced p 2 (-x) = reduced p 2 x by rw [← neg_sub,hv]
    intro x
    have hi := Prefixes.invariant_power (AddEquiv.neg Point) (F:=U p)
      (fun y => by simp [U,puncture_neg]) 2 x
    exact congrArg ENNReal.toReal hi
  apply le_trans _ (ht.trans (cube_origin h))
  refine sum_le_sum fun u _ => ?_
  rw [he,mul_comm]
  simp only [loopPrice,← sum_mul]
  exact mul_le_mul_of_nonneg_right (open_two h.sub t a u) (puncture_nn _ _)

theorem double_mass (h : Zone p j) {s : Finset Point} (hs : 0 ∉ s) :
    ∑ x ∈ s, X p root x ≤ Finite.lowZero j 0 := by
  have he (x : Point) : X p root x = (law p).real (doubleEvent x) := by
    apply congrArg ((law p).real)
    ext w
    change Early (w \ ∅) {0} 0 x ↔ _
    rw [Set.sdiff_empty,Flow.double_iff]
  simp_rw [he]
  exact (h.zero s hs).1

theorem full_mass (h : Zone p j) (s : Finset Point) (a : Point) :
    ∑ x ∈ s, X p root (x-a) ≤ 1+Finite.lowZero j 0 := by
  have ht := double_mass h (notMem_erase 0 (s.map (Equiv.subRight a).toEmbedding))
  have hv : X p root 0 ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have he : (∑ x ∈ s.map (Equiv.subRight a).toEmbedding, X p root x) ≤ 1+Finite.lowZero j 0 := by
    by_cases hh : 0 ∈ s.map (Equiv.subRight a).toEmbedding
    · rw [← sum_erase_add _ _ hh,add_comm]
      exact add_le_add hv ht
    rw [erase_eq_of_notMem hh] at ht
    exact ht.trans (le_add_of_nonneg_left zero_le_one)
  simpa only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply] using he

end C710.NoBLE.Directed.Spatial.Cut.Strip
