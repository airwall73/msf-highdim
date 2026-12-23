module

public import Insertion.BoundBranch

@[expose] public section


/-! M14–M19, lines 1558–1575. Uniform finite estimates for a
batch of initial sources suffice, by summability in the visit site. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open Filter Topology
open scoped Classical

theorem batch_transition (h : Zone p j) {q : Node} (ho : q.old = ∅) (a : Point)
    (A S : Finset Point) (H : Dir → Point → Point → ℝ) (hn : ∀ i u b, 0 ≤ H i u b)
    (G : Point → Point → ℝ) (gn : ∀ u z, 0 ≤ G u z)
    (hg : ∀ u z, (p:ℝ)*∑ i, arrive p A H q.block u z i ≤ G u z)
    {C : ℝ} (hc : ∀ Z : Finset Point,
      ∑ u ∈ S, ∑ z ∈ Z, pointPrice (visitLine p q a u) q.origin z * G u z ≤ C) :
    ∑ i, ∑ u ∈ S, ∑ b ∈ A, upperLink p q a i u b * H i u b ≤ C := by
  let f := fun u z => pointPrice (visitLine p q a u) q.origin z * G u z
  have hf (u z) : 0 ≤ f u z := mul_nonneg (price_nn h _ _ _ _) (gn _ _)
  have hs (u : Point) (hu : u ∈ S) : Summable (f u) := by
    apply summable_of_sum_le (hf u) (c:=C)
    intro Z
    exact (single_le_sum (f:=fun v => ∑ z ∈ Z, f v z)
      (fun v _ => sum_nonneg fun z _ => hf v z) hu).trans (hc Z)
  rw [sum_comm]
  apply le_trans (b:=∑ u ∈ S, ∑' z, f u z)
  · exact sum_le_sum fun u hu => first_transition h ho a u A H (fun i b => hn i u b) (G u) (hg u)
      (fun Z => (hs u hu).sum_le_tsum Z (fun z _ => hf u z))
  exact le_of_tendsto' (tendsto_finsetSum S fun u hu => (hs u hu).hasSum) hc

theorem fee_nn (u z : Point) : 0 ≤ fee u z := by
  rw [fee]
  split <;> norm_num [sameFee,otherFee]

theorem nonTip_sum (h : Zone p j) (A : Finset Point) :
    ∑ u ∈ A, nonTip p u ≤ 9/1000 := by
  have hs : 0 ∉ (A.erase east).map (Equiv.subRight east).toEmbedding := by
    intro ht
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp ht
    exact (mem_erase.mp hx).1 (sub_eq_zero.mp he)
  have hu := (double_mass h hs).trans (global_prices j).1
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply] at hu
  have he : ∑ u ∈ A, nonTip p u = ∑ u ∈ A.erase east, nonTip p u := by
    by_cases ht : east ∈ A
    · rw [← sum_erase_add _ _ ht]
      simp [nonTip]
    rw [erase_eq_of_notMem ht]
  rw [he,sum_congr rfl (g:=fun u => X p root (u-east)) (fun u hu =>
    show nonTip p u = _ from ite_eq_right (mem_erase.mp hu).1)]
  exact hu

theorem closed_max (j : Fin 6) : closedPrice j ≤ 81/1000 := by
  fin_cases j <;> norm_num [closedPrice,tripleRise,d,L,alpha,Numeric.endpoint,pTwo,width]

theorem interior_sum (h : Zone p j) (A Z : Finset Point) :
    ∑ u ∈ A, ∑ z ∈ Z, interior p u z ≤ 9/100 + 81/1000 := by
  have ht := (loop_bound h A Z east).trans (closed_max j)
  have he (u z : Point) :
      interior p u z ≤ (if u = east then puncture p (z-east)^2 else 0) + loopPrice p east u z := by
    rw [interior]
    split
    · exact le_add_of_nonneg_right (loop_nn _ _ _ _)
    rw [zero_add]
  apply (sum_le_sum fun u _ => sum_le_sum fun z _ => he u z).trans
  simp only [sum_add_distrib]
  apply add_le_add _ ht
  rw [sum_comm]
  exact (sum_le_sum fun z _ => atom_total A east (sq_nonneg (puncture p (z-east)))).trans
    (open_square h Z east)

end C710.NoBLE.Directed.Spatial.Cut.Strip
