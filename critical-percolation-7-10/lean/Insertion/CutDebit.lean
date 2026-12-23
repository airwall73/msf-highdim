module

public import Insertion.CutFactors

@[expose] public section


/-! M23L, line 1584. Reindexing the shifted leading term on an
arbitrary finite set, with all square endpoints in the comparison. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

open Plaquette

def cost (full : Bool) (x : ℝ) := if full then |x| else x

theorem cost_add (b : Bool) (x y : ℝ) : cost b (x+y) ≤ cost b x + cost b y := by
  cases b
  · exact le_rfl
  exact abs_add_le _ _

theorem cost_mul (b : Bool) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : cost b (a*x) = a * cost b x := by
  cases b <;> simp [cost,abs_mul,abs_of_nonneg ha]

theorem cost_sum (b : Bool) (f : Dir → ℝ) : cost b (∑ i, f i) ≤ ∑ i, cost b (f i) := by
  cases b
  · exact le_rfl
  exact abs_sum_le_sum_abs _ _

theorem charge_disp {m t : ℝ} {f : K} (hc : Charge f m t) (s : Finset Point) :
    ∑ i, ∑ x ∈ s, f.fn x * displaced i x ≤ 20*(t+m) := by
  rw [sum_comm]
  have he := ((f.sum.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans hc.size)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (hc.trace s) he) (by norm_num : (0:ℝ) ≤ 20))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_sum,shift_sum]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans_eq (by ring)

theorem debit (hp : p < pc nnSteps) (h : Window p) :
    69/10^4 ≤ ∑ i, ∑ x ∈ shell, used hp i x * displaced i x := by
  rw [sum_comm]
  apply (rebate_le hp h).trans
  refine sum_le_sum fun x hx => ?_
  have hn : x ≠ 0 := by
    rcases mem_union.mp hx with he|he
    · obtain ⟨a,_,rfl⟩ := mem_image.mp he; exact ne_zero _
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he; exact corner_ne (orth ha)
  simp only [rebate,used,ite_eq_right hn,le_refl]

theorem shifted_price {m t : ℝ} {f : K} (hc : Charge f m t) (h : Window p)
    (g : Dir → Point → ℝ) (hne : ∀ i x, 0 ≤ g i x)
    (hle : ∀ i x, g i x + used hp i x ≤ (p:ℝ) * f.fn x) (s : Finset Point) :
    ∑ x ∈ s, (∑ i, g i (x-edge (rev i))) * euclidean x^2 ≤
      (p:ℝ)*(20*(t+m)) - 69/10^4 := by
  let D (i) := s.map (Equiv.subRight (edge (rev i))).toEmbedding
  let T := shell ∪ univ.biUnion D
  apply le_sub_iff_add_le.mpr
  apply le_trans (add_le_add le_rfl (debit hp h))
  apply le_trans _ (mul_le_mul_of_nonneg_left (charge_disp hc T) p.property.1)
  simp only [sum_mul]
  rw [sum_comm,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hd : D i ⊆ T := fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
  have ht : shell ⊆ T := subset_union_left
  have he : ∑ x ∈ s, g i (x-edge (rev i)) * euclidean x^2 = ∑ x ∈ D i, g i x * displaced i x := by
    unfold D; rw [sum_map]
    simp [displaced]
  rw [he]
  apply (add_le_add (sum_le_sum_of_subset_of_nonneg hd (fun x _ _ => mul_nonneg (hne _ _) (sq_nonneg _)))
    (sum_le_sum_of_subset_of_nonneg ht (fun x _ _ => mul_nonneg (show 0 ≤ used hp i x by
      unfold used; split; exact le_rfl; exact offset_nn _ _ _) (sq_nonneg _)))).trans
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun x _ => by
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle i x) (sq_nonneg _)

end C710.NoBLE.Directed.Spatial.Cut
