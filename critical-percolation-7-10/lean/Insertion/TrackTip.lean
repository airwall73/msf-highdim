module

public import Insertion.TrackArch

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Reflect the two open arms when charging the split contribution from the opposite end. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}

def forkBoundary (p : unitInterval) (j : Fin 6) (q : Point) :=
  3*(sidesCost p q * (fullCap j+3/100) + fullCap j * closedPrice j)

theorem reflect_arch (p : unitInterval) (Y : Finset Point) (c g : Point) :
    arch p Y c g = arch p (Y.map (Equiv.subLeft g).toEmbedding) (-c-g) g := by
  rw [arch,arch,sum_map]
  refine sum_congr rfl fun w _ => ?_
  rw [Equiv.coe_toEmbedding,Equiv.subLeft_apply,legs_flip,show -c-g+(g-w)=-(c+w) by abel,R_neg]

theorem arch_boundary (h : Zone p j) (Y G A : Finset Point) (c q : Point)
    (hc : c = 0 ∨ R (c+q) ≤ 1) :
    ∑ g ∈ G, ∑ l ∈ A, sides p q g l * arch p Y (c+l) g ≤ forkBoundary p j q := by
  rcases hc with he|he
  · subst c
    apply le_trans _ (tip_sum h G A q)
    exact sum_le_sum fun g _ => sum_le_sum fun l _ => by
      simpa only [zero_add,add_zero] using tip_price h Y q g l 0 (by simp [R_zero])
  let D := G.biUnion fun g => A.map (Equiv.subLeft (q-g)).toEmbedding
  apply le_trans _ (tip_sum h G D q)
  refine sum_le_sum fun g hg => ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=tipCost p j q g)
    (subset_biUnion_of_mem (fun g => A.map (Equiv.subLeft (q-g)).toEmbedding) hg) ?_)
  · rw [sum_map]
    refine sum_le_sum fun l _ => ?_
    rw [Equiv.coe_toEmbedding,Equiv.subLeft_apply,reflect_arch,
      show -(c+l)-g=q-g-l+ -(c+q) by abel,← sides_flip p q g l]
    exact tip_price h _ _ _ _ _ (by rwa [R_neg])
  intro l _ _
  have hn := sides_nn p q g l
  have hw := full_nn j
  have hz := R_nn l
  have hx := T_nn p l
  have hy := T_nn p (q-g-l)
  have ht := gap_nn p g
  unfold tipCost
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hn (add_nonneg hw (by norm_num)))
    (mul_nonneg (mul_nonneg (mul_nonneg hz hx) hy) ht))
theorem fork_finite_boundary (h : Zone p j) (q : Node) (z a : Point) (ha : a = z ∨ R (q.origin-a) ≤ 1) (A B Y : Finset Point) :
    ∑ b ∈ A, T p (b-z) * (∑ y ∈ Y, (∑ t ∈ B, forkTerm p (tagged q b) y b t) * R (y-a)) ≤
      forkBoundary p j (q.origin-z) := by
  let L := A.map (Equiv.subRight z).toEmbedding
  let G := differences B A
  let D := differences Y A
  let F := fun g l => sides p (q.origin-z) g l * arch p D (z-a+l) g
  have hn (g l) : 0 ≤ F g l := mul_nonneg (sides_nn _ _ _ _) (arch_nn _ _ _ _)
  have ht : ∑ g ∈ G, ∑ l ∈ L, F g l ≤ forkBoundary p j (q.origin-z) :=
    arch_boundary h D G L _ _ (by
      rw [show z-a+(q.origin-z) = q.origin-a by abel]
      exact ha.imp_left (fun he => sub_eq_zero.mpr he.symm))
  rw [sum_comm] at ht
  unfold L at ht
  rw [sum_map] at ht
  apply le_trans _ ht
  refine sum_le_sum fun b hb => ?_
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_difference B hb (fun g => hn g (b-z)) fun t => ?_
  simp only [F,arch,mul_sum,Equiv.coe_toEmbedding,Equiv.subRight_apply]
  refine sum_difference Y hb (fun w => mul_nonneg (sides_nn _ _ _ _)
    (mul_nonneg (legs_nn _ _ _) (R_nn _))) fun y => ?_
  rw [← mul_assoc,← mul_assoc,show z-a+(b-z)+(y-b)=y-a by abel]
  exact mul_le_mul_of_nonneg_right (arm_factors p q z b t y) (R_nn _)

theorem fork_boundary (h : Zone p j) (q : Node) (z a : Point) (ha : a = z ∨ R (q.origin-a) ≤ 1) (A Y : Finset Point) :
    ∑ b ∈ A, T p (b-z) * (∑ y ∈ Y, forkSum p (tagged q b) y b * R (y-a)) ≤
      forkBoundary p j (q.origin-z) := by
  have ht (b y : Point) : Tendsto (fun B : Finset Point =>
      (∑ t ∈ B, forkTerm p (tagged q b) y b t)*R (y-a)) atTop
      (𝓝 (forkSum p (tagged q b) y b*R (y-a))) :=
    (fork_sum h.sub (tagged q b) y b).hasSum.mul_const _
  apply le_of_tendsto' (tendsto_finsetSum A fun b _ =>
    (tendsto_finsetSum Y fun y _ => ht b y).const_mul (T p (b-z)))
  exact fun B => fork_finite_boundary h q z a ha A B Y

end C710.NoBLE.Directed.Spatial.Cut.Strip
