module

public import Insertion.RapidData

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). For the directed entrance give the unit shift one third of a step in the quadratic inequality. -/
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

namespace Rapid
open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c k l : ℝ}

def third (p : unitInterval) (A S : Finset Point) (n : ℕ) (z : Point) : Feed := fun i r a =>
  (∑ y ∈ S, output p A n y i r a * R (y-z)) / ((n:ℝ)+1+1/3)

theorem third_nn (h : Zone p j) (A S : Finset Point) (n : ℕ) (g : Point) :
    0 ≤ third p A S n g := fun _ _ _ => div_nonneg (sum_nonneg fun _ _ =>
      mul_nonneg (output_nn h A n _ _ _ _) (R_nn _)) (by positivity)

theorem pay (h : Zone p j) (A S : Finset Point) (n : ℕ) (a b : Point) (i : Dir)
    (u z : Point) : third p A S n a i u z ≤
      energy p A S n b i u z + R (b-a)*scaled 3 (massAtEnd p A S n) i u z := by
  simp only [third,scaled,energy,massAtEnd,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hn := output_nn h A n y i u z
  have ht := mul_le_mul_of_nonneg_left (bend (3*((n:ℝ)+1)) y b a) hn
  field_simp
  linarith only [ht]

theorem shifted (h : Zone p j) (A S : Finset Point) (n : ℕ) (a b : Point) (B : Config)
    (u z : Point) : visit p A (third p A S n a) B u z ≤
      visit p A (energy p A S n b) B u z + R (b-a)*visit p A (scaled 3 (massAtEnd p A S n)) B u z := by
  simp only [visit,leg_unfold,mul_left_comm (R _) (p:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ p.property.1
  simp only [mul_sum,← sum_add_distrib,mul_left_comm (R _) (restricted _ _ _ _),← mul_add]
  exact sum_le_sum fun i _ => sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (pay h A S n a b i u r) (res_nn _ _ _ _)

theorem side_quote (ht : Travel p A S n s d c) (h : Zone p j)
    (hm : Surface p A (scaled 3 (massAtEnd p A S n)) k l) :
    ∃ q : Quote p (max s d) k l, ∀ g, admission p A (third p A S n g) q g := by
  obtain ⟨q,hq⟩ := hm
  refine ⟨q.raiseFee (ht.sp.trans (le_max_left _ _)),fun g B u z => ?_⟩
  apply (shifted h A S n g z B u z).trans
  have he : perVisit s d u z ≤ max s d := by
    rw [perVisit]
    split
    · exact le_max_left _ _
    exact le_max_right _ _
  exact add_le_add ((ht.now B u z z (.inr rfl)).trans he)
    (mul_le_mul_of_nonneg_left (hq B u z) (R_nn _))

theorem side_strip (h : Zone p j) (A S : Finset Point) (n : ℕ) (i : Dir) :
    stripCharge p A (third p A S n east) i ≤
      stripCharge p A (energy p A S n 0) i + stripCharge p A (scaled 3 (massAtEnd p A S n)) i := by
  simp only [stripCharge,leg_unfold,← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ p.property.1
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (res_nn _ _ _ _)
  have ht := pay h A S n east 0 i 0 b
  rwa [zero_sub,R_neg,show R east = 1 from Plaquette.unit_sq _,one_mul] at ht

theorem direct (ht : Travel p A S n s d c) (h : Zone p j) (hw : pinned p j)
    (hz : 0 ∈ A) (hpv : atPivot p A S n s) (hm : SpreadCost p A (massAtEnd p A S n) k l)
    (hs : stripCharge p A (massAtEnd p A S n) (rev firstDir) ≤ k/20) :
    transfer A (directRow p) (third p A S n east) ≤
      deletedBill (max s d) (3*k) (3*l) + (s+3*k)/20 := by
  obtain ⟨q,hq⟩ := side_quote ht h (hm.scale (by norm_num : (0:ℝ) ≤ 3)).surface
  apply (q.directed h hw hz (third_nn h _ _ _ _) (hq _)).trans
  apply add_le_add le_rfl
  apply (side_strip h A S n (rev firstDir)).trans
  have h₁ := hpv ∅ 0 (rev firstDir)
  change stripCharge p A (energy p A S n 0) (rev firstDir) ≤ s/20 at h₁
  have he (i) : stripCharge p A (scaled 3 (massAtEnd p A S n)) i =
      3 * stripCharge p A (massAtEnd p A S n) i := by
    unfold scaled
    simp only [stripCharge,arrive_scale]
    ring
  rw [he]
  linarith only [hs,h₁]

end Rapid

end C710.NoBLE.Directed.Spatial.Cut.Strip
