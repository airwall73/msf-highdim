module

public import Insertion.MeanCut

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Move the reference point of the second
moment before summing the attachment, using either endpoint. -/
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

def massAtEnd (p : unitInterval) (A S : Finset Point) (n : ℕ) : Feed := fun i r a =>
  ∑ y ∈ S, output p A n y i r a * 1

def energy (p : unitInterval) (A S : Finset Point) (n : ℕ) (z : Point) : Feed := fun i r a =>
  (∑ y ∈ S, output p A n y i r a * R (y-z)) / ((n:ℝ)+1)

def moved (p : unitInterval) (A S : Finset Point) (n : ℕ) (z : Point) : Feed := fun i r a =>
  (∑ y ∈ S, output p A n y i r a * R (y-z)) / ((n:ℝ)+2)

theorem massAtEnd_nn (h : Zone p j) (A S : Finset Point) (n : ℕ) :
    0 ≤ massAtEnd p A S n :=
  fun i r a => sum_nonneg fun y _ => mul_nonneg (output_nn h A n y i r a) zero_le_one

theorem energy_nn (h : Zone p j) (A S : Finset Point) (n : ℕ) (z : Point) :
    0 ≤ energy p A S n z :=
  fun i r a => div_nonneg (sum_nonneg fun y _ =>
    mul_nonneg (output_nn h A n _ i r a) (R_nn _)) (by positivity)

theorem moved_nn (h : Zone p j) (A S : Finset Point) (n : ℕ) (z : Point) :
    0 ≤ moved p A S n z :=
  fun i r a => div_nonneg (sum_nonneg fun y _ =>
    mul_nonneg (output_nn h A n _ i r a) (R_nn _)) (by positivity)

theorem move_energy (h : Zone p j) (A S : Finset Point) (n : ℕ) (a b : Point) (i : Dir)
    (u z : Point) : moved p A S n a i u z ≤
      energy p A S n b i u z + R (b-a)*massAtEnd p A S n i u z := by
  simp only [moved,energy,massAtEnd,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hn := output_nn h A n y i u z
  have ht := mul_le_mul_of_nonneg_left (bend ((n:ℝ)+1) y b a) hn
  field_simp
  linarith only [ht]

theorem energy_step (p : unitInterval) (A S : Finset Point) (n : ℕ) (a : Point) :
    energy p A S (n+1) a = nextFeed p A (moved p A S n a) := by
  funext i u b
  change (∑ y ∈ S, transfer A (body p i u b) (output p A n y) * R (y-a)) /
    (((n+1:ℕ):ℝ)+1) = transfer A (body p i u b) (moved p A S n a)
  rw [transfer_sum]
  simp only [transfer,sum_div,mul_div_assoc,moved,Nat.cast_succ,add_assoc,one_add_one_eq_two]

def visit (p : unitInterval) (A : Finset Point) (H : Feed) (B : Config) (u z : Point) :=
  (p:ℝ) * ∑ i, arrive p A H B u z i

theorem visit_nn {H : Feed} (hn : 0 ≤ H) (p : unitInterval) (A : Finset Point) (B : Config)
    (u z : Point) : 0 ≤ visit p A H B u z :=
  mul_nonneg p.property.1 (sum_nonneg fun _ _ => arrive_pos hn _ _ _ _ _ _)

theorem move_visit (h : Zone p j) (A S : Finset Point) (n : ℕ) (a b : Point) (B : Config)
    (u z : Point) : visit p A (moved p A S n a) B u z ≤
      visit p A (energy p A S n b) B u z + R (b-a)*visit p A (massAtEnd p A S n) B u z := by
  simp only [visit,leg_unfold,mul_left_comm (R _) (p:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ p.property.1
  simp only [mul_sum,← sum_add_distrib,mul_left_comm (R _) (restricted _ _ _ _),← mul_add]
  exact sum_le_sum fun i _ => sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (move_energy h A S n a b i u r) (res_nn _ _ _ _)

theorem move_previous (h : Zone p j) (A S : Finset Point) (n : ℕ) (a b u z : Point) :
    previous p A (moved p A S n a) u z ≤
      previous p A (energy p A S n b) u z + R (b-a)*previous p A (massAtEnd p A S n) u z := by
  simp only [previous,mul_left_comm (R _) (p:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ p.property.1
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun r _ => ?_
  split
  · exact move_energy h A S n a b i u r
  simp

end C710.NoBLE.Directed.Spatial.Cut.Strip
