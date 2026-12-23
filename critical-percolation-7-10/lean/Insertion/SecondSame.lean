module

public import Insertion.SecondLeg

@[expose] public section


/-! M17–M19, 1571–1575. For an arrival at the new source,
retain both deletions on the first row. In the quadratic row
the opposite endpoint has at least twenty two-step returns. -/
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

def zMax : ℝ := 1064/1000
def pairClean (j : Fin 6) := tripleOff j - 293/100000
def diagonal (p : unitInterval) (A : Finset Point) (F : Feed) (s : ℝ) :=
  ∀ B u i, (p:ℝ)*arrive p A F B u u i ≤ s/20

theorem diagonal_zero (h : Zone p j) (hw : pinned p j) (A : Finset Point) :
    diagonal p A (limb p 0) (coreMass j) := by
  intro B u i
  apply le_trans _ (pinned_pair h hw i u A)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) p.property.1
  have hn := mul_nonneg (res_nn p (touch {next i u}) u b) (res_nn p (touch {u}) (next i u) b)
  split
  · exact hn
  rw [limb,ite_eq_left (rfl : (0:ℕ) = 0)]
  split
  · rw [mul_zero]; exact hn
  exact mul_le_mul_of_nonneg_right (measureReal_mono fun _ hg => extend
    (Set.sdiff_subset_sdiff Set.Subset.rfl Set.subset_union_right) hg) (res_nn _ _ _ _)

theorem arrive_pos {F : Feed} (hn : 0 ≤ F) (p : unitInterval)
    (A : Finset Point) (B : Config) (u z : Point) (i : Dir) : 0 ≤ arrive p A F B u z i := by
  refine sum_nonneg fun b _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (res_nn _ _ _ _) (hn _ _ _)

theorem diagonal_test (h : Zone p j) (A : Finset Point) {n : ℕ} (hn : n ≠ 0) {b : ℝ}
    (hb : ∀ i, reduced p (n+1) (edge i) ≤ b + puncture p (edge i) * reduced p n 0) :
    diagonal p A (limb p n) (zMax*b) := by
  intro B u i
  have ht := le_of_add_le_add_right ((limb_same h A B u i hn).trans (hb (rev i)))
  exact (mul_le_mul h.rate ht (arrive_pos (limb_nn _ _) _ _ _ _ _ _) (by norm_num)).trans_eq
    (by unfold zMax; ring)

theorem diagonal_one (h : Zone p j) (A : Finset Point) :
    diagonal p A (limb p 1) (zMax*neighborPair j) :=
  diagonal_test h A (by decide) fun i => (paired_neighbor h i).trans
    (le_add_of_nonneg_right (mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)))

theorem diagonal_two (h : Zone p j) (A : Finset Point) :
    diagonal p A (limb p 2) (zMax*pairClean j) := by
  apply diagonal_test h A (by decide)
  intro i
  have he := mul_le_mul (puncture_edge_low h i) (open_zero_low h)
    (by norm_num [pTwo]) (puncture_nn p _)
  unfold pairClean
  have hv : 293/100000 ≤ pTwo*(20*pTwo^2) := by norm_num [pTwo]
  linarith only [he,hv,cube_tight h (Plaquette.ne_zero i)]

theorem diagonal_three (h : Zone p j) (A : Finset Point) :
    diagonal p A (limb p 3) (zMax*(37/100)) :=
  diagonal_test h A (by decide) fun i => (fourth_edge h i).trans
    (le_add_of_nonneg_right (mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)))

end C710.NoBLE.Directed.Spatial.Cut.Strip
