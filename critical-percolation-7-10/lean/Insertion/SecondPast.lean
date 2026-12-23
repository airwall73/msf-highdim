module

public import Insertion.SecondRows
public import Insertion.SecondAdd

@[expose] public section


/-! M17–M19, 1571–1575. Price a mark carried from the last
deleted vertex without adding an incoming convolution. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

def past (p : unitInterval) (A : Finset Point) (H : Feed) (c : ℝ) :=
  ∀ u r, previous p A H u r ≤ c

theorem past_add {A : Finset Point} {F G : Feed} {s d : ℝ}
    (hf : past p A F s) (hg : past p A G d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    past p A (combineRows F G x y) (x*s+y*d) := by
  intro u r
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hf u r) hx)
    (mul_le_mul_of_nonneg_left (hg u r) hy))
  simp only [previous,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_of_eq (by unfold combineRows; split <;> ring)

theorem past_fee (h : Zone p j) (A : Finset Point) {H : Feed} (hn : 0 ≤ H) {n : ℕ} {c : ℝ}
    (hz : ∀ i u, H i u u = 0)
    (ht : ∀ i u b, b ≠ next i u → H i u b ≤ reduced p n (next i u-b))
    (ha : ∀ {x}, x ≠ 0 → adj (lineN p n) x ≤ 20*c) :
    past p A H (zMax*c) := by
  intro u r
  have h₀ (x : Point) : 0 ≤ lineN p n x := by
    rw [lineN]
    split
    · exact le_rfl
    exact reduced_nn _ _ _
  by_cases he : r = u
  · have hp : 0 ≤ 20*c :=
      (sum_nonneg fun i _ => h₀ (east-edge i)).trans (ha (Plaquette.ne_zero firstDir))
    have hz' : previous p A H u r = 0 := by
      unfold previous
      rw [sum_eq_zero fun i _ => sum_eq_zero fun b _ => ?_,mul_zero]
      split
      · rename_i hb
        rw [hb.1,he,hz]
      rfl
    unfold zMax
    linarith only [hz',hp]
  have hu (i : Dir) : (∑ b ∈ A, if b = r ∧ b ≠ next i u then H i u b else 0) ≤
      lineN p n (u-r-edge i) := by
    apply le_trans _ (atom_total A r (h₀ (u-r-edge i)))
    refine sum_le_sum fun b _ => ?_
    split
    · rename_i hb
      rw [ite_eq_left hb.1,← hb.1,show u-b-edge i = next i u-b by rw [next]; abel,lineN,
        ite_eq_right (sub_ne_zero.mpr hb.2.symm)]
      exact ht i u b hb.2
    split
    · exact h₀ _
    exact le_rfl
  have hq := (sum_le_sum (s:=univ) fun i _ => hu i).trans (ha (sub_ne_zero.mpr (Ne.symm he)))
  exact (mul_le_mul h.rate hq (sum_nonneg fun i _ => sum_nonneg fun b _ =>
    ite_nonneg (hn _ _ _) le_rfl) (by norm_num)).trans_eq (by unfold zMax; ring)

theorem past_zero (h : Zone p j) (A : Finset Point) :
    past p A (limb p 0) (zMax*rowU j) := by
  apply past_fee h A (limb_nn _ _) (n:=1) (by simp [limb]) _ (fun hx => (adj_open h hx).1)
  intro i u b hb
  rw [limb,ite_eq_left (rfl : (0:ℕ) = 0),reduce_one]
  split
  · exact puncture_nn _ _
  rw [res_reverse]
  exact restrict_open _ _ hb

theorem past_leg (h : Zone p j) (A : Finset Point) {n : ℕ} (hn : n ≠ 0) {c : ℝ}
    (ha : ∀ {x}, x ≠ 0 → adj (lineN p n) x ≤ 20*c) :
    past p A (limb p n) (zMax*c) := by
  apply past_fee h A (limb_nn _ _) (by simp [limb]) _ ha
  intro i u b _
  rw [limb,ite_eq_right hn]
  split
  · exact reduced_nn _ _ _
  exact le_rfl

end C710.NoBLE.Directed.Spatial.Cut.Strip
