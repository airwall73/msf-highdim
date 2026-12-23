module

public import Insertion.TrackBasic

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Pay only the shorter of the two changes of reference point at a visit. -/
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
variable {H : Feed} {g : Point}

structure Travel (p : unitInterval) (A S : Finset Point) (n : ℕ) (s d c : ℝ) : Prop where
  sp : 0 ≤ s
  dp : 0 ≤ d
  cp : 0 ≤ c
  now : ∀ B u z g, g = u ∨ g = z →
    visit p A (energy p A S n g) B u z ≤ perVisit s d u z
  past : ∀ u z g, g = u ∨ g = z → previous p A (energy p A S n g) u z ≤ c

theorem Travel.zero (ht : Travel p A S n s d c) : Response p A 0 s d c := by
  refine ⟨le_rfl,ht.sp,ht.dp,ht.cp,?_,?_,?_⟩
  · intro B u
    simpa [leg_unfold] using ht.sp
  · intro B u z _
    simpa [leg_unfold] using ht.dp
  intro u z
  simpa [previous] using ht.cp

def shiftFee (g u z : Point) := min (R (u-g)) (R (z-g))

theorem shiftFee_nn (g u z : Point) : 0 ≤ shiftFee g u z :=
  le_min (R_nn _) (R_nn _)

theorem shiftFee_eq (g u z : Point) :
    ∃ b, (b = u ∨ b = z) ∧ shiftFee g u z = R (b-g) := by
  rcases le_total (R (u-g)) (R (z-g)) with h|h
  · exact ⟨u,.inl rfl,min_eq_left h⟩
  exact ⟨z,.inr rfl,min_eq_right h⟩

def toll (p : unitInterval) (A : Finset Point) (H : Feed) (g : Point)
    (B : Config) (u z : Point) := shiftFee g u z * visit p A H B u z

def oldToll (p : unitInterval) (A : Finset Point) (H : Feed) (g u z : Point) :=
  shiftFee g u z * previous p A H u z

theorem Travel.new_fee (ht : Travel p A S n s d c) (h : Zone p j) (g : Point)
    (B : Config) (u z : Point) : visit p A (moved p A S n g) B u z ≤
      perVisit s d u z + toll p A (massAtEnd p A S n) g B u z := by
  obtain ⟨b,hb,he⟩ := shiftFee_eq g u z
  unfold toll
  rw [he]
  exact (move_visit h A S n g b B u z).trans (add_le_add (ht.now B u z b hb) le_rfl)

theorem Travel.old_fee (ht : Travel p A S n s d c) (h : Zone p j) (g u z : Point) :
    previous p A (moved p A S n g) u z ≤ c + oldToll p A (massAtEnd p A S n) g u z := by
  obtain ⟨b,hb,he⟩ := shiftFee_eq g u z
  unfold oldToll
  rw [he]
  exact (move_previous h A S n g b u z).trans (add_le_add (ht.past u z b hb) le_rfl)

theorem raw_via (h : Zone p j)
    (q : Node) (u : Point) {e : MarkPrice} {F : Witness.Family} (he : prices p F e)
    {C : ℝ} (hc : ∀ Z : Finset Point,
      ∑ z ∈ Z, pointPrice e q.origin z * visit p A H q.block u z ≤ C) :
    ∑ i, ∑ b ∈ A, (p:ℝ) * (∑' z, viaPoint p q u e i b z) * H i u b ≤ C := by
  have ht (i : Dir) (b : Point) : Tendsto (fun Z : Finset Point =>
      (p:ℝ)*(∑ z ∈ Z, viaPoint p q u e i b z)*H i u b) atTop
      (𝓝 ((p:ℝ)*(∑' z, viaPoint p q u e i b z)*H i u b)) :=
    ((via_sum h q u he i b).hasSum.const_mul _).mul_const _
  apply le_of_tendsto' (tendsto_finsetSum univ fun i _ => tendsto_finsetSum A fun b _ => ht i b)
  intro Z
  simp only [mul_sum,sum_mul]
  rw [show (∑ i, ∑ b ∈ A, ∑ z ∈ Z, (p:ℝ) * viaPoint p q u e i b z * H i u b) =
      ∑ z ∈ Z, ∑ i, ∑ b ∈ A, (p:ℝ) * viaPoint p q u e i b z * H i u b by
    rw [sum_comm (s:=Z)]
    exact sum_congr rfl fun i _ => sum_comm]
  apply le_trans _ (hc Z)
  refine sum_le_sum fun z _ => ?_
  simp only [visit,arrive,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun b _ => ?_
  unfold viaPoint
  split <;> exact le_of_eq (by ring)

theorem raw_line (hn : 0 ≤ H) (h : Zone p j)
    {q : Node} {r : Point} (ho : q.old = {r}) (u : Point) {e : MarkPrice}
    {F : Witness.Family} (he : prices p F e) {C : ℝ} (hc : ∀ Z : Finset Point,
      ∑ z ∈ Z, pointPrice e q.origin z * visit p A H q.block u z ≤ C) :
    useLine p A H q u e ≤ e.plain * previous p A H u r + C := by
  apply le_trans _ (add_le_add (le_refl _) (raw_via h q u he hc))
  simp only [useLine,previous,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun b _ => ?_
  have hv : 0 ≤ (p:ℝ) * (∑' z, viaPoint p q u e i b z) * H i u b := by
    refine mul_nonneg (mul_nonneg p.property.1 (tsum_nonneg fun z => ?_)) (hn _ _ _)
    refine mul_nonneg ((hit_nn _ _).trans (he.point _ _)) ?_
    split
    · exact le_rfl
    exact res_nn _ _ _ _
  by_cases hb : b = next i u
  · rw [ite_eq_left hb,ite_eq_right (show ¬(b = r ∧ b ≠ next i u) from fun ht => ht.2 hb),
      mul_zero,mul_zero,zero_add]
    exact hv
  rw [ite_eq_right hb]
  by_cases hr : b = r
  · rw [ite_eq_left (And.intro hr hb),charged,ite_eq_left (show b ∈ q.old by simpa [ho] using hr)]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right hv)
  rw [ite_eq_right (show ¬(b = r ∧ b ≠ next i u) from fun he => hr he.1),mul_zero,mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_right _ (hn _ _ _)
  apply mul_le_mul_of_nonneg_left _ p.property.1
  rw [charged,ite_eq_right (show b ∉ q.old by simpa [ho] using hr)]
  simp only [viaPoint,ite_eq_right hb]
  exact min_le_right _ _

end C710.NoBLE.Directed.Spatial.Cut.Strip
