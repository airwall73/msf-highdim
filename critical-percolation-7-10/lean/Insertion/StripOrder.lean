module

public import Insertion.StripBond

@[expose] public section


/-! C21, M13 (1159–1173, 1556). Expose the two first directions,
which must be distinct even when the later paths share vertices. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

def startLeg (x : Point) (i : Dir) := leg (edge i) i x

theorem arm_arc (x : Point) (i : Dir) : arm x (rev i) ⊆ arc 0 i x := by
  intro b h
  have hh : s(0,edge i) ∈ b ∧ Conn (off ↑b {0}) (edge i) x := by
    simpa only [arm,Set.mem_ofPred_eq,next,opposite,sub_neg_eq_add,zero_add] using h
  rw [arc,zero_add]
  exact ⟨hh.1,extend (avoid (Set.mem_singleton (0:Point))) hh.2⟩

theorem ordered_le (hp : (p:ℝ) ≤ 1/2) (x : Point) (i : Dir) :
    (law p).real (ordered x (rev i)) ≤
      (p:ℝ)^2 * ∑ j ∈ univ.erase i, cost p (startLeg x i) (startLeg x j) := by
  let E := fun j => occurs (Witness.join (arc 0 i x) (arc 0 j x))
  have hs : ordered x (rev i) ⊆ ⋃ j ∈ univ.erase i, E j := by
    intro w hw
    obtain ⟨a,ha,b,hb,hd,hu,hv⟩ := joined_mem.mp hw
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hb
    have hn : rev k ≠ i := by
      rintro rfl
      rw [twice] at ha
      exact Finset.disjoint_left.mp hd ha.1 hk.1
    exact Set.mem_biUnion (mem_erase.mpr ⟨hn,mem_univ _⟩ : rev k ∈ univ.erase i)
      (joined_mem.mpr ⟨a,arm_arc x i ha,b,arm_arc x _ (by rw [twice]; exact hk),hd,hu,hv⟩)
  rw [mul_sum]
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  have h₁ := first_open (a:=0) (i:=i) (x:=x) hp (arc 0 j x)
  have h₂ := first_open (a:=0) (i:=j) (x:=x) hp (startLeg x i)
  rw [zero_add,swap_cost p (leg _ _ _)] at h₁
  rw [zero_add,swap_cost p (leg _ _ _)] at h₂
  rw [sq,mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ p.property.1)

theorem out {s : Finset Point} (h : Disjoint s shell) {x : Point} (hx : x ∈ s)
    (i : Dir) : edge i ≠ x := by
  rintro rfl
  exact Finset.disjoint_left.mp h hx (mem_image.mpr ⟨_,mem_univ i,rfl⟩)

end C710.NoBLE.Directed.Spatial.Cut.Strip
