module

public import Insertion.ChainReturn

@[expose] public section


/-! M17–M19 (1159–1205, 1571–1575). Off the new source
the common line has two endpoint charges, a split of the first
leg and one marked double arm. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open Filter Topology
variable {A : Finset Point} {H : Feed} {s d c : ℝ}

def twinExtra (p : unitInterval) (a u : Point) :=
  if u = a then 0 else X p root (u-a)

def twinInner (p : unitInterval) (a u z : Point) :=
  if u = a then puncture p (z-a)^2 else loopPrice p a u z

theorem twinExtra_nn (p : unitInterval) (a u : Point) : 0 ≤ twinExtra p a u := by
  rw [twinExtra]
  split
  · exact le_rfl
  exact measureReal_nonneg

theorem twinInner_nn (p : unitInterval) (a u z : Point) : 0 ≤ twinInner p a u z := by
  rw [twinInner]
  split
  · exact sq_nonneg _
  exact loop_nn _ _ _ _

theorem twin_inner (p : unitInterval) {a u z : Point} (he : z ≠ a) (hu : z ≠ u) :
    (twinLine p a u).marked z ≤ twinInner p a u z := by
  rw [twinInner]
  split
  · subst u
    apply (min_le_right _ _).trans
    apply (mul_le_of_le_one_right (mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _))
      (res_unit _ _ _ _)).trans
    rw [res_reverse p ∅ z a,← sq]
    exact pow_le_pow_left₀ (res_nn _ _ _ _) (restrict_open _ _ he.symm) _
  exact twin_open p he hu (by assumption)

theorem twinExtra_sum (h : Zone p j) (A : Finset Point) (a : Point) :
    ∑ u ∈ A, twinExtra p a u ≤ Finite.lowZero j 0 := by
  have hs : 0 ∉ (A.erase a).map (Equiv.subRight a).toEmbedding := by
    intro ht
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp ht
    exact (mem_erase.mp hx).1 (sub_eq_zero.mp he)
  have hu := double_mass h hs
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply] at hu
  have he : ∑ u ∈ A, twinExtra p a u = ∑ u ∈ A.erase a, twinExtra p a u := by
    by_cases ht : a ∈ A
    · rw [← sum_erase_add _ _ ht]
      simp [twinExtra]
    rw [erase_eq_of_notMem ht]
  rw [he,sum_congr rfl (g:=fun u => X p root (u-a)) (fun u hu =>
    show twinExtra p a u = _ from ite_eq_right (mem_erase.mp hu).1)]
  exact hu

def commonWeight (p : unitInterval) (q : Node) (a u : Point) :=
  restricted p q.block q.origin a * X p root (u-a)

theorem common_cap (p : unitInterval) (q : Node) (a u z : Point) :
    pointPrice (commonLine p q a u) q.origin z ≤ commonWeight p q a u := by
  apply (min_le_right _ _).trans
  split
  · exact le_rfl
  exact min_le_left _ _

theorem common_off (p : unitInterval) (q : Node) (a : Point) {u z : Point} (hu : z ≠ u) :
    pointPrice (commonLine p q a u) q.origin z ≤
      (if z = q.origin then commonWeight p q a u else 0) +
      (if z = a then restricted p q.block q.origin a * twinExtra p a u else 0) +
      puncture p (z-q.origin) * puncture p (a-z) * X p root (u-a) +
      restricted p q.block q.origin a * twinInner p a u z := by
  have h₁ := mul_nonneg (res_nn p q.block q.origin a) (twinInner_nn p a u z)
  have h₂ := mul_nonneg (mul_nonneg (puncture_nn p (z-q.origin)) (puncture_nn p (a-z)))
    (show 0 ≤ X p root (u-a) from measureReal_nonneg)
  by_cases h₀ : z = q.origin
  · rw [ite_eq_left h₀]
    exact (((common_cap p _ _ _ _).trans (le_add_of_nonneg_right
      (ite_nonneg (mul_nonneg (res_nn _ _ _ _) (twinExtra_nn _ _ _)) le_rfl))).trans
      (le_add_of_nonneg_right h₂)).trans (le_add_of_nonneg_right h₁)
  rw [ite_eq_right h₀,zero_add]
  by_cases he : z = a
  · rw [ite_eq_left he,twinExtra,ite_eq_right (show u ≠ a from fun hh => hu (he.trans hh.symm))]
    exact (common_cap p q a u z).trans ((le_add_of_nonneg_right h₂).trans
      (le_add_of_nonneg_right h₁))
  rw [ite_eq_right he,zero_add,pointPrice,ite_eq_right h₀]
  apply (min_le_right _ _).trans
  apply (min_le_right _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul
    (restrict_open p q.block (Ne.symm h₀)) (restrict_open p q.block he)
    (res_nn _ _ _ _) (puncture_nn _ _)) measureReal_nonneg)
    (mul_le_mul_of_nonneg_left (twin_inner p he hu) (res_nn _ _ _ _))

end C710.NoBLE.Directed.Spatial.Cut.Strip
