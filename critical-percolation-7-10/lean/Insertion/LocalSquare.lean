module

public import Insertion.TollDepth
public import Insertion.PivotGrow

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Average the exterior moment, deleting the two excluded sites before applying the estimate. The coinciding reference sites save a direct bond. -/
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

namespace Local
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def front (j : Fin 6) (r w : Point) :=
  if r = w then max (avgCap j) (openCap j - pTwo) else adjBill j

def active (A : Finset Point) (r : Point) (i : Dir) := (A.erase r).erase (next i r)

theorem front_pos (j : Fin 6) (r w : Point) : 0 ≤ front j r w := by
  unfold front
  split
  · exact (avg_nn _).trans (le_max_left _ _)
  exact (cap_nn _).trans (le_max_left _ _)

theorem narrowed (h : Zone p j) (A : Finset Point) (r : Point) (i : Dir) :
    ∑ a ∈ active A r i, joint p r (next i r) a 0 * R (a-r) ≤ openCap j - pTwo := by
  let f := fun a => joint p r (next i r) a 0 * R (a-r)
  have he : pTwo ≤ f (next i r) := by
    simp only [f,joint,add_zero,sub_self,show T p 0 = 1 by simp [K_delta,atom,puncture],
      show next i r - r = -edge i by unfold next; abel,even_T,R_neg,
      show R (edge i) = 1 from Plaquette.unit_sq _,mul_one]
    exact (puncture_edge_low h i).trans (puncture_le _ _)
  let D := insert (next i r) (active A r i)
  have ht := leg_weight h.sub (D.map (Equiv.subRight r).toEmbedding) (-edge i)
  have hb : ∑ a ∈ D, f a ≤ openCap j := by
    apply le_trans _ (ht.trans (open_fold h.sub h.weight (neg_ne_zero.mpr (Plaquette.ne_zero _))))
    rw [sum_map]
    refine sum_le_sum fun a _ => ?_
    simp only [f,joint_shift,Equiv.coe_toEmbedding,Equiv.subRight_apply,sub_zero,
      show next i r-r = -edge i by unfold next; abel]
    exact le_rfl
  unfold D at hb
  rw [sum_insert (by simp [active])] at hb
  change (∑ a ∈ active A r i, f a) ≤ _
  linarith only [he,hb]

theorem square (h : Zone p j) (ha : avgBound p j) (hg : g = r ∨ g = w)
    (A : Finset Point) (b : Point) :
    ∑ i, ∑ a ∈ active A r i, joint p w (next i r) a b * R (a + lead r w g b - g) ≤
      20*front j r w := by
  by_cases he : g = w
  · subst g
    simp only [lead,ite_true,add_zero]
    by_cases hx : r-w-b = 0
    · by_cases hu : r = w
      · subst w
        have hb : b = 0 := by simpa using hx
        subst b
        have hh := sum_le_sum (s:=univ) fun i _ => narrowed h A r i
        rw [sum_const,nsmul_eq_mul,dir_count] at hh
        rw [front,ite_eq_left rfl]
        exact hh.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      have ht (i) : ∑ a ∈ active A r i, joint p w (next i r) a b * R (a-w) ≤ openCap j := by
        apply le_trans _ ((leg_weight h.sub ((active A r i).map (Equiv.subRight w).toEmbedding)
          (-edge i)).trans (open_fold h.sub h.weight (neg_ne_zero.mpr (Plaquette.ne_zero _))))
        simp only [joint_shift,show next i r-w-b = r-w-b-edge i by unfold next; abel,hx,zero_sub,
          sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply]
        exact le_rfl
      have hh := sum_le_sum (s:=univ) fun i _ => ht i
      rw [sum_const,nsmul_eq_mul,dir_count] at hh
      rw [front,ite_eq_right hu]
      exact hh.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have hf : avgCap j ≤ front j r w := by
      unfold front
      split
      · exact le_max_left _ _
      exact le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _)
    apply le_trans _ ((folded_avg h ha hx).trans (mul_le_mul_of_nonneg_left hf (by norm_num)))
    refine sum_le_sum fun i _ => ?_
    apply le_trans _ (leg_weight h.sub ((active A r i).map (Equiv.subRight w).toEmbedding)
      (r-w-b-edge i))
    simp only [joint_shift,show next i r-w-b = r-w-b-edge i by unfold next; abel,
      sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply]
    exact le_rfl
  have hf := hg.resolve_right he
  subst g
  have hv : View univ r w r := ⟨.inr ⟨rfl,rfl⟩,fun _ => rfl⟩
  simpa only [front,unitCost,ite_eq_right he,dir_count,Nat.cast_ofNat] using hv.square h ha (active A r) b

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
