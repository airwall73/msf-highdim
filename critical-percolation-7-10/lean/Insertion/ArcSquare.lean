module

public import Insertion.ArcAngle

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the averaged square unless a translated displacement is zero or a unit edge. In the diagonal case only zero needs a separate bound. -/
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

namespace Arc
open Toll Local
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

def regular (j : Fin 6) (r w : Point) :=
  if r = w then avgCap j else avgCap j + (4*openCap j+161/1000)/20

def high (j : Fin 6) (r w : Point) :=
  if r = w then slim j else adjBill j

def rare (r w v : Point) : Prop :=
  if r = w then v = 0 else r-w-v = 0 ∨ ∃ i, r-w-v-edge i = 0

def tariff (j : Fin 6) (r w v : Point) := if rare r w v then high j r w else regular j r w

theorem regular_nn (j : Fin 6) (r w : Point) : 0 ≤ regular j r w := by
  have ht := avg_nn j
  have hu := cap_nn j
  unfold regular
  split <;> positivity

theorem range (j : Fin 6) (r w : Point) : regular j r w ≤ high j r w := by
  unfold regular high
  split <;> fin_cases j <;> norm_num [slim,zMax,adjBill,avgCap,Continuation.initial,Continuation.limits,openCap,max_def]

theorem above (j : Fin 6) (r w v : Point) : regular j r w ≤ tariff j r w v := by
  rw [tariff]
  split
  · exact range j r w
  exact le_rfl

theorem cheap (h : Zone p j) (ha : avgBound p j) {r w : Point} (A : Finset Point)
    {v : Point} (hx : r-w-v ≠ 0) :
    ∑ i, ∑ a ∈ active A r i, Strip.joint p w (next i r) a v * R (a-w) ≤ 20*avgCap j := by
  apply le_trans _ (folded_avg h ha hx)
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (leg_weight h.sub ((active A r i).map (Equiv.subRight w).toEmbedding)
    (r-w-v-edge i))
  simp only [joint_shift,show next i r-w-v = r-w-v-edge i by unfold next; abel,
    sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply]
  exact le_rfl

theorem home (h : Zone p j) (ha : avgBound p j) (A : Finset Point) (r : Point) (i : Dir) :
    ∑ a ∈ active A r i, Strip.joint p r (next i r) a 0 * R (a-r) ≤ slim j := by
  have he : next i r ≠ r := by simp [next,Plaquette.ne_zero]
  apply le_trans _ (shifted h ha (active A r i) r (next i r) he)
  refine sum_le_sum fun a ham => ?_
  obtain ⟨h₁,h₂⟩ := mem_erase.mp ham
  have h₃ := (mem_erase.mp h₂).1
  simp only [Strip.joint,add_zero,puncture,ite_eq_right (sub_ne_zero.mpr h₁),
    ite_eq_right (sub_ne_zero.mpr h₃),le_refl]

theorem point (h : Zone p j) (ha : avgBound p j) (hg : g = r ∨ g = w)
    (A : Finset Point) (v : Point) :
    ∑ i, ∑ a ∈ active A r i, Strip.joint p w (next i r) a v * R (a + lead r w g v - g) ≤
      20*tariff j r w v := by
  by_cases he : r = w
  · subst w
    have hg' := hg.elim id id
    subst g
    simp only [tariff,rare,ite_true,high,regular,lead,add_zero]
    split
    next hv =>
      subst v
      have ht := sum_le_sum (s:=univ) fun i _ => home h ha A r i
      simpa only [sum_const,nsmul_eq_mul,dir_count,Nat.cast_ofNat] using ht
    next hv => exact cheap h ha A (by simpa using hv)
  by_cases hv : rare r w v
  · simpa only [tariff,ite_eq_left hv,high,Local.front,ite_eq_right he] using Local.square h ha hg A v
  have hx : r-w-v ≠ 0 := fun hx => hv (by rw [rare,ite_eq_right he]; exact .inl hx)
  have hq (i) : r-w-v-edge i ≠ 0 := fun hh => hv (by rw [rare,ite_eq_right he]; exact .inr ⟨i,hh⟩)
  rw [tariff,ite_eq_right hv,regular,ite_eq_right he]
  by_cases hz : g = w
  · subst g
    simp only [lead,ite_true,add_zero]
    exact (cheap h ha A hx).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by have := cap_nn j; positivity)) (by norm_num))
  have hh := hg.resolve_right hz
  subst g
  have ht := sum_le_sum (s:=univ) fun i _ => angle h hx i
    ((active A r i).map (Equiv.subRight w).toEmbedding) (hq i) (c:= -(r-w-v)) (.inl rfl)
  simp only [joint_shift,lead,ite_eq_right he,
    show ∀ i, next i r-w-v = r-w-v-edge i from fun _ => by unfold next; abel,
    show ∀ a, a+v-r= -(r-w-v)+(a-w) from fun _ => by abel]
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.subRight_apply,sum_add_distrib,← sum_mul,
    project_sum hx] at ht
  apply ht.trans
  have hu := folded_avg h ha hx
  unfold adj at hu
  linarith only [hu]

end Arc

end C710.NoBLE.Directed.Spatial.Cut.Strip
