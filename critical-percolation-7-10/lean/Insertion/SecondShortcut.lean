module

public import Insertion.SecondRows
public import Insertion.SecondLeg

@[expose] public section


/-! M17–M19 (1156–1173, 1529–1533). If the visit is next to
the source, the vertex deletion excludes a two-bond shortcut.
The convolution over intermediate vertices also misses the source. -/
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

theorem shorter (h : Zone p j) {u z : Point} (i : Dir) (he : next i u ≠ z)
    (hs : l1 (u-z) = 1) :
    restricted p (touch {u}) (next i u) z ≤
      puncture p (next i u-z) - 9/10*pTwo^2 := by
  obtain ⟨k,hk⟩ := Motion.edge_range (z:=u-z) ⟨by omega,by omega⟩
  have ha : edge i + edge (rev k) = z-next i u := by rw [next,opposite,hk]; abel
  have hr : rev k ≠ rev i := by
    intro ht
    apply he
    rw [ht,opposite,add_neg_cancel] at ha
    exact (sub_eq_zero.mp ha.symm).symm
  have hn := sub_ne_zero.mpr he.symm
  rw [shift_removal p (next i u) u z (next i u),sub_self,show u-next i u = edge i by rw [next]; abel]
  change left p i (z-next i u) ≤ _
  apply ((left_detour p i (rev k) _).trans (shortcut p hr ha)).trans
  rw [tip,← neg_sub z (next i u),puncture_neg,puncture,ite_eq_right hn]
  have hu : T p (z-next i u) ≤ 7/100 := h.win.small _ _ hn.symm
  have hx := pow_le_pow_left₀ (by norm_num [pTwo] : 0 ≤ pTwo) (show pTwo ≤ (p:ℝ) from h.lo) 2
  linarith only [mul_le_mul hx (by linarith only [hu] : 9/10 ≤ 1-T p (z-next i u))
    (by norm_num) (sq_nonneg _)]

theorem deleted_leg (p : unitInterval) (A : Finset Point) (B : Config) (u z : Point)
    (i : Dir) :
    arrive p A (limb p 0) B u z i ≤ restricted p (touch {u}) (next i u) z +
      ∑ b ∈ A.erase u, puncture p (b-z) * puncture p (next i u-b) := by
  rw [leg_unfold]
  let f := fun b => if b = z then restricted p (touch {u}) (next i u) z else 0
  let g := fun b => puncture p (b-z) * puncture p (next i u-b)
  have hf : ∑ b ∈ (A.erase (next i u)).erase u, f b ≤ restricted p (touch {u}) (next i u) z :=
    atom_total _ _ (res_nn _ _ _ _)
  have hg : ∑ b ∈ (A.erase (next i u)).erase u, g b ≤ ∑ b ∈ A.erase u, g b :=
    sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (erase_subset _ _))
      (fun _ _ _ => mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
  apply le_trans _ (add_le_add hf hg)
  rw [← sum_add_distrib,← sum_erase (A.erase (next i u)) (a:=u)
    (f:=fun b => restricted p (B ∪ touch {next i u}) z b * limb p 0 i u b) (by simp [limb])]
  refine sum_le_sum fun b hb => ?_
  rw [limb,ite_eq_right (mem_erase.mp hb).1,ite_eq_left (rfl : (0:ℕ)=0)]
  by_cases hz : b = z
  · subst b
    rw [self_res,one_mul]
    simp [f,g,puncture]
  rw [show f b = 0 from ite_eq_right hz,zero_add]
  unfold g
  rw [res_reverse p (touch {u})]
  exact mul_le_mul (restrict_open _ _ (Ne.symm hz)) (restrict_open _ _ (mem_erase.mp (mem_erase.mp hb).2).1)
    (res_nn _ _ _ _) (puncture_nn _ _)

def gain (i : Dir) (x : Point) :=
  if l1 x = 1 ∧ x ≠ edge i then 19/10*pTwo^2 else 0

theorem no_arrival (p : unitInterval) (A : Finset Point) (B : Config) (u : Point)
    (i : Dir) (F : Feed) : arrive p A F B u (next i u) i = 0 := by
  refine sum_eq_zero fun b _ => ?_
  split
  · rfl
  rename_i hb
  rw [contact_zero _ _ (Ne.symm hb),zero_mul]

theorem limb_deleted (h : Zone p j) (A : Finset Point) (B : Config) (u z : Point) (i : Dir) :
    arrive p A (limb p 0) B u z i + gain i (u-z) ≤
      lineN p 1 (u-z-edge i) + lineN p 2 (u-z-edge i) := by
  have hv : u-z-edge i = next i u-z := by rw [next]; abel
  rw [hv]
  by_cases he : next i u = z
  · have hu : u-z = edge i := sub_eq_zero.mp (hv.trans (sub_eq_zero.mpr he))
    subst z
    simp [no_arrival,gain,hu,lineN]
  rw [lineN,lineN,ite_eq_right (sub_ne_zero.mpr he),ite_eq_right (sub_ne_zero.mpr he),reduce_one]
  apply (add_le_add (deleted_leg p A B u z i) le_rfl).trans
  rw [gain]
  split
  · rename_i ht
    have ha := open_two h.sub (insert u (A.erase u)) z (next i u)
    rw [sum_insert (notMem_erase _ _),show next i u-u=edge (rev i) by rw [next,opposite]; abel] at ha
    obtain ⟨k,hk⟩ := Motion.edge_range (z:=u-z) ⟨by omega,by omega⟩
    have hk' := puncture_edge_low h k
    rw [hk] at hk'
    linarith only [ha,shorter h i he ht.1,mul_le_mul hk' (puncture_edge_low h (rev i))
      (by norm_num [pTwo]) (puncture_nn _ _)]
  rw [add_zero,res_reverse]
  exact add_le_add (restrict_open _ _ (Ne.symm he)) (open_two h.sub _ _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
