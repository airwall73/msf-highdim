module

public import Insertion.BoundFold

@[expose] public section


/-! M14–M19 (1558–1575). Sum the terminal common and split
visits. Keep the source exclusion before opening the attachment. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open Filter Topology
open scoped Classical

theorem contact_zero (p : unitInterval) (B : Config) {a b : Point} (ha : a ≠ b) :
    restricted p (B ∪ touch {a}) a b = 0 := by
  have he : {w : Config | Conn (w \ (B ∪ touch {a})) a b} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    intro w hw
    have ht : Conn (off w {a}) b a :=
      extend (fun _ e => ⟨e.1,fun h => e.2 (.inr h)⟩)
        (show Conn (w \ (B ∪ touch {a})) a b from hw).symm
    exact stays ht (by simpa using ha.symm) (Set.mem_singleton _)
  rw [restricted,he,measureReal_empty]

theorem blocked_end (p : unitInterval) {a b : Point} (ha : a ≠ b) :
    restricted p (touch {b}) a b = 0 := by
  have he : {w : Config | Conn (w \ touch {b}) a b} = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    intro w hw
    exact stays (show Conn (off w {b}) a b from hw) (by simpa using ha) (Set.mem_singleton _)
  rw [restricted,he,measureReal_empty]

abbrev endNode (i : Dir) (u b : Point) := tagged (incoming i u) b

theorem next_ne (i : Dir) (u : Point) : next i u ≠ u := by
  simpa [next] using Plaquette.ne_zero i

theorem at_source (p : unitInterval) (i : Dir) (u y : Point) :
    lastCost p (endNode i u u) y u = 0 := by
  have he : (endNode i u u).origin = next i u := rfl
  have hb : (endNode i u u).block = touch {u} := rfl
  have hv : (endNode i u u).via = {u} := rfl
  rw [lastCost,he,hb,blocked_end p (next_ne i u),zero_mul,zero_add,forkSum]
  have ht (t : Point) : forkTerm p (endNode i u u) y u t = 0 := by
    simp only [forkTerm,hv,hb,Set.mem_singleton_iff]
    split
    · rename_i h
      simp [blocked_end p h.2.1]
    rfl
  simp [ht]

theorem last_nonneg (p : unitInterval) (q : Node) (y a : Point) :
    0 ≤ lastCost p q y a :=
  add_nonneg (mul_nonneg (res_nn _ _ _ _) measureReal_nonneg)
    (div_nonneg (tsum_nonneg (fork_nn p q y a)) (by norm_num))

theorem single_arm (h : Zone p j) (q : Node) (s : Finset Point) (b t : Point) :
    ∑ y ∈ s, forkTerm p (tagged q b) y b t ≤
      T p (t-q.origin) * puncture p (b-t) * (3/100) := by
  by_cases he : t = b
  · simp [he,forkTerm,tagged,puncture]
  have ht := bubble h.sub h.lo h.hi h.ir h.half (sub_ne_zero.mpr (Ne.symm he))
    (s.map (Equiv.subRight b).toEmbedding)
  rw [sum_map] at ht
  simp only [Equiv.coe_toEmbedding,Equiv.subRight_apply,
    show ∀ y : Point, y-b+(b-t) = y-t from fun _ => by abel] at ht
  have hc := mul_nonneg (show 0 ≤ T p (t-q.origin) from T_nn _ _)
    (show 0 ≤ puncture p (b-t) from puncture_nn _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hc)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [forkTerm,tagged,Set.mem_singleton_iff]
  split
  · rename_i hh
    simp only [← mul_assoc]
    exact mul_le_mul (mul_le_mul (mul_le_mul
      ((res_tau p q.block _ _).trans_eq (Lace.translate nn p _ _))
      (restrict_open _ _ he) (res_nn _ _ _ _) (T_nn _ _)) (restrict_open _ _ (Ne.symm hh.1))
        (res_nn _ _ _ _) hc) (restrict_open _ _ hh.2.2) (res_nn _ _ _ _) (mul_nonneg hc (puncture_nn _ _))
  exact mul_nonneg hc (mul_nonneg (puncture_nn _ _) (puncture_nn _ _))

theorem last_split (h : Zone p j) (q : Node) (s : Finset Point) (b : Point) :
    ∑ y ∈ s, forkSum p (tagged q b) y b ≤
      (puncture p (b-q.origin) + reduced p 2 (b-q.origin)) * (3/100) := by
  apply le_of_tendsto' (tendsto_finsetSum s fun y _ => (fork_sum h.sub (tagged q b) y b).hasSum)
  intro A
  rw [sum_comm]
  apply (sum_le_sum fun t _ => single_arm h q s b t).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  simpa only [reduce_one] using fold_full h.sub 1 A q.origin b

def lastPrice (p : unitInterval) (j : Fin 6) (x : Point) :=
  puncture p x * (1 + Finite.lowZero j 0) +
    (puncture p x + reduced p 2 x) * (15/1000)

theorem mass_nn (j : Fin 6) : 0 ≤ Finite.lowZero j 0 := by
  fin_cases j <;> norm_num [Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]

theorem last_price (h : Zone p j) (q : Node) (s : Finset Point) {b : Point} (hb : q.origin ≠ b) :
    ∑ y ∈ s, lastCost p (tagged q b) y b ≤ lastPrice p j (b-q.origin) := by
  simp only [lastCost,sum_add_distrib,← mul_sum,← sum_div,lastPrice]
  apply add_le_add
  · exact mul_le_mul (restrict_open _ _ hb) (full_mass h s b)
      (sum_nonneg fun _ _ => measureReal_nonneg) (puncture_nn _ _)
  linarith only [last_split h q s b]

end C710.NoBLE.Directed.Spatial.Cut.Strip
