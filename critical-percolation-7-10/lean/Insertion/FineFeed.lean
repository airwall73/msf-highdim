module

public import Insertion.FineShell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the smaller off-diagonal price in both unweighted and weighted propagation. -/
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

open Filter Topology Factors
variable {A : Finset Point} {H : Feed} {s d c : ℝ}

theorem Response.fine_split_finite (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a : Point) (S : Finset Point) :
    ∑ t ∈ S, ∑ u ∈ A, splitSource p A H q a u t ≤
      legCost s d c (fine_totalMass p (a-q.origin)) (fine_totalMarks p j (a-q.origin)) := by
  have hv : ∑ u ∈ A, splitSource p A H q a u a = 0 := by simp [splitSource,viaSplit]
  rw [← sum_erase S (a:=a) (f:=fun t => ∑ u ∈ A, splitSource p A H q a u t) hv]
  obtain ⟨hm,hw⟩ := fine_fixed_total h q.origin a (S.erase a)
  apply le_trans _ (legCost_sum hh hm hw)
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hu,he⟩ := fine_fork_total h (mem_erase.mp ht).1 q.origin A
  exact (sum_le_sum fun u _ => hh.source h ho a u t).trans (legCost_sum hh hu he)

theorem Response.fine_split_total (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a : Point) :
    splitTotal p A H q a ≤
      legCost s d c (fine_totalMass p (a-q.origin)) (fine_totalMarks p j (a-q.origin)) :=
  le_of_tendsto' (split_converges h q a A H) (hh.fine_split_finite h ho a)

theorem Response.fine_total (hh : Response p A H s d c) (h : Zone p j) {q : Node} {r : Point}
    (ho : q.old = {r}) (a : Point) :
    transfer A (upperLink p q a) H ≤ commonPart p j q a s d c +
      legCost s d c (fine_totalMass p (a-q.origin)) (fine_totalMarks p j (a-q.origin))/2 := by
  have he : q.old ≠ ∅ := ho ▸ Set.singleton_ne_empty _
  rw [transfer,sum_comm]
  apply (sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=A) fun b _ => line_point h hh.nn he a i u b).trans
  simp only [sum_add_distrib,← sum_div]
  exact add_le_add (hh.common h ho a)
    (div_le_div_of_nonneg_right (hh.fine_split_total h ho a) (by norm_num))

def fine_splitBase (j : Fin 6) (s d c : ℝ) :=
  21/2000*(s+c+3*d) + tripleOff j*d

def fine_paid (p : unitInterval) (j : Fin 6) (s d c : ℝ) : Feed := fun i r a =>
  if a = r then 0 else
    restricted p (touch {r}) (next i r) a * commonBase j s d c +
    puncture p (a-next i r)*fine_splitBase j s d c +
    reduced p 2 (a-next i r)*(fine_splitBase j s d c+(mD j+21/2000)*d) +
    reduced p 3 (a-next i r)*(21/1000*d)

theorem Response.fine_step (hh : Response p A H s d c) (h : Zone p j) :
    nextFeed p A H ≤ fine_paid p j s d c := by
  intro i r a
  rw [fine_paid,nextFeed]
  split
  · subst a
    exact (body_zero h i r).le
  have ho : (incoming i r).old = {r} := rfl
  apply (hh.fine_total h ho a).trans_eq
  rw [commonPart,legCost,fine_totalMass,fine_totalMarks,
    show (incoming i r).origin = next i r from rfl,
    show (incoming i r).block = touch {r} from rfl,fine_splitBase]
  ring

def fine_fromPrices (j : Fin 6) (s d c : ℝ) : Factors :=
  ⟨commonBase j s d c,fine_splitBase j s d c,fine_splitBase j s d c + (mD j+21/2000)*d,21/1000*d⟩

theorem fine_prices_value (p : unitInterval) (j : Fin 6) (s d c : ℝ) :
    (fine_fromPrices j s d c).value p = fine_paid p j s d c := by
  funext i r a
  simp only [fine_fromPrices,value,combineRows,limb,fine_paid,reduce_one,ite_true,ite_eq_right
    (by decide : (1:ℕ) ≠ 0),ite_eq_right (by decide : (2:ℕ) ≠ 0),
    ite_eq_right (by decide : (3:ℕ) ≠ 0)]
  split
  · ring
  rw [limb_flip p 2 (next i r) a,limb_flip p 3 (next i r) a,← neg_sub a (next i r),puncture_neg]
  ring

variable {S : Finset Point} {n : ℕ}

theorem Travel.fine_split (hh : Travel p A S n s d c) (h : Zone p j) (g : Point)
    {q : Node} {r : Point} (ho : q.old = {r}) (a : Point) :
    Below (splitTotal p A (moved p A S n g) q a) (fun K Z =>
      legCost s d c (fine_totalMass p (a-q.origin)) (fine_totalMarks p j (a-q.origin)) +
        branchToll p A (massAtEnd p A S n) g q r a K Z) := by
  apply Below.outer (split_converges h q a A (moved p A S n g))
  intro K
  have hv : ∑ u ∈ A, splitSource p A (moved p A S n g) q a u a = 0 := by
    simp [splitSource,viaSplit]
  rw [← sum_erase K (a:=a) (f:=fun t => ∑ u ∈ A, splitSource p A (moved p A S n g) q a u t) hv]
  obtain ⟨hm,hw⟩ := fine_fixed_total h q.origin a (K.erase a)
  apply (Below.sum (t:=K.erase a) fun t _ => Below.sum (t:=A) fun u _ =>
    hh.source h g ho a u t).trans
  intro L Z
  simp only [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  apply le_trans _ (legCost_sum hh.zero hm hw)
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hu,he⟩ := fine_fork_total h (mem_erase.mp ht).1 q.origin A
  exact legCost_sum hh.zero hu he

theorem Travel.fine_step (ht : Travel p A S n s d c) (h : Zone p j) (g : Point) (i : Dir) (r a : Point) :
    Below (energy p A S (n+1) g i r a) (fun K Z =>
      fine_paid p j s d c i r a + impulse p A (massAtEnd p A S n) g K Z i r a) := by
  rw [energy_step,nextFeed]
  by_cases he : a = r
  · subst a
    apply Below.of_le
    simp [body_zero h,fine_paid,impulse]
  have ho : (incoming i r).old = {r} := rfl
  have hn : (incoming i r).old ≠ ∅ := Set.singleton_ne_empty _
  have hh := (ht.common h g ho a).add (ht.fine_split h g ho a).half
  refine (hh.weaken ?_).trans ?_
  · rw [transfer,sum_comm]
    apply (sum_le_sum (s:=A) fun u _ => sum_le_sum (s:=univ) fun k _ =>
      sum_le_sum (s:=A) fun b _ => line_point h (moved_nn h A S n g) hn a k u b).trans
    simp only [sum_add_distrib,← sum_div]
    exact le_rfl
  intro K Z
  rw [fine_paid,impulse,ite_eq_right he,ite_eq_right he,commonPart,legCost,fine_totalMass,fine_totalMarks,
    show (incoming i r).origin = next i r from rfl,
    show (incoming i r).block = touch {r} from rfl,fine_splitBase]
  exact le_of_eq (by ring)

theorem Travel.fine_good (ht : Travel p A S n s d c) (h : Zone p j) :
    (fine_fromPrices j s d c).Good := by
  have hs := ht.sp
  have hd := ht.dp
  have hc := ht.cp
  have ha := mD_nn j
  have hb := mass_nn j
  have hx := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  have hl := (reduced_nn _ _ _).trans (cube_origin h)
  unfold Good
  simp only [fine_fromPrices,commonBase,fine_splitBase]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem Travel.fine_push (ht : Travel p A S n s d c) (h : Zone p j) (hw : pinned p j)
    (hr : Strong p j) {a b e s' d' c' : ℝ} (hi : Charges p A (massAtEnd p A S n) a b e)
    (hs : (fine_fromPrices j s d c).meet j + a ≤ s')
    (hd : (fine_fromPrices j s d c).apart j + b ≤ d')
    (hc : (fine_fromPrices j s d c).pastPrice j + e ≤ c') :
    Travel p A S (n+1) s' d' c' ∧ atPivot p A S (n+1) s' := by
  have h₁ := pair_costs h hw hr A (ht.fine_good h)
  have h₂ := visit_costs h hw hr A (ht.fine_good h)
  rw [fine_prices_value] at h₁ h₂
  have ha : atPivot p A S (n+1) s' := by
    intro B u i
    apply ((below_arrive (w:=impulse p A (massAtEnd p A S n) u)
      (ht.fine_step h u) p A B u u i).mul p.property.1).upper
    intro K Z
    rw [mul_add]
    linarith only [h₁.same B u i,hi.same K Z B u i,hs]
  have hh (B : Config) (u z g : Point) (hg : g = u ∨ g = z) :
      visit p A (energy p A S (n+1) g) B u z ≤ perVisit s' d' u z := by
    rw [perVisit]
    split
    · subst z
      rw [hg.elim id id,visit,mul_sum]
      have hh := sum_le_sum (s:=univ) fun i _ => ha B u i
      rw [sum_const,nsmul_eq_mul,dir_count] at hh
      exact hh.trans_eq (by ring)
    rename_i hz
    apply (below_visit (w:=impulse p A (massAtEnd p A S n) g) (ht.fine_step h g) p A B u z).upper
    exact fun K Z => (add_le_add (h₁.off B u z hz) (hi.apart K Z B u z g hz hg)).trans hd
  have ho (u z g : Point) (hg : g = u ∨ g = z) :
      previous p A (energy p A S (n+1) g) u z ≤ c' := by
    apply (below_previous (w:=impulse p A (massAtEnd p A S n) g) (ht.fine_step h g) p A u z).upper
    exact fun K Z => (add_le_add (h₂.old u z) (hi.past K Z u z g hg)).trans hc
  refine ⟨⟨?_,?_,?_,hh,ho⟩,ha⟩
  · simpa [perVisit] using (visit_nn (energy_nn h A S (n+1) 0) p A ∅ 0 0).trans
      (hh ∅ 0 0 0 (.inl rfl))
  · have hn := Plaquette.ne_zero firstDir
    simpa only [perVisit,ite_eq_right hn] using (visit_nn (energy_nn h A S (n+1) 0)
      p A ∅ 0 (edge firstDir)).trans (hh ∅ 0 _ 0 (.inl rfl))
  apply le_trans _ (ho 0 0 0 (.inl rfl))
  exact mul_nonneg p.property.1 (sum_nonneg fun i _ => sum_nonneg fun a _ =>
    ite_nonneg (energy_nn h A S (n+1) 0 i 0 a) le_rfl)

theorem fine_scale (j : Fin 6) (t s d c : ℝ) :
    let v := fine_fromPrices j s d c
    let w := fine_fromPrices j (t*s) (t*d) (t*c)
    w.meet j = t*v.meet j ∧ w.apart j = t*v.apart j ∧ w.pastPrice j = t*v.pastPrice j := by
  simp only [fine_fromPrices,meet,apart,pastPrice,commonBase,fine_splitBase]
  exact ⟨by ring,by ring,by ring⟩

end C710.NoBLE.Directed.Spatial.Cut.Strip
