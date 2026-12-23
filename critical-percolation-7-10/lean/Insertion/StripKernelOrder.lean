module

public import Insertion.StripKernel

@[expose] public section


/-! M14–M19, 1175–1205 and 1558–1575. The positive transition
upper bound uses only connection products and the order-zero root.
Retain the support restrictions on the next vertex and source. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped Classical

def allowed (q : Node) (a u v b : Point) :=
  s(u,v) ∉ q.block ∧ b ≠ v ∧ (u ≠ q.origin ∨ (q.old = ∅ ∧ a = q.origin))

def upperLink (p : unitInterval) (q : Node) (a : Point) (i : Dir) (u b : Point) :=
  if allowed q a u (next i u) b then (p:ℝ) * markedCost p q a u (next i u) b else 0

theorem outside_support {q : Node} {a u b : Point} {i : Dir} (p : unitInterval)
    (hn : ¬allowed q a u (next i u) b) : link p q a i u b = 0 := by
  let v := next i u
  let E := attach q u v b
  have hi {w : Config} (hw : w ∈ E) :
      u = q.origin ∧ q.old = ∅ ∧ a ≠ q.origin := by
    obtain ⟨ho,he,hv,ht⟩ := hw
    have hh : b ≠ v := by
      rintro rfl
      exact ht.elim hv (fun h => he (q.includes ⟨v,h,by simp⟩))
    have hu : u = q.origin := Classical.byContradiction fun h => hn ⟨he,hh,.inl h⟩
    have hx := ho.resolve_right (not_not.mpr hu)
    exact ⟨hu,hx,fun h => hn ⟨he,hh,.inr ⟨hx,h⟩⟩⟩
  by_cases ho : q.old = ∅
  · have hs : E ∩ stop q.block {a} q.origin u = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro w ⟨h,h'⟩
      obtain ⟨he,_,ha⟩ := hi h
      exact (h'.1.2.resolve_left (by simpa using ha.symm)) (by rw [he])
    change (p:ℝ)*(if q.old = ∅ then (law p).real (E ∩ stop q.block {a} q.origin u)
      else jointPrice p q u a E) = _
    rw [ite_eq_left ho,hs,measureReal_empty,mul_zero]
  have he : E = ∅ := Set.eq_empty_of_forall_notMem fun _ h => ho (hi h).2.1
  change (p:ℝ)*(if q.old = ∅ then (law p).real (E ∩ stop q.block {a} q.origin u)
      else jointPrice p q u a E) = _
  simp [ho,he,jointPrice]

theorem link_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (q : Node) (a : Point) (i : Dir) (u b : Point) :
    link p q a i u b ≤ upperLink p q a i u b := by
  unfold upperLink
  split
  · exact mul_le_mul_of_nonneg_left (transition_cost hp hb _ _ _ _ _) p.property.1
  exact (outside_support p (by assumption)).le

def products (p : unitInterval) (V : Finset Point) : ℕ → Node → Point → Point → ℝ
  | 0, q, a, y => lastCost p (tagged q a) y a
  | n+1, q, a, y => ∑ i, ∑ u ∈ V, ∑ b ∈ V, upperLink p q a i u b *
      products p V n (incoming i u) b y

theorem products_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (V : Finset Point) (n : ℕ) (q : Node) (a y : Point) :
    propagate p V n q a y ≤ products p V n q a y := by
  induction n generalizing q a with
  | zero => exact le_rfl
  | succ n ih =>
    rw [propagate,products]
    refine sum_le_sum fun i _ => sum_le_sum fun u _ => sum_le_sum fun b _ => ?_
    have he := link_le hp hb q a i u b
    exact mul_le_mul he (ih _ _) (propagate_nn _ _ _ _ _ _) ((link_nn _ _ _ _ _ _).trans he)

end C710.NoBLE.Directed.Spatial.Cut.Strip
