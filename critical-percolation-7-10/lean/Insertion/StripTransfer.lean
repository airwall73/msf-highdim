module

public import Insertion.StripFinite
public import Insertion.StripLink

@[expose] public section


/-! M14–M19 (1558–1575). A positive recurrence indexed by the
incoming direction, the deleted vertex and a single marked vertex.
There is no cluster index in the recurrence or its transition. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped Classical

def incoming (i : Dir) (u : Point) : Node := after root (i,u,∅)

def propagate (p : unitInterval) (V : Finset Point) : ℕ → Node → Point → Point → ℝ
  | 0, q, a, y => lastCost p (tagged q a) y a
  | n+1, q, a, y => ∑ i, ∑ u ∈ V, ∑ b ∈ V, link p q a i u b *
      propagate p V n (incoming i u) b y

theorem propagate_nn (p : unitInterval) (V : Finset Point) (n : ℕ) (q : Node) (a y : Point) :
    0 ≤ propagate p V n q a y := by
  induction n generalizing q a with
  | zero =>
    exact add_nonneg (mul_nonneg (res_nn _ _ _ _) measureReal_nonneg)
      (div_nonneg (tsum_nonneg (fork_nn _ _ _ _)) (by norm_num))
  | succ n ih =>
    rw [propagate]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (link_nn _ _ _ _ _ _) (ih _ _)

theorem erase_via (p : unitInterval) (V : Finset Point) (n : ℕ) (q : Node)
    (i : Dir) (u : Point) (C : Cluster) (a y : Point) :
    propagate p V n (after q (i,u,C)) a y = propagate p V n (incoming i u) a y := by
  cases n <;> rw [propagate,propagate] <;> rfl

theorem cost_mono (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2) (q : Node)
    {A : Finset Point} (hA : q.via = (A:Vert)) (y : Point) :
    X p q y ≤ ∑ a ∈ A, lastCost p (tagged q a) y a := by
  apply (node_le hp hb _ _ hA).trans
  refine sum_le_sum fun a ha => add_le_add le_rfl (div_le_div_of_nonneg_right
    ((fork_sum hp q y a).tsum_le_tsum ?_ (fork_sum hp (tagged q a) y a)) (by norm_num))
  intro v
  have hh : a ∈ q.via := by rw [hA]; exact ha
  by_cases h : y ∉ q.via ∧ v ∉ q.via ∧ v ≠ y
  · have ht : y ∉ (tagged q a).via ∧ v ∉ (tagged q a).via ∧ v ≠ y :=
      ⟨fun e => h.1 (Set.mem_singleton_iff.mp e ▸ hh),
       fun e => h.2.1 (Set.mem_singleton_iff.mp e ▸ hh), h.2.2⟩
    unfold forkTerm
    simp only [ite_eq_left h,ite_eq_left ht]
    exact le_rfl
  rw [show forkTerm p q y a v = 0 by simp [forkTerm,h]]
  exact fork_nn _ _ _ _ _

variable {V : Finset Point} {n : ℕ} {y : Point}

def dominated (p : unitInterval) (V : Finset Point) (n : ℕ) (y : Point) :=
  ∀ q : Node, admissibleNode q → q.old ⊆ (V:Vert) →
    ∀ A : Finset Point, q.via = (A:Vert) →
      trunc p V n q y ≤ ∑ a ∈ A, propagate p V n q a y

theorem pass_bond (hp : p < pc nnSteps) (ih : dominated p V n y)
    {q : Node} (hq : admissibleNode q) (ho : q.old ⊆ (V:Vert))
    {A : Finset Point} (hA : q.via = (A:Vert)) (i : Dir) {u : Point} (hu : u ∈ V) :
    (∑ C ∈ V.powerset, P p q (i,u,C) * trunc p V n (after q (i,u,C)) y) ≤
      ∑ a ∈ A, ∑ b ∈ V, link p q a i u b * propagate p V n (incoming i u) b y := by
  let F := fun b => propagate p V n (incoming i u) b y
  calc
    _ ≤ ∑ C ∈ V.powerset, ∑ b ∈ V,
        (if b ∈ (C : Vert) ∪ q.old then P p q (i,u,C) else 0)*F b := by
      refine sum_le_sum fun C hC => ?_
      by_cases hn : P p q (i,u,C) = 0
      · simp [hn]
      let B := V.filter fun b => b ∈ (C:Vert) ∪ q.old
      have he : (after q (i,u,C)).via = (B:Vert) := by
        change (C:Vert) ∪ q.old = _
        ext b
        simp only [B,mem_coe,mem_filter]
        exact ⟨fun h => ⟨h.elim (fun t => mem_powerset.mp hC t) (fun t => ho t),h⟩,And.right⟩
      have ht := ih _ (after_valid q (i,u,C) hn) (Set.singleton_subset_iff.mpr hu) B he
      apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ P p q (i,u,C) from
        weight_nonneg _ _ _ _ _)).trans_eq
      simp only [mul_sum,erase_via,B,sum_filter,ite_mul,mul_ite,zero_mul,mul_zero,F]
    _ ≤ _ := by
      rw [sum_comm,sum_comm (s:=A)]
      refine sum_le_sum fun b _ => ?_
      rw [← sum_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right (links hp hq hA i u b V.powerset) (propagate_nn _ _ _ _ _ _)

theorem dominate (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (V : Finset Point) (n : ℕ) (y : Point) : dominated p V n y := by
  induction n with
  | zero => exact fun q _ _ A hA => cost_mono hp hb q hA y
  | succ n ih =>
    intro q hq ho A hA
    simp only [trunc,indices,sum_product,propagate]
    rw [sum_comm (s:=A)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s:=A)]
    exact sum_le_sum fun u hu => pass_bond hp ih hq ho hA i hu

end C710.NoBLE.Directed.Spatial.Cut.Strip
