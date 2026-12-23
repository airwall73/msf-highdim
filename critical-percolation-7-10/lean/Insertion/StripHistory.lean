module

public import Insertion.StripRotate

@[expose] public section


/-! M14–M19, lines 1558–1575. Sum over all remaining cuts starting
from a fixed node. This exposes the first transition even at high
orders, and preserves its actual cluster and outgoing direction. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def future (p : unitInterval) : ℕ → Node → Point → ℝ
  | 0, q, y => X p q y
  | n+1, q, y => ∑' k, P p q k * future p n (after q k) y

theorem future_nn (p : unitInterval) (n : ℕ) (q : Node) : 0 ≤ future p n q := by
  induction n generalizing q with
  | zero => exact fun _ => measureReal_nonneg
  | succ n ih =>
    exact fun y => tsum_nonneg fun k => mul_nonneg (weight_nonneg _ _ _ _ _) (ih _ y)

def descendants (hp : p < pc nnSteps) (n : ℕ) (b : Batch p) : Batch p :=
  (fun c : Batch p => c.grow hp)^[n] b

theorem history_sum (hp : p < pc nnSteps) (n : ℕ) (b : Batch p) (y : Point) :
    HasSum (fun a => b.w a * future p n (b.state a) y) ((descendants hp n b).stopAt y) := by
  induction n generalizing b with
  | zero => exact (b.stop_sum y).hasSum
  | succ n ih =>
    have hs := ih (b.grow hp)
    change HasSum (fun t : b.path × Index =>
      b.w t.1 * P p (b.state t.1) t.2 * future p n (after (b.state t.1) t.2) y)
      ((descendants hp n (b.grow hp)).stopAt y) at hs
    have ht := hs.summable.prod.hasSum
    rw [← hs.summable.tsum_prod,hs.tsum_eq] at ht
    refine ht.congr_fun fun a => ?_
    simp only [future,mul_assoc,tsum_mul_left]

theorem future_sum (hp : p < pc nnSteps) (n : ℕ) (q : Node) (y : Point) :
    Summable (fun k => P p q k * future p n (after q k) y) := by
  have ht := (history_sum hp n ((Batch.singleton p q).grow hp) y).summable
  simpa only [Function.comp_def,Batch.grow,Batch.singleton,one_mul] using!
    ht.comp_injective (i:=fun k : Index => ((),k)) (fun _ _ h => by simpa using h)

theorem future_state (hp : p < pc nnSteps) (n : ℕ) (q : Node) (y : Point) :
    (descendants hp n (Batch.singleton p q)).stopAt y = future p n q y := by
  rw [← (history_sum hp n _ _).tsum_eq]
  simp [Batch.singleton]

theorem future_add (hp : p < pc nnSteps) (n : ℕ) (b c : Batch p) (y : Point) :
    (descendants hp n (b.together c)).stopAt y =
      (descendants hp n b).stopAt y + (descendants hp n c).stopAt y := by
  rw [← (history_sum hp n _ _).tsum_eq,← (history_sum hp n _ _).tsum_eq,
    ← (history_sum hp n _ _).tsum_eq]
  exact Summable.tsum_sum (f:=fun a : b.path ⊕ c.path =>
    (Sum.elim b.w c.w a) * future p n (Sum.elim b.state c.state a) y)
    (history_sum hp n b y).summable (history_sum hp n c y).summable
end C710.NoBLE.Directed.Spatial.Cut.Strip
