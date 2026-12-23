module

public import Insertion.CutInitial

@[expose] public section


/-! N29, line 749. Iterate the positive cutting measure on finite histories. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval}

structure Batch (p : unitInterval) where
  path : Type
  w : path → ℝ
  state : path → Node
  pos : ∀ a, 0 ≤ w a
  sum : Summable w

namespace Batch

variable (b : Batch p)

theorem joint {β : Type} {f : b.path → β → ℝ} {M : ℝ} (hn : ∀ a j, 0 ≤ f a j)
    (hs : ∀ a, Summable (f a) ∧ (∑' j, f a j) ≤ M) :
    Summable fun t : b.path × β => b.w t.1 * f t.1 t.2 := by
  apply (summable_prod_of_nonneg (f:=fun t : b.path × β => b.w t.1 * f t.1 t.2) (fun t => mul_nonneg (b.pos t.1) (hn t.1 t.2))).mpr
  refine ⟨fun a => (hs a).1.mul_left (b.w a),(b.sum.mul_right M).of_nonneg_of_le
    (fun a => tsum_nonneg fun j => mul_nonneg (b.pos a) (hn a j)) ?_⟩
  intro a
  change (∑' j, b.w a * f a j) ≤ b.w a * M
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hs a).2 (b.pos a)

theorem expand_sum (hp : p < pc nnSteps) :
    Summable fun t : b.path × Index => b.w t.1 * P p (b.state t.1) t.2 :=
  b.joint (f:=fun a => P p (b.state a)) (M:=20*((p:ℝ)*chi p))
    (fun a => weight_nonneg (b.state a).block (b.state a).via (b.state a).origin p)
    (fun a => weight_sum (b.state a).block (b.state a).via (b.state a).origin hp)

def grow (hp : p < pc nnSteps) : Batch p where
  path := b.path × Index
  w t := b.w t.1 * P p (b.state t.1) t.2
  state t := after (b.state t.1) t.2
  pos t := mul_nonneg (b.pos t.1) (weight_nonneg _ _ _ _ _)
  sum := b.expand_sum hp

def singleton (p : unitInterval) (q : Node) : Batch p :=
  ⟨Unit,fun _ => 1, fun _ => q,fun _ => zero_le_one,(hasSum_fintype _).summable⟩

def extra (hp : p < pc nnSteps) (i : Dir) : Batch p :=
  ⟨Cluster,zeroCut p (rev i),fun C => after root (rev i,0,C),
    fun _ => weight_nonneg _ _ _ _ _,(zero_sum hp (rev i)).summable⟩

def together (c : Batch p) : Batch p where
  path := b.path ⊕ c.path
  w := Sum.elim b.w c.w
  state := Sum.elim b.state c.state
  pos := by rintro (a|a); exact b.pos a; exact c.pos a
  sum := Summable.sum (Sum.elim b.w c.w) b.sum c.sum

theorem bounded {f : b.path → ℝ} (hl : ∀ a, 0 ≤ f a) (hu : ∀ a, f a ≤ 1) :
    Summable (fun a => b.w a * f a) :=
  b.sum.of_nonneg_of_le (fun a => mul_nonneg (b.pos a) (hl a))
    fun a => mul_le_of_le_one_right (b.pos a) (hu a)

def rem (y : Point) := ∑' a, b.w a * G p (b.state a) y

theorem rem_sum (y : Point) :
    Summable fun a => b.w a * G p (b.state a) y :=
  b.bounded (fun _ => measureReal_nonneg) fun _ =>
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem rem_nn (y : Point) : 0 ≤ b.rem y :=
  tsum_nonneg fun a => mul_nonneg (b.pos a) measureReal_nonneg

theorem together_rem (c : Batch p) (y : Point) :
    (b.together c).rem y = b.rem y + c.rem y := by
  exact Summable.tsum_sum (f:=fun a : b.path ⊕ c.path =>
    (Sum.elim b.w c.w a) * G p (Sum.elim b.state c.state a) y) (b.rem_sum y) (c.rem_sum y)

theorem single_rem (p : unitInterval) (q : Node) (y : Point) :
    (singleton p q).rem y = G p q y := by
  simp [rem,singleton]

end Batch

end Cut

end C710.NoBLE.Directed.Spatial
