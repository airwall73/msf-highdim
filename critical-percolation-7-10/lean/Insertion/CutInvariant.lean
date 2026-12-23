module

public import Insertion.CutHistory

@[expose] public section


/-! N29, lines 749 and 1577–1584. Isotropy of the summed coefficients and contraction operations. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

namespace Motion

variable (g : Motion)

variable {p : unitInterval}

def EqualK (f h : K) := ∀ y, h.fn (g.a y) = f.fn y
def EqualV (f h : Family) := ∀ i, g.EqualK (f i) (h (g.dir i))

structure Rotates (b : Coefficients) : Prop where
  xi : g.EqualK b.xi b.xi
  psi : g.EqualV b.psi b.psi
  directed : g.EqualV b.directed b.directed
  pi : ∀ i, g.EqualV (b.pi i) (b.pi (g.dir i))

theorem fixed (a : ℝ) : g.EqualK (K.delta a) (K.delta a) := by
  intro y
  simp only [K.delta,atom,map_eq_zero_iff _ g.a.injective]

theorem fixed_unit (n : ℕ) : g.EqualK (unitAt n) (unitAt n) := by
  unfold unitAt
  split <;> exact g.fixed _

theorem rotates (hp : p < pc nnSteps) (n : ℕ) : g.Rotates (actual hp n) := by
  constructor
  · intro y
    change (-1:ℝ)^n * ((tree hp none n).stopAt (g.a y) - (unitAt n).fn (g.a y)) = _
    rw [(g.root_history hp n).stop,g.fixed_unit n y]
    rfl
  · intro i y
    change (-1:ℝ)^n / mu p * ((tree hp none n).exitAt (g.dir i) (g.a y) -
      mu p * (unitAt n).fn (g.a y)) = _
    rw [(g.root_history hp n).exit,g.fixed_unit n y]
    rfl
  · intro i y
    exact congrArg (((-1:ℝ)^n) * ·) ((g.branch_history hp i n).stop y)
  · intro i j y
    exact congrArg (((-1:ℝ)^n) * ·) ((g.branch_history hp i n).exit j y)

theorem rotates_full {hp : p < pc nnSteps} {I : ℝ} (h : Bounds p (actual hp) I) :
    g.Rotates h.full :=
  ⟨fun y => tsum_congr fun n => (g.rotates hp n).xi y,
    fun i y => tsum_congr fun n => (g.rotates hp n).psi i y,
    fun i y => tsum_congr fun n => (g.rotates hp n).directed i y,
    fun i j y => tsum_congr fun n => (g.rotates hp n).pi i j y⟩

variable {g} {f f' h h' : K} {v v' w w' : Family}

theorem EqualK.add (hf : g.EqualK f f') (hh : g.EqualK h h') :
    g.EqualK (f.add h) (f'.add h') := fun x => congrArg₂ (·+·) (hf x) (hh x)

theorem EqualK.sub (hf : g.EqualK f f') (hh : g.EqualK h h') :
    g.EqualK (f.sub h) (f'.sub h') := fun x => congrArg₂ (·-·) (hf x) (hh x)

theorem EqualK.scale (hf : g.EqualK f f') (a : ℝ) :
    g.EqualK (K.scale a f) (K.scale a f') := fun x => congrArg (a * ·) (hf x)

theorem EqualK.prod (hf : g.EqualK f f') (hh : g.EqualK h h') :
    g.EqualK (f.prod h) (f'.prod h') := by
  intro x
  change (∑' y, f'.fn y * h'.fn (g.a x-y)) = ∑' y, f.fn y * h.fn (x-y)
  rw [← g.a.toEquiv.tsum_eq]
  refine tsum_congr fun y => ?_
  change f'.fn (g.a y) * h'.fn (g.a x - g.a y) = _
  rw [← map_sub,hf,hh]

theorem EqualV.tensor (hv : g.EqualV v v') (hw : g.EqualV w w') :
    g.EqualK (Spatial.tensor v w) (Spatial.tensor v' w') := by
  intro x
  change (∑ i, ((v' i).prod (w' i)).fn (g.a x)) = ∑ i, ((v i).prod (w i)).fn x
  rw [← Equiv.sum_comp g.dir]
  exact sum_congr rfl fun i _ => ((hv i).prod (hw i)) x

theorem EqualV.inverse (hv : g.EqualV v v') (p : unitInterval) :
    g.EqualV (Spatial.inverse p v) (Spatial.inverse p v') := by
  intro i
  have h : g.EqualK (K.push (rev i) (v i)) (K.push (rev (g.dir i)) (v' (g.dir i))) := by
    intro x
    rw [← g.reverse]
    simp only [K.push,g.aligned,← map_sub]
    exact hv i _
  have r := hv (rev i)
  rw [g.reverse] at r
  exact (h.sub (r.scale (mu p))).scale _

end Motion

end Cut

end C710.NoBLE.Directed.Spatial
