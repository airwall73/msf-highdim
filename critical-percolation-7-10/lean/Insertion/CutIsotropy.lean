module

public import Insertion.CutInvariant

@[expose] public section


/-! N29, lines 749–755. Isotropy of both scalar conversion series. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

namespace Motion

variable (g : Motion)

variable {g} {p : unitInterval} {b : Coefficients} {v : Family}

theorem Rotates.iter (h : g.Rotates b) (hv : g.EqualV v v) (p : unitInterval) (n : ℕ) :
    g.EqualV ((step p b)^[n] (inverse p v)) ((step p b)^[n] (inverse p v)) := by
  induction n with
  | zero => exact hv.inverse p
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact EqualV.inverse (g:=g)
      (fun i => ((h.pi i).tensor ih).scale (-1)) p

theorem Rotates.out (h : g.Rotates b) (hv : g.EqualV v v) (p : unitInterval) (n : ℕ) :
    g.EqualK (output p b n v) (output p b n v) := by
  have hl : g.EqualV (lead p b) (lead p b) :=
    fun i => ((g.fixed 1).add (h.psi i)).scale (mu p)
  exact hl.tensor (h.iter hv p n)

theorem Rotates.num (h : g.Rotates b) (p : unitInterval) (n : ℕ) :
    g.EqualK (numerator p b n) (numerator p b n) := by
  unfold numerator
  apply EqualK.sub _ (h.out h.directed p n)
  split
  · exact (g.fixed _).add h.xi
  exact g.fixed _

theorem Rotates.den (h : g.Rotates b) (p : unitInterval) (n : ℕ) :
    g.EqualK (denominator p b n) (denominator p b n) := by
  unfold denominator
  have ht : g.EqualV sourceVector sourceVector := fun _ => g.fixed 1
  apply EqualK.sub _ (h.out ht p n)
  split <;> exact g.fixed _

def signed (σ : Equiv.Perm (Fin 10)) (ε : Fin 10 → Bool) : Motion :=
  ⟨move σ ε,nn.invariant σ ε⟩

variable {hp : p < pc nnSteps} {I : ℝ}

theorem numerator_iso (h : Bounds p (actual hp) I) (n : ℕ) :
    Criterion.Isotropic (U h n) :=
  fun σ ε y => let g := signed σ ε; (g.rotates_full h).num p n y

theorem denominator_iso (h : Bounds p (actual hp) I) (n : ℕ) :
    Criterion.Isotropic (V h n) :=
  fun σ ε y => let g := signed σ ε; (g.rotates_full h).den p n y

end Motion

end Cut

end C710.NoBLE.Directed.Spatial
