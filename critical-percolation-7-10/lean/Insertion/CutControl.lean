module

public import Insertion.CutDiagrams
public import Insertion.CutSeries

@[expose] public section


/-! M21, lines 1577–1584. Dominate the directional terms by the five summed positive columns. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6} {d : Figures}

theorem Diagrams.controls (h : Diagrams hp j d) (a : Bounds p (actual hp) (3/500))
    (hr : Range p) : Control p a.full d := by
  have hm := mu_positive hp hr.lo
  refine ⟨(h.q_range hr).1,(h.q_range hr).2,?_,h.directed a,?_⟩
  · let f := positiveSum _ h.root.mass
    have hf : Charge f d.X d.X' := ⟨pos_size _,h.square.paid _⟩
    refine ⟨(K.scale (mu p) (K.delta 1)).add (K.scale (p:ℝ) f),?_,?_⟩
    · simpa only [Figures.L,Figures.T,mul_one,mul_zero,zero_add] using
        (delta_charge.smul hm.le).plus (hf.smul hr.lo.le)
    intro i x
    have ht : |(a.full.psi i).fn x| ≤ (p:ℝ)/mu p * f.fn x :=
      bound_sum h.root.mass (a.psi i).choose_spec.joint (fun n => psi_le hp hm n i) x
    have he : |(K.delta 1).fn x| = (K.delta 1).fn x :=
      abs_of_nonneg (by unfold K.delta atom; dsimp; split <;> norm_num)
    change |mu p * ((K.delta 1).fn x + (a.full.psi i).fn x)| ≤ mu p * (K.delta 1).fn x + (p:ℝ) * f.fn x
    rw [abs_mul,abs_of_pos hm]
    apply (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add he.le ht)) hm.le).trans_eq
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hm.ne']
  · refine ⟨fun i => K.scale (p:ℝ) (h.majorant i),⟨fun i =>
      (h.both.here i).smul hr.lo.le,fun i => (h.both.moved i).smul hr.lo.le⟩,?_⟩
    intro i k x
    have hc := bound_sum (v:=fun n => (actual hp n).pi i k) (c:=(p:ℝ))
      (h.branch i).mass (a.pi i k).joint (fun n => pi_le hp n i k) x
    exact hc

namespace Figures
variable (d : Figures) (p : unitInterval)

def massSeries (a : ℝ) : Series := ⟨d.L p*(20*(a/(1-mu p))),0⟩

def momentSeries (a t u : ℝ) : Series :=
  ⟨d.T p*(20*(a/(1-mu p))) + d.L p*(20*((u+mu p*t)/(1-mu p^2))),
    d.L p*(20*(d.slope p*(a/(1-mu p))))⟩

def radius := d.massSeries p d.I
def phi := d.momentSeries p d.I d.I₀ d.Ie
def den := d.momentSeries p 1 0 1

theorem charges {b : Coefficients} {a t u : ℝ} {v : Family} (hp : p < pc nnSteps)
    (hc : Control p b d) (hb : ∀ g : Motion, g.Rotates b)
    (hv : ∀ g : Motion, g.EqualV v v) (h : Both v a t u) (n : ℕ) :
    Charge (output p b n v) ((d.massSeries p a).term (d.q p) n)
      ((d.momentSeries p a t u).term (d.q p) n) := by
  apply (hc.converted hp hb hv h n).weaken
  · unfold massSeries Series.term value; dsimp; exact le_of_eq (by ring)
  · unfold momentSeries Series.term value trace; dsimp; exact le_of_eq (by ring)

end Figures

end Cut

end C710.NoBLE.Directed.Spatial
