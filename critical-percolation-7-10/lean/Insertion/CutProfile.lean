module

public import Insertion.CutDirection

@[expose] public section


/-! M21–M23, lines 1577–1584. Recursion for the spatial block masses and second moments. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

structure Figures where
  X : ℝ
  I : ℝ
  X' : ℝ
  I₀ : ℝ
  Ie : ℝ

namespace Figures
variable (d : Figures) (p : unitInterval)

def L := mu p + (p:ℝ)*d.X
def T := (p:ℝ)*d.X'
def q := ratio p d.I
def slope := (20 * (p:ℝ) * (d.Ie + mu p*d.I₀) / (1-mu p^2)) / d.q p
def value (n : ℕ) (m : ℝ) := m*(d.q p)^n
def trace (n : ℕ) (m t : ℝ) := (t+(n:ℝ)*d.slope p*m)*(d.q p)^n

theorem after_mass (n : ℕ) (m : ℝ) :
    (p:ℝ)*d.I*(20*d.value p n m)/(1-mu p) = d.value p (n+1) m := by
  unfold value q ratio
  rw [pow_succ]
  ring

theorem after_trace (hp : p < pc nnSteps) (h : 0 < d.q p) (n : ℕ) (m t : ℝ) :
    ((p:ℝ)*d.Ie*(20*d.value p n m)+(p:ℝ)*d.I*(20*d.trace p n m t)+mu p*
      ((p:ℝ)*d.I₀*(20*d.value p n m)+(p:ℝ)*d.I*(20*d.trace p n m t))) /
          (1-mu p^2) = d.trace p (n+1) m t := by
  have hu : 1 - mu p ≠ 0 := by
    intro he
    simp [q,ratio,he] at h
  have hv : 1 - mu p^2 ≠ 0 := by
    obtain ⟨hl,hh⟩ := mu_range hp
    nlinarith
  unfold trace value
  rw [pow_succ,Nat.cast_succ]
  have hs : d.slope p * d.q p = 20*(p:ℝ)*(d.Ie + mu p*d.I₀)/(1-mu p^2) :=
    div_mul_cancel₀ _ h.ne'
  have he : (1+mu p)*((p:ℝ)*d.I*20)/(1-mu p^2) = d.q p := by
    unfold q ratio
    field_simp
    ring
  calc
    _ = (((1+mu p)*((p:ℝ)*d.I*20)/(1-mu p^2)) * (t + n*d.slope p*m) +
        20*(p:ℝ)*(d.Ie + mu p*d.I₀)/(1-mu p^2)*m) * (d.q p)^n := by ring
    _ = _ := by rw [he,← hs]; ring

end Figures

structure Control (p : unitInterval) (b : Coefficients) (d : Figures) : Prop where
  pos : 0 < d.q p
  small : d.q p < 1
  lead : ∃ f, Charge f (d.L p) (d.T p) ∧ ∀ i x, |(Spatial.lead p b i).fn x| ≤ f.fn x
  directed : Both b.directed d.I d.I₀ d.Ie
  pi : ∃ r, Both r ((p:ℝ)*d.I) ((p:ℝ)*d.I₀) ((p:ℝ)*d.Ie) ∧
    ∀ i j x, |(b.pi i j).fn x| ≤ (r i).fn x

variable {p : unitInterval} {b : Coefficients} {d : Figures} {v : Family} {a t u : ℝ}

def iter (p : unitInterval) (b : Coefficients) (v : Family) (n : ℕ) :=
  (step p b)^[n] (inverse p v)

theorem iter_symm (hb : ∀ g : Motion, g.Rotates b)
    (hv : ∀ g : Motion, g.EqualV v v) (p : unitInterval) (n : ℕ) :
    Symmetric (allDir (iter p b v n)) :=
  all_symmetric fun g => (hb g).iter (hv g) p n

theorem Control.iterated (hc : Control p b d) (hp : p < pc nnSteps)
    (hb : ∀ g : Motion, g.Rotates b) (hv : ∀ g : Motion, g.EqualV v v)
    (h : Both v a t u) (n : ℕ) (i : Dir) :
    Charge (iter p b v n i) (d.value p n (a/(1-mu p)))
      (d.trace p n (a/(1-mu p)) ((u+mu p*t)/(1-mu p^2))) := by
  induction n generalizing i with
  | zero =>
    simpa only [iter,Function.iterate_zero_apply,Figures.value,Figures.trace,Nat.cast_zero,
      pow_zero,mul_one,zero_mul,add_zero] using h.inv hp i
  | succ n ih =>
    obtain ⟨r,hr,hd⟩ := hc.pi
    have he := (transfer_charge hr hd ih (iter_symm hb hv p n)).inv hp i
    rw [d.after_mass,d.after_trace p hp hc.pos] at he
    rw [iter,Function.iterate_succ_apply']
    exact he

theorem Control.converted (hc : Control p b d) (hp : p < pc nnSteps)
    (hb : ∀ g : Motion, g.Rotates b) (hv : ∀ g : Motion, g.EqualV v v)
    (h : Both v a t u) (n : ℕ) :
    Charge (output p b n v) (d.L p*(20*d.value p n (a/(1-mu p))))
      (d.T p*(20*d.value p n (a/(1-mu p))) +
        d.L p*(20*d.trace p n (a/(1-mu p)) ((u+mu p*t)/(1-mu p^2)))) := by
  obtain ⟨f,hf,hm⟩ := hc.lead
  apply (hf.prod (all_size (hc.iterated hp hb hv h n)) (iter_symm hb hv p n)).mono
  exact fun x => (major hm x).trans (le_abs_self _)

end Cut

end C710.NoBLE.Directed.Spatial
