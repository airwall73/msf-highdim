module

public import Insertion.MarkedLap
public import Insertion.MarkedModes

@[expose] public section


/-! N24, lines 707–726. Integrate the four terms against the orbit mode. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol MeasureTheory Inversion

open NoBLE.Finite (val)

structure Charge where
  fn : Wave → ℝ
  value : ℝ
  valid : Integrable fn (torusMeasure 10)
  exactness : (∫ k, fn k ∂torusMeasure 10) = value

def Charge.add (u v : Charge) : Charge :=
  ⟨fun k => u.fn k + v.fn k, u.value+v.value,u.valid.add v.valid,
    by rw [integral_add u.valid v.valid,u.exactness,v.exactness]⟩

def Charge.scale (c : ℝ) (u : Charge) : Charge :=
  ⟨fun k => c*u.fn k,c*u.value,u.valid.const_mul c,by rw [integral_const_mul,u.exactness]⟩

def pay (n : ℕ) (hn : 2*n < 10) (l : ℕ) (x : Point) : Charge :=
  ⟨envelopeTerm n l x,cost n l x,envelope_integrable hn l x,rfl⟩

def total (j : Fin 5) (n l : ℕ) (x : Point) (hn : n ≤ 1) : Charge :=
  let g := gamma j
  let b := params j
  let D := val b.D
  let E := val b.E
  let r := pay (n+1) (by omega) (l+1) x
  let s := pay (n+2) (by omega) (l+1) x
  let t := pay (n+3) (by omega) (l+1) x
  let a := pay (n+3) (by omega) (l+2) x
  let v := pay (n+1) (by omega) l x
  let w := pay (n+2) (by omega) l x
  let wt := (((s.scale (val b.A)).add (a.scale (val b.B))).add (t.scale (val b.C))).scale (g^(n+1))
  let line₁ := (wt.scale 2).add (s.scale (g^(n+2)))
  let line₂ := (((r.scale (D^2)).add (s.scale (2*D*E))).add (t.scale (E^2))).scale (2/5*g^n)
  let line₃ := ((v.scale D).add (w.scale E)).scale (4/5*g^(n+1))
  (line₁.add line₂).add line₃

theorem value_eq (j : Fin 5) (n l : ℕ) (x : Point) (hn : n ≤ 1) :
    (total j n l x hn).value = productBound j n l x := rfl

theorem gradient_cancel (D E y z : ℝ) (hy : y*z = 1) :
    (D*y+E*y^2)^2*z = D^2*y + 2*D*E*y^2 + E^2*y^3 ∧
    (D*y+E*y^2)*z = D+E*y := by
  constructor
  · linear_combination y*(D+E*y)^2*hy
  linear_combination (D+E*y)*hy

set_option maxHeartbeats 720000 in
theorem expand_price (j : Fin 5) (n l : ℕ) (x : Point) (hn : n ≤ 1)
    (k : Wave) (hk : 0 < 1-stepSymbol nnSteps k) :
    price j k * ((gamma j)^n * envelopeTerm n l x k) = (total j n l x hn).fn k := by
  obtain ⟨h₁,h₂⟩ := gradient_cancel (val (params j).D) (val (params j).E)
    (green k) _ (inv_mul_cancel₀ hk.ne' : green k*(1-stepSymbol nnSteps k) = 1)
  simp only [price,gradPrice,mul_assoc (4/5*_ : ℝ) _ (1-stepSymbol nnSteps k),
    mul_assoc (2/5 : ℝ) _ (1-stepSymbol nnSteps k),h₁,h₂]
  simp only [lapPrice,total,Charge.add,Charge.scale,pay,envelopeTerm,density,green,pow_add]
  ring

open Torus
open scoped ENNReal
attribute [local irreducible] Orbit.sites

variable {j : Fin 5} {p : unitInterval}

theorem integrate (hp : p < pc nnSteps) (hf : F2 p ≤ outer j)
    (h : ∀ k ∈ torusBox 10, k ≠ 0 → |(fourier (weighted (line p)) k).re| ≤ price j k)
    (n l : ℕ) (x : Point) (hn : n ≤ 1) :
    markedRate p n l x ≤ ENNReal.ofReal (productBound j n l x) := by
  rw [marked_modes hp,← value_eq j n l x hn,← (total j n l x hn).exactness]
  apply ENNReal.ofReal_le_ofReal
  apply integral_mono_ae _ (total j n l x hn).valid
  · filter_upwards [almost_everywhere_box 10 (by decide)] with k hk
    have hd := h k hk.1 hk.2
    have hm := mode_ceiling hp hf n l x k hk.1 hk.2
    refine (le_abs_self _).trans ?_
    rw [mul_assoc,abs_mul]
    exact (mul_le_mul hd hm (abs_nonneg _) ((abs_nonneg _).trans hd)).trans_eq
      (expand_price j n l x hn k (gap_pos nn.finite unit_mem hk.1 hk.2))
  have hh := Complex.continuous_re.comp (continuous_fourier (weighted_line hp))
  have hτ := Complex.continuous_re.comp (continuous_fourier (Bootstrap.nn_sum hp))
  have hj := step_continuous nn.finite
  exact integrable_continuous ((hh.mul ((hτ.pow n).mul (hj.pow l))).mul (mode_continuous x))

end C710.Continuation.Derivative
