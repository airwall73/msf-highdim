module

public import Insertion.DerivativeBudget
public import Insertion.TraceRemainder

@[expose] public section


/-! N18–N21, lines 664–689. Substitution for the actual two-point function. -/
noncomputable section
namespace C710.Continuation.Derivative
open Orbit Numeric Spectral Criterion Lace Deconvolution Deconvolution.Endpt Symbol MeasureTheory Inversion

open NoBLE.Finite (val)
def green (k : Wave) := (1-stepSymbol nnSteps k)⁻¹

def gradPrice (j : Fin 5) (k : Wave) :=
  val (params j).D * green k + val (params j).E * green k^2

def lapPrice (j : Fin 5) (k : Wave) :=
  val (params j).A*density 1 k + val (params j).B*density 2 k*|stepSymbol nnSteps k| +
    val (params j).C*density 2 k

theorem expand (T U M K a r x y z : ℝ) (hy : y*z = 1) :
    (T+M*(K*y)*(a*x+r)+2/5*((T+M*(K*y)*U)*(K*y))*U*z)*(K*y) =
    (T*K+2/5*T*U*K^2)*y + M*K^2*a*y^2*x + (M*K^2*r+2/5*M*U^2*K^3)*y^2 := by
  linear_combination 2/5*U*K^2*y*(T+M*K*y*U)*hy

theorem substitution (j : Fin 5) (k : Wave) (hk : 0 < 1-stepSymbol nnSteps k) :
    let b := budget j
    let A := fine b.a + fine b.r
    let B := fine b.B
    let M := fine b.M
    let K := fine b.K * green k
    (B+M*K*A)*K ≤ gradPrice j k ∧
    (B+M*K*(fine b.a*|stepSymbol nnSteps k| + fine b.r) +
      2/5*((B+M*K*A)*K)*A*(1-stepSymbol nnSteps k))*K ≤ lapPrice j k := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := cap_check j
  have hg : 0 ≤ green k := (inv_pos.mpr hk).le
  have hy : green k * (1-stepSymbol nnSteps k) = 1 := inv_mul_cancel₀ hk.ne'
  dsimp only
  constructor
  · unfold gradPrice
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right h₄ hg)
      (mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)))
    exact le_of_eq (by ring)
  rw [expand _ _ _ _ _ _ _ _ _ hy]
  simp only [lapPrice,density,pow_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hg)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)) (abs_nonneg _)))
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))

variable {p : unitInterval} {j : Fin 5} {N H : Point → ℝ} {a D M : ℝ}

theorem tau_finite (hp : p < pc nnSteps) : Spectral.Finite (tau nnSteps p) := by
  have ht (x) : |tau nnSteps p x| = tau nnSteps p x := abs_of_nonneg measureReal_nonneg
  simp only [Spectral.Finite,ht]
  exact Bootstrap.weighted_sum hp 2

/-- The outstanding positive spatial prices at lines 664–677, 749–755,
1577–1592. Only sums of spatial coefficients occur in these tests. -/
structure Moments (j : Fin 5) (N H : Point → ℝ) (a D M : ℝ) : Prop where
  phi : TraceCost N (fine (budget j).B)
  linear : |a| ≤ fine (budget j).a
  rest : TraceCost (rem H a) (fine (budget j).r)
  mass : M ≤ fine (budget j).M
  lower : 1 ≤ D*fine (budget j).K

theorem inverse_bound (hs : Signed p N H D M) (h : Moments j N H a D M)
    (k : Wave) (hb : k ∈ torusBox 10) (hk : 0 < 1-stepSymbol nnSteps k) :
    1 ≤ ‖fourier H k‖ * (fine (budget j).K*green k) := by
  have hz : (0:Wave) ∈ torusBox 10 :=
    ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le,fun _ => Real.pi_pos.le⟩
  have ht := (hs.numerator 0 hz).1
  rw [← hs.identity,Lace.fourier_zero (tau nnSteps p),Complex.mul_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re] at ht
  have hp := pos_of_mul_pos_right ht (tsum_nonneg fun _ => measureReal_nonneg)
  have hl : D*(1-stepSymbol nnSteps k) ≤ ‖fourier H k‖ :=
    ((hs.increment le_rfl k hb).trans (sub_le_self _ hp.le)).trans (Complex.re_le_norm _)
  have hg : 0 < green k := inv_pos.mpr hk
  have hc := nnfine (budget j).K
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (mul_nonneg hc hg.le))
  rw [mul_mul_mul_comm,show (1-stepSymbol nnSteps k)*green k = 1 from mul_inv_cancel₀ hk.ne',
    mul_one]
  exact h.lower

theorem estimates (hp : p < pc nnSteps) (hs : Signed p N H D M) (h : Moments j N H a D M)
    (hn : Spectral.Finite N) (hh : Spectral.Finite H) (hin : Isotropic N) (hih : Isotropic H)
    (k : Wave) (hb : k ∈ torusBox 10) (hk0 : k ≠ 0) :
    (Twice.transform (tau_finite hp)).First k (gradPrice j k) ∧
    ‖lap (tau nnSteps p) k‖ ≤ lapPrice j k := by
  have hk := gap_pos nn.finite unit_mem hb hk0
  have hm : ‖fourier N k‖ ≤ fine (budget j).M := by
    rw [← real_fourier hin.even k,Complex.norm_real,Real.norm_eq_abs]
    exact (hs.numerator k hb).2.trans h.mass
  obtain ⟨hr,hl⟩ := remainder hh hih h.linear h.rest k
  obtain ⟨hd,ht⟩ := Twice.quotient (u := Twice.transform (tau_finite hp)) (f := Twice.transform hn)
    (g := Twice.transform hh) hs.identity (add_nonneg (nnfine _) (nnfine _)) (nnfine _) (nnfine _)
    (mul_nonneg (nnfine _) (inv_pos.mpr hk).le) (inverse_bound hs h k hb hk) hm
    (gradient hn hin (h.phi.diagonal hn hin) k) hr (h.phi.lap_le hn k) hl
  obtain ⟨hd',ht'⟩ := substitution j k hk
  exact ⟨fun i => (hd i).trans (mul_le_mul_of_nonneg_right hd' (slope_pos i k)),ht.trans ht'⟩

theorem trace_bound (hp : p < pc nnSteps) (hs : Signed p N H D M) (h : Moments j N H a D M)
    (hn : Spectral.Finite N) (hh : Spectral.Finite H) (hin : Isotropic N) (hih : Isotropic H) :
    TraceBound p (val (params j).A) (val (params j).B) (val (params j).C) := by
  constructor
  intro k hb hk0
  have ht := (estimates hp hs h hn hh hin hih k hb hk0).2
  rw [lap_transform (tau_finite hp),norm_neg] at ht
  exact (Complex.abs_re_le_norm _).trans ht

end C710.Continuation.Derivative
