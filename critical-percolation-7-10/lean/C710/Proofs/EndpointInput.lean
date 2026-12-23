module

public import C710.Proofs.JetLimit

@[expose] public section


/-! Endpoint Fourier data, constructed both for the critical quotient
and the finite reference walk. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ}

def order (d : ℕ) : ℝ := ((d - 2 : ℕ) : ℝ)

theorem order_eq (hd : 7 ≤ d) : order d = (d:ℝ)-2 := by
  simp [order,Nat.cast_sub (show 2 ≤ d by omega)]

theorem order_lower (hd : 7 ≤ d) : 9/2 ≤ order d := by
  rw [order_eq hd]
  linarith [show (7:ℝ) ≤ d by exact_mod_cast hd]

@[simp] theorem ceiling (d : ℕ) : ⌈order d⌉₊ = d-2 := Nat.ceil_natCast _

/-- D11 and D12, lines 391–401. Data of either member of the matched pair. -/
structure Input (N F : Site d → ℝ) (a c : ℝ) : Prop where
  mn : Moment N (9/4) 1
  mf : Moment F (9/4) 1
  wn : weightedLp N (order d)
  wf : weightedLp F (order d)
  even : ∀ x, F (-x) = F x
  quad : ∀ k, HasSum (fun x => F x * Symbol.phase k x ^ 2) (-2*c * frequencyNorm k ^ 2)
  mass : fourier N 0 = (a : ℂ)
  zero : fourier F 0 = 0
  gap : ∃ b : ℝ, 0 < b ∧ ∀ k ∈ torusBox d, b * frequencyNorm k ^ 2 ≤ (fourier F k).re

/-- D11, lines 391–396. Signed permutation invariance supplies the
required second moments for both kernels in the critical comparison. -/
theorem Input.of_iso (mn : Moment N (9/4) 1) (mf : Moment F (9/4) 1)
    (wn : weightedLp N (order d)) (wf : weightedLp F (order d)) (hi : Isotropic F)
    (mass : fourier N 0 = (a : ℂ)) (zero : fourier F 0 = 0)
    (trace : (∑' x, F x * euclidean x ^ 2) / d = -2 * c)
    (gap : ∃ b : ℝ, 0 < b ∧ ∀ k ∈ torusBox d, b * frequencyNorm k ^ 2 ≤ (fourier F k).re) :
    Input N F a c :=
  ⟨mn,mf,wn,wf,hi.even,fun k => by rw [← trace]; exact phase_moment mf hi k,mass,zero,gap⟩

def entries (f : Site d → ℝ) (i : Fin d) (g : Family d) (k : Frequency d) (j : ℕ) :=
  if j ≤ 2 then raw f i k j else g j k

def approx (N F : Site d → ℝ) (i : Fin d) (L : ℝ) (j : ℕ) :=
  directional i (clipped N F (cutoff d) L) j

def limit (N F : Site d → ℝ) (i : Fin d) (L : ℕ → ℝ) (j : ℕ) (k : Frequency d) :=
  limUnder atTop fun n => approx N F i (L n) j k

/-- D12, lines 399–401. At a fixed point outside the shrinking cutoff
the actual unscaled jets satisfy the triangular quotient equations. -/
theorem equation {L : ℝ} (hL : 1 ≤ L) (hg : Gap F L b) (hk : k ∈ torusBox d)
    (hr : 2 < L * frequencyNorm k) (i : Fin d) (j : ℕ) :
    poly N i j L k = Jet.convolution (fun l => approx N F i L l k)
      (fun l => poly F i l L k) j := by
  let U := clipped N F (cutoff d) L
  have hn : truncated F L k ≠ 0 := by
    have ht : 1/L ≤ frequencyNorm k := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have h₀ : 0 < frequencyNorm k := lt_of_lt_of_le (by positivity) ht
    intro he
    have h := hg.2 k hk ht
    rw [he,Complex.zero_re] at h
    exact (mul_pos hg.1 (pow_pos h₀ _)).not_ge h
  have hh : Tendsto (fun t : ℝ => k + Pi.single i t) (𝓝 0) (𝓝 k) := by
    simpa only [Pi.single_zero,add_zero] using (path_smooth i k).continuous.tendsto 0
  have he : Jet.line i k (truncated N L) =ᶠ[𝓝 0]
      Jet.line i k U * Jet.line i k (truncated F L) := by
    filter_upwards [(outside hL hk hr).comp_tendsto hh,
      hh.eventually ((trunc_smooth F L).continuous.continuousAt.eventually_ne hn)] with t ht ht'
    simp only [Function.comp_apply,mask] at ht
    simp only [Pi.mul_apply,Jet.line,U,clipped,ht,one_mul,div_mul_cancel₀ _ ht']
  have hV (f : Site d → ℝ) (l : ℕ) :
      iteratedDeriv l (Jet.line i k (truncated f L)) 0 = poly f i l L k := by
    unfold Jet.line truncated
    rw [series_derivative]
    simp [poly]
  rw [← hV,he.iteratedDeriv_eq,iteratedDeriv_mul
    ((line_smooth (clip_smooth hL hg N) i k).of_le (by simp)).contDiffAt
    ((line_smooth (trunc_smooth F L) i k).of_le (by simp)).contDiffAt]
  simp only [hV,at_zero (clip_smooth hL hg N),Jet.convolution,approx]

end C710.Deconvolution.Endpt
