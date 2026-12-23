module

public import C710.Proofs.NearestFourier
public import C710.Proofs.Quotient
public import C710.Proofs.Modes

@[expose] public section


/-! N16, N29, N30 and P04, revision 9df3e54 lines 664–677, 749–755
and 789–792. A single signed estimate gives both the normalized ceiling
and the increment for the spatial derivative argument. -/

noncomputable section
namespace C710.Continuation
open StartingPoint Bootstrap Spectral

variable {p : unitInterval} {N H : Site 10 → ℝ} {D M : ℝ}

/-- Lines 749–755. N represents Φ and H represents 1−F. The signed
remainder increment is measured before taking absolute values. -/
structure Signed (p : unitInterval) (N H : Site 10 → ℝ) (D M : ℝ) : Prop where
  even : ∀ x, H (-x) = H x
  identity : ∀ k, fourier (tau nnSteps p) k * fourier H k = fourier N k
  numerator : ∀ k ∈ torusBox 10, 0 < (fourier N k).re ∧ |(fourier N k).re| ≤ M
  pos : 0 < D
  split : ∃ (C a b s : ℝ) (R : Frequency 10 → ℝ), D = b+s ∧ b ≤ a ∧
    (∀ k ∈ torusBox 10, 1-(fourier H k).re = C+a*stepSymbol nnSteps k+R k) ∧
    ∀ k ∈ torusBox 10, s*(1-stepSymbol nnSteps k) ≤ R 0-R k

theorem origin_mem : (0 : Frequency 10) ∈ torusBox 10 :=
  ⟨fun _ => neg_nonpos.mpr Real.pi_pos.le, fun _ => Real.pi_pos.le⟩

theorem Signed.ceiling (h : Signed p N H D M) : F2 p ≤ M/(alpha*D) := by
  obtain ⟨C,a,b,s,R,rfl,ha,he,hr⟩ := h.split
  let Φ := fun k => (fourier N k).re
  let F := fun k => 1-(fourier H k).re
  have id (k) (_ : k ∈ torusBox 10) :
      (fourier (tau nnSteps p) k).re * (1-F k) = Φ k := by
    have hi := h.identity k
    rw [← Inversion.real_fourier h.even k] at hi
    simpa [Φ,F,Complex.mul_re] using congrArg Complex.re hi
  have hb : M ∈ upperBounds ((fun k => |Φ k|) '' torusBox 10) := by
    rintro _ ⟨k,hk,rfl⟩
    exact (h.numerator k hk).2
  have hv := Quotient.signed_bound p F Φ R id (fun k hk => (h.numerator k hk).1)
    ⟨M,hb⟩ he ha hr h.pos
  have hα : 0 < alpha := by norm_num [alpha]
  exact hv.2.2.2.2.trans (div_le_div_of_nonneg_right
    (csSup_le (Set.Nonempty.image _ ⟨0,origin_mem⟩) hb) (mul_pos hα h.pos).le)

theorem Signed.increment (h : Signed p N H D M) {b₀ : ℝ} (hd : b₀ ≤ D)
    (k : Frequency 10) (hk : k ∈ torusBox 10) :
    b₀*(1-stepSymbol nnSteps k) ≤ (fourier H k).re - (fourier H 0).re := by
  obtain ⟨C,a,b,s,R,rfl,ha,he,hr⟩ := h.split
  have hne : nnSteps.Nonempty := ⟨_,Orbit.unit_mem 0⟩
  have hj : stepSymbol nnSteps 0 = 1 := by
    have h0 := Symbol.cosine_loss Orbit.nn.finite hne 0
    simp [Symbol.phase] at h0
    linarith
  have ht := he 0 origin_mem
  rw [hj] at ht
  have hl := sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le Orbit.nn.finite hne k)).2
  linarith [he k hk,hr k hk,mul_le_mul_of_nonneg_right ha hl,mul_le_mul_of_nonneg_right hd hl]

/-- INIT, lines 576 and 784. These are the initial NoBLE spectral data. -/
def InitialSpectrum : Prop :=
  ∃ N H D M, Signed start N H D M ∧ M/(alpha*D) < 1126388/10^6

/-- P04 and P11–P15, lines 769–792. The same row is used to control
both the bootstrap supremum and the coefficient increment. -/
def SpectralRows : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    ∃ N H D M, Controlled N B ∧ Controlled H B ∧ Signed p N H D M ∧
      969/1000 < (fourier N 0).re ∧ 890/1000 ≤ D ∧ M/(alpha*D) ≤ inner j

theorem SpectralRows.coefficients (h : SpectralRows) : Coefficients := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun j hj p hp hs => ?_⟩
  obtain ⟨N,H,D,M,hN,hH,hS,h₀,hd,_⟩ := h j hj p hp hs
  exact ⟨N,H,hN,hH,hS.identity,h₀,hS.increment hd⟩

theorem SpectralRows.ceiling (h : SpectralRows) {j : Fin 5} (hj : Earlier j)
    (hp : OnRow j p) (hs : Segment j p) : F2 p ≤ inner j := by
  obtain ⟨_,_,_,_,_,_,hS,_,_,hr⟩ := h.choose_spec.2 j hj p hp hs
  exact hS.ceiling.trans hr

end C710.Continuation
