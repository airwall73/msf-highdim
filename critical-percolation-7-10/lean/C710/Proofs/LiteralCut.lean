module

public import C710.Proofs.EndpointStep
public import C710.Proofs.InteriorDecay
public import C710.Proofs.Geometry

@[expose] public section


/-! Historical statement of Lemma 2.3, superseded by revision 9df3e54.
The interior and nonzero endpoint estimates serve both editions. -/

noncomputable section
namespace C710.Deconvolution

open Filter Criterion Asymptotics

/-- D06 and D08, lines 357–389. The derivative estimates
for general data. No evenness is included in the antecedent. -/
def GeneralInterior : Prop :=
  ∀ (d : ℕ) (T N F : Site d → ℝ) (s c : ℝ), 7 ≤ d → 9/2 ≤ s → s < (d:ℝ)-2 →
    Data T N F c s → ∃ b : Cutoff d, Top N F s b

/-- D12 and D13, lines 391–405. Only the nonzero branch needs the
endpoint comparison in this split. Fix the nearest-neighbour walk. -/
def GeneralEndpoint : Prop :=
  ∀ (d : ℕ) (T N F : Site d → ℝ) (c : ℝ), 7 ≤ d →
    Data T N F c ((d:ℝ)-2) → (fourier N 0).re ≠ 0 →
    Nonempty (ShellData (difference (ballSteps d 1) N F c))

/-- LHARA, lines 407–410. The standalone lemma needs just this walk. -/
def NearestHara : Prop := ∀ d : ℕ, 7 ≤ d → Hara (ballSteps d 1)

/-- Superseded Lemma 2.3 before 9df3e54, retained to document X01. -/
def OldLiteral : Prop :=
  ∀ (d : ℕ) (T N F : Site d → ℝ) (s c₀ : ℝ),
    7 ≤ d → 9 / 2 ≤ s → s ≤ (d : ℝ) - 2 →
    infrared T N F c₀ →
    Summable (fun x => bracket x ^ (9 / 4 : ℝ) * (|N x| + |F x|)) →
    weightedLp N s → weightedLp F s →
    (s < (d : ℝ) - 2 →
      Asymptotics.IsBigO (atInfinity d) T (fun x => bracket x ^ (-s))) ∧
    (s = (d : ℝ) - 2 →
      Asymptotics.IsEquivalent (atInfinity d) T
        (fun x => gaussianAmplitude N c₀ * euclidean x ^ (2 - (d : ℝ))))

/-- X01, lines 325–333. Necessary consequence of the literal statement
at zero amplitude. This records the original obstruction. -/
def ZeroCase : Prop :=
  ∀ (d : ℕ) (T N F : Site d → ℝ) (c : ℝ), 7 ≤ d →
    Data T N F c ((d:ℝ)-2) → (fourier N 0).re = 0 → T =ᶠ[atInfinity d] 0

/-- X01, lines 328–333. A zero Gaussian amplitude yields precisely
eventual vanishing under the project's equivalence convention. -/
theorem zero_iff {d : ℕ} {T N : Site d → ℝ} {c : ℝ} (h : (fourier N 0).re = 0) :
    IsEquivalent (atInfinity d) T
      (fun x => gaussianAmplitude N c * euclidean x ^ (2 - (d:ℝ))) ↔ T =ᶠ[atInfinity d] 0 := by
  have he : (fun x : Site d => gaussianAmplitude N c * euclidean x ^ (2 - (d:ℝ))) = 0 := by
    funext x
    simp [gaussianAmplitude,h]
  rw [he,isEquivalent_zero_iff_eventually_zero]

/-- X01, lines 325–333. This implication has no analytic or literature
inputs. It explains why the contextual theorem cannot prove the literal lemma. -/
theorem required_zero (h : OldLiteral) : ZeroCase := by
  intro d T N F c hd hu hn
  have hd' : (7:ℝ) ≤ d := by exact_mod_cast hd
  exact (zero_iff (c := c) hn).mp
    ((h d T N F _ c hd (by linarith) le_rfl hu.ir hu.mass hu.numerator hu.denominator).2 rfl)

/-- D10 and D14–D16, lines 325–333 and 379–410. Conditional proof of
the nonzero endpoint in the general lemma, with the exact amplitude. -/
theorem nonzero_endpoint (he : GeneralEndpoint) (hw : NearestHara)
    {d : ℕ} {T N F : Site d → ℝ} {c : ℝ} (hd : 7 ≤ d)
    (h : Data T N F c ((d:ℝ)-2)) (hn : (fourier N 0).re ≠ 0) :
    IsEquivalent (atInfinity d) T
      (fun x => gaussianAmplitude N c * euclidean x ^ (2 - (d:ℝ))) := by
  have hg := Geometry.ball_admissible d 1 (by decide)
  obtain ⟨v⟩ := weak hd hg h.ir (he d T N F c hd h hn)
  exact endpoint hd h.ir.1 hn (difference_decay hd v)
    (reference_asymptotic hg (walk_input hd hg) (hw d hd) c)

/-- Superseded by 9df3e54. The old literal statement would require
eventual vanishing at zero mass in addition to the analytic estimates and LHARA. -/
theorem literal_iff (hi : GeneralInterior) (he : GeneralEndpoint) (hw : NearestHara) :
    OldLiteral ↔ ZeroCase := by
  refine ⟨required_zero,?_⟩
  intro hz d T N F s c hd hs _ hir hm hn hf
  have h : Data T N F c s := ⟨hir,hm,hn,hf⟩
  refine ⟨fun hlt => interior hd hs hlt h
    (TailError.estimates hd hs hlt h (hi _ _ _ _ _ _ hd hs hlt h)),?_⟩
  intro hsd
  subst s
  by_cases h₀ : (fourier N 0).re = 0
  · exact (zero_iff h₀).mpr (hz _ _ _ _ _ hd h h₀)
  exact nonzero_endpoint he hw hd h h₀

end C710.Deconvolution
