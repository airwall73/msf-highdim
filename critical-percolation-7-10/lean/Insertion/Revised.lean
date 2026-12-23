module

public import C710.Proofs.GeneralEndpoint

@[expose] public section


/-! Regression check of Lemma 2.3, lines 325–333 of revision 9df3e54.
Write the type explicitly so that both weighted hypotheses, nonzero mass
and both conclusions are checked independently of the statement file. -/

namespace C710.Deconvolution

open Criterion

theorem revised_of_walk (hw : NearestHara) :
  ∀ (d : ℕ) (T N F : Site d → ℝ) (s c₀ : ℝ),
    7 ≤ d → 9 / 2 ≤ s → s ≤ (d : ℝ) - 2 →
    infrared T N F c₀ → (fourier N 0).re ≠ 0 →
    Summable (fun x => bracket x ^ (9 / 4 : ℝ) * (|N x| + |F x|)) →
    weightedLp N s → weightedLp F s →
    (s < (d : ℝ) - 2 →
      Asymptotics.IsBigO (atInfinity d) T (fun x => bracket x ^ (-s))) ∧
    (s = (d : ℝ) - 2 →
      Asymptotics.IsEquivalent (atInfinity d) T
        (fun x => gaussianAmplitude N c₀ * euclidean x ^ (2 - (d : ℝ)))) := by
  intro d T N F s c hd hs _ hir h₀ hm hn hf
  have h : Data T N F c s := ⟨hir,hm,hn,hf⟩
  refine ⟨fun hlt => interior hd hs hlt h
    (TailError.estimates hd hs hlt h (general_interior _ _ _ _ _ _ hd hs hlt h)), ?_⟩
  intro hsd
  subst s
  exact nonzero_endpoint general_endpoint hw hd h h₀

end C710.Deconvolution
