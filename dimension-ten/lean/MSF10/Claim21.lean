import MSF10.Claim21Cutoff
import MSF10.Claim22Transfer

/-! The cutoff product rule and assembly of `claim21`. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open WP2 (Site)
open scoped Classical ENNReal Topology

open private sixDerivativeCutoffError from MSF10.Statements
open private axisMap axisMap_apply coordDerivIter_at coordDerivIter_zero contDiff_coordDerivIter
  frequencyNorm_nonneg integrable_torus_of_continuous continuous_torus_bound torusWeakCoordDeriv_of_contDiff
  HasTorusCoordApproximation HasTorusCoordApproximation.weakSix
  claim21_quotient_weak_six_with_approximation from MSF10.Claim21Regularity
open private forestAdj infinitelyManyTrees from MSF.Highdim.StatementsA
open private nearestLabels nearestLabels_preserving from MSF10.FiniteSource
open private nearestForestConnected_iff from MSF10.Claim22Transfer

private theorem integrable_mul_continuous_on_torus {f g : Frequency → ℝ}
    (hf : Integrable f torusMeasure) (hg : Continuous g) :
    Integrable (fun k => f k * g k) torusMeasure := by
  obtain ⟨_, _, hbound⟩ := continuous_torus_bound hg
  exact hf.mul_bdd hg.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hbound)

private theorem coordDerivIter_six_mul {cut v : Frequency → ℝ}
    (hcut : ContDiff ℝ 6 cut) (hv : ContDiff ℝ 6 v) (i : Fin dd) (k : Frequency) :
    coordDerivIter i 6 (fun q => cut q * v q) k =
      cut k * coordDerivIter i 6 v k + sixDerivativeCutoffError i cut v k := by
  let path (t : ℝ) := k + Pi.single i t
  have hp : ContDiff ℝ 6 path := by
    simp only [path, ← axisMap_apply]
    exact contDiff_const.add (axisMap i).contDiff
  have heq : (fun t => cut (path t) * v (path t)) = fun t => v (path t) * cut (path t) :=
    funext fun _ => mul_comm _ _
  simp only [sixDerivativeCutoffError, coordDerivIter_at]
  change iteratedDeriv 6 (fun t => cut (path t) * v (path t)) 0 = _
  rw [heq]
  change iteratedDeriv 6 (fun t => (v ∘ path) t * (cut ∘ path) t) 0 = _
  rw [iteratedDeriv_fun_mul (hv.comp hp).contDiffAt (hcut.comp hp).contDiffAt,
    Finset.sum_range_succ, add_comm]
  congr 1
  · simp [path, Function.comp_def, mul_comm]
  · exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

private theorem torusWeakCoordDeriv_cutoff {i : Fin dd} {u d6u cut : Frequency → ℝ}
    (hu : HasTorusCoordApproximation i u d6u) (hp : TorusPeriodic cut) (hc : ContDiff ℝ 6 cut)
    (he : Integrable (sixDerivativeCutoffError i cut u) torusMeasure) :
    HasTorusWeakCoordDeriv i 6 (fun k => cut k * u k)
      (fun k => cut k * d6u k + sixDerivativeCutoffError i cut u k) := by
  obtain ⟨approx, ha, hl, hh⟩ := hu
  have hmul {v : Frequency → ℝ} (hv : Integrable v torusMeasure) :
      Integrable (fun k => cut k * v k) torusMeasure := by
    simpa only [mul_comm (cut _) (v _)] using integrable_mul_continuous_on_torus hv hc.continuous
  refine ⟨hmul (hl 0 (by decide)).1, (hmul hh.1).add he, fun φ hφp hφ => ?_⟩
  have hcutCont (j : ℕ) (hj : j ≤ 6) : Continuous (coordDerivIter i j cut) :=
    (contDiff_coordDerivIter (m := 0) (by simpa only [zero_add] using hc.of_le (by exact_mod_cast hj)) i).continuous
  have happCont (s : Finset (Site dd)) (j : ℕ) (hj : j ≤ 6) :
      Continuous (coordDerivIter i j (approx s)) :=
    (contDiff_coordDerivIter (m := 0)
      (by simpa only [zero_add] using (ha s).2.of_le (by exact_mod_cast hj)) i).continuous
  let weight (j : ℕ) (k : Frequency) := (Nat.choose 6 j : ℝ) * coordDerivIter i (6 - j) cut k
  have hw (j : ℕ) : Continuous (weight j) := continuous_const.mul (hcutCont _ (Nat.sub_le 6 j))
  have hsum (v : Frequency → ℝ) (hv : ∀ j < 6, Integrable (coordDerivIter i j v) torusMeasure) :
      torusIntegral (fun k => sixDerivativeCutoffError i cut v k * φ k) =
        ∑ j ∈ Finset.range 6, torusIntegral (fun k => coordDerivIter i j v k * (weight j k * φ k)) := by
    have hreorder (j : ℕ) (k : Frequency) :
        (Nat.choose 6 j : ℝ) * coordDerivIter i (6 - j) cut k * coordDerivIter i j v k * φ k =
          coordDerivIter i j v k * (weight j k * φ k) := by
      dsimp only [weight]
      ring
    simp_rw [sixDerivativeCutoffError, Finset.sum_mul, hreorder, torusIntegral]
    exact integral_finsetSum _ fun j hj =>
      integrable_mul_continuous_on_torus (hv j (Finset.mem_range.mp hj)) ((hw j).mul hφ.continuous)
  have hErrorTest : Tendsto (fun s => torusIntegral (fun k => sixDerivativeCutoffError i cut (approx s) k * φ k))
      atTop (𝓝 (torusIntegral (fun k => sixDerivativeCutoffError i cut u k * φ k))) := by
    have h := tendsto_finsetSum (Finset.range 6) fun j hj =>
      (hl j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2 (fun k => weight j k * φ k)
        ((hw j).mul hφ.continuous)
    rw [← hsum u (fun j hj => (hl j (by omega)).1)] at h
    exact h.congr fun s => (hsum _ (fun j hj => integrable_torus_of_continuous (happCont s j (by omega)))).symm
  have hsplit {v w : Frequency → ℝ} (hv : Integrable v torusMeasure) (hw' : Integrable w torusMeasure) :
      torusIntegral (fun k => (cut k * v k + w k) * φ k) =
        torusIntegral (fun k => v k * (cut k * φ k)) + torusIntegral (fun k => w k * φ k) := by
    have h := integral_add (integrable_mul_continuous_on_torus (hmul hv) hφ.continuous)
      (integrable_mul_continuous_on_torus hw' hφ.continuous)
    simpa only [torusIntegral, Pi.add_apply, add_mul, mul_comm (cut _) (v _), mul_assoc] using h
  have hφ6 : Continuous (coordDerivIter i 6 φ) :=
    (contDiff_coordDerivIter (m := 0) (hφ.of_le le_top) i).continuous
  have hreorder (v : Frequency → ℝ) (k : Frequency) :
      v k * (cut k * coordDerivIter i 6 φ k) = cut k * v k * coordDerivIter i 6 φ k := by ring
  have hSource := (hl 0 (by decide)).2 (fun k => cut k * coordDerivIter i 6 φ k) (hc.continuous.mul hφ6)
  simp only [coordDerivIter_zero, hreorder] at hSource
  have hTarget := hh.2 (fun k => cut k * φ k) (hc.continuous.mul hφ.continuous)
  rw [hsplit hh.1 he]
  refine tendsto_nhds_unique ((hTarget.add hErrorTest).congr fun s => ?_)
    (hSource.const_mul ((-1 : ℝ) ^ 6))
  have hErrCont : Continuous (sixDerivativeCutoffError i cut (approx s)) := by
    unfold sixDerivativeCutoffError
    exact continuous_finsetSum _ fun j hj => (hw j).mul (happCont s j (Finset.mem_range.mp hj).le)
  rw [← hsplit (integrable_torus_of_continuous (happCont s 6 le_rfl)) (integrable_torus_of_continuous hErrCont)]
  have hper : TorusPeriodic (fun k => cut k * approx s k) := fun j => (hp j).mul ((ha s).1 j)
  simpa only [coordDerivIter_six_mul hc (ha s).2] using
    (torusWeakCoordDeriv_of_contDiff (f := fun k => cut k * approx s k) (hc.mul (ha s).2) hper i).2.2 φ hφp hφ

/-- [PROVED] The sixth weak derivative of the critical quotient and its cutoff product
use the same witnesses. A single constant, which may be increased, bounds all sixth-order estimates. -/
theorem claim21_quotient_weak_six_with_cutoff {lace : Site dd → ℝ}
    (hExpansion : Hara.CriticalExpansion lace)
    (hMoment : Summable (fun x => (1 + latticeNorm x) ^ (11 / 2 : ℝ) * |lace x|))
    (hDecay : ∃ C : ℝ, 0 < C ∧ ∀ x, |lace x| ≤ C / (1 + latticeNorm x) ^ 11) :
    let g := fourierReal (Hara.numerator lace)
    let K := fourierReal (Hara.stepKernel lace)
    let u := Hara.criticalSymbol lace
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ i : Fin dd, ∃ d6g d6K d6u lower : Frequency → ℝ,
      HasTorusWeakCoordDeriv i 6 g d6g ∧ MemLp d6g 2 torusMeasure ∧
      HasTorusWeakCoordDeriv i 6 K d6K ∧ MemLp d6K 2 torusMeasure ∧
      HasTorusWeakCoordDeriv i 6 u d6u ∧
      (∀ᵐ k ∂torusMeasure, k ≠ 0 →
        let high := d6g k / (1 - K k) + g k * d6K k / (1 - K k) ^ 2
        d6u k = lower k + high ∧ |lower k| ≤ C / frequencyNorm k ^ 8 ∧
          |high| ≤ C / frequencyNorm k ^ 4 * (|d6g k| + |d6K k|)) ∧
      (∀ η ∈ Ioc (0 : ℝ) 1, ∃ cut : Frequency → ℝ,
        TorusPeriodic cut ∧ (∀ n : ℕ, ContDiff ℝ n cut) ∧
        (∀ k ∈ torusBox, cut k ∈ Icc 0 1 ∧
          (frequencyNorm k ≤ η → cut k = 0) ∧ (2 * η ≤ frequencyNorm k → cut k = 1) ∧
          ∀ j ≤ 6, |coordDerivIter i j cut k| ≤ C / η ^ j) ∧
        let error := sixDerivativeCutoffError i cut u
        Integrable error torusMeasure ∧ torusIntegral (fun k => |error k|) ≤ C * η ^ 2 ∧
        HasTorusWeakCoordDeriv i 6 (fun k => cut k * u k) (fun k => cut k * d6u k + error k)) ∧
      ∀ x : Site dd, (inverseFourier (fun k => (d6u k : ℂ)) x).re = -(x i : ℝ) ^ 6 * tau pc x := by
  obtain ⟨A, hA, hsix⟩ := claim21_quotient_weak_six_with_approximation hExpansion hMoment hDecay
  obtain ⟨B, _, hcut⟩ := claim21_cutoff_error_bound hExpansion hMoment
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun C hC i => ?_⟩
  have hAC : A ≤ C := (le_max_left A B).trans hC
  have hBC : B ≤ C := (le_max_right A B).trans hC
  obtain ⟨dg, dK, du, lo, hdg, hlg, hdK, hlK, happ, hLo, hinv⟩ := hsix i
  refine ⟨dg, dK, du, lo, hdg, hlg, hdK, hlK, HasTorusCoordApproximation.weakSix happ, ?_, ?_, hinv⟩
  · filter_upwards [hLo] with k hk
    intro hk₀
    obtain ⟨heq, hlo, hhi⟩ := hk hk₀
    exact ⟨heq, hlo.trans (div_le_div_of_nonneg_right hAC (by positivity)),
      hhi.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hAC (by positivity)) (by positivity))⟩
  · intro η hη
    obtain ⟨cut, hper, hdiff, hbound, herr⟩ := hcut η hη
    obtain ⟨hInt, hErr⟩ := herr i
    refine ⟨cut, hper, hdiff, fun k hk => ?_, hInt,
      hErr.trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)),
      torusWeakCoordDeriv_cutoff happ hper (hdiff 6) hInt⟩
    obtain ⟨hrange, hzero, hone, hderiv⟩ := hbound k hk
    exact ⟨hrange, hzero, hone, fun j hj => (hderiv i j hj).trans
      (div_le_div_of_nonneg_right hBC (pow_nonneg hη.1.le _))⟩

/-- [PROVED] Bai–Gu–Peres `claim-v0.1.0`, Theorem 2, gives almost-sure disconnection
in the nearest-neighbour law from the critical asymptotic and the two literature inputs. -/
theorem claim21_disconnection_of_criterion (hAsymptotic : criticalAsymptotic)
    (percolation : MSF.Highdim.paperLemPercolationInputs) (meeting : MSF.Highdim.ForestMeetingInput) :
    ∀ᵐ ω ∂WP2.law dd, ∃ seeds : ℕ → Site dd,
      Pairwise (fun i j => ¬ WP2.connected univ (WP2.forest ω) (seeds i) (seeds j)) := by
  have hMF := (claim22_proved hAsymptotic).1
  have hTrees : infinitelyManyTrees dd 1 := (MSF.Highdim.criterion_of_literature percolation meeting dd 1 hMF).2
  unfold infinitelyManyTrees at hTrees
  have hMeasure := (MeasurePreserving.symm nearestLabels nearestLabels_preserving).quasiMeasurePreserving
  filter_upwards [hMeasure.ae hTrees, hMeasure.ae (meeting.connected_iff_meeting dd 1 (by decide) (by decide))]
    with ω hω hMeet
  let z := nearestLabels.symm ω
  let components : Setoid (Site dd) :=
    { r := Relation.ReflTransGen (forestAdj z)
      iseqv := ⟨fun _ => .refl, fun h => (hMeet _ _).mpr (by simpa only [inter_comm] using (hMeet _ _).mp h),
        fun h₁ h₂ => h₁.trans h₂⟩ }
  let : Infinite (Quotient components) := by
    rw [← not_finite_iff_infinite]
    intro hfinite
    let : Finite (Quotient components) := hfinite
    let : Fintype (Quotient components) := Fintype.ofFinite _
    obtain ⟨seeds, hseeds⟩ := hω (Fintype.card (Quotient components) + 1)
    have hInj : Function.Injective (fun i => Quotient.mk components (seeds i)) :=
      fun i j he => by_contra fun hij => hseeds i j hij (Quotient.exact he)
    have hcard := Fintype.card_le_of_injective _ hInj
    rw [Fintype.card_fin] at hcard
    omega
  let selected := Infinite.natEmbedding (Quotient components)
  refine ⟨fun n => (selected n).out, fun i j hij hconn => hij (selected.injective ?_)⟩
  have hPath := (nearestForestConnected_iff z (selected i).out (selected j).out).mp (by
    simpa only [z, nearestLabels.apply_symm_apply] using hconn)
  have hEq := Quotient.sound (s := components) hPath
  simpa only [Quotient.out_eq] using hEq

/-- [PROVED] The moment, Fourier, and asymptotic estimates of Claim 21, together with
disconnection from the critical asymptotic and the released criterion's literature inputs. -/
theorem claim21_proved : claim21 := by
  intro hara lace hExpansion hMarked hH hSym
  obtain ⟨hm7, hm9, hm11, hDecay, hSquare⟩ := claim21_moments hara hExpansion hMarked hH
  obtain ⟨hpg, hpK, hpu, hu2, hg5, hK5, hu5, A, hA, hBound, hCoord⟩ := claim21_regularity hExpansion hm11
  have hDecay11 : ∃ C : ℝ, 0 < C ∧ ∀ x, |lace x| ≤ C / (1 + latticeNorm x) ^ 11 := by
    obtain ⟨C, hC, h⟩ := hDecay
    exact ⟨C, hC, fun x => (h x).2⟩
  obtain ⟨B, _, hsix⟩ := claim21_quotient_weak_six_with_cutoff hExpansion hm11 hDecay11
  obtain ⟨hDecay6, hAsymptotic⟩ := claim21_criticalAsymptotic hara hExpansion hMarked hH hSym
  refine ⟨hm7, hm9, hm11, hDecay, hSquare, hpg, hpK, hpu, hu2, hg5, hK5, hu5,
    ⟨max A B, hA.trans_le (le_max_left _ _), ?_, ?_, hsix _ (le_max_right _ _)⟩,
    hDecay6, hAsymptotic, claim21_disconnection_of_criterion⟩
  · intro j hj k _
    exact ⟨(hBound j hj k).1.trans (le_max_left _ _), (hBound j hj k).2.trans (le_max_left _ _)⟩
  · intro i k hk hk₀
    obtain ⟨hK, hu⟩ := hCoord i k hk hk₀
    exact ⟨fun j hj₁ hj₅ => (hK j hj₁ hj₅).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg (frequencyNorm_nonneg k) _)),
      fun j hj => (hu j hj).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg (frequencyNorm_nonneg k) _))⟩

end MSF10
