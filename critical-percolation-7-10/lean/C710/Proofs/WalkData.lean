module

public import C710.Proofs.EndpointInput
public import C710.Proofs.ReferenceMode

@[expose] public section


/-! The finite-range reference quotient as a second set of endpoint data. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {S : Set (Site d)} {a : ℝ}

def pointMass (d : ℕ) (a : ℝ) (x : Site d) := if x = 0 then a else 0

def walkDen (S : Set (Site d)) (c : ℝ) (x : Site d) :=
  (2*c / variance S) * (pointMass d 1 x - stepKernel S x)

theorem point_fourier (a : ℝ) (k : Frequency d) :
    fourier (pointMass d a) k = (a:ℂ) := by
  rw [fourier,tsum_eq_single 0]
  · simp [pointMass,character]
  intro x hx
  simp [pointMass,hx]

theorem walk_fourier (h : Admissible S) (c : ℝ) (k : Frequency d) :
    fourier (walkDen S c) k = ((2*c / variance S * (1-stepSymbol S k) : ℝ) : ℂ) := by
  have hs : Summable (pointMass d 1) :=
    summable_of_ne_finset_zero (s := {0}) fun x hx => by
      simp only [mem_singleton] at hx
      simp [pointMass,hx]
  have ht : Summable (stepKernel S) := summable_of_ne_finset_zero (s := h.finite.toFinset)
    fun x hx => Set.indicator_of_notMem (fun h' => hx (h.finite.mem_toFinset.mpr h')) _
  have he := (summable_series hs k).hasSum.sub (summable_series ht k).hasSum
  have hh : fourier (pointMass d 1) k - fourier (stepKernel S) k =
      ((1-stepSymbol S k : ℝ) : ℂ) := by rw [point_fourier,← Walk.real_step h]; simp
  rw [Complex.ofReal_mul,← hh]
  exact ((he.mul_left ((2*c / variance S:ℝ):ℂ)).congr_fun
    (g := fun x => (walkDen S c x:ℂ)*character k x) (fun x => by
      simp only [walkDen,Complex.ofReal_mul,Complex.ofReal_sub]; ring)).tsum_eq

theorem walk_trace (hd : 7 ≤ d) (h : Admissible S) (c : ℝ) :
    (∑' x, walkDen S c x * euclidean x ^ 2) / d = -2 * c := by
  have hV := variance_pos (by omega : 0 < d) h
  have he (x) : walkDen S c x * euclidean x ^ 2 =
      -(2*c/variance S) * (euclidean x ^ 2 * stepKernel S x) := by
    by_cases hx : x = 0
    · simp [hx,euclidean]
    simp [walkDen,pointMass,hx]
    ring
  simp_rw [he,tsum_mul_left]
  rw [mul_div_assoc]
  change -(2*c / variance S) * variance S = _
  field_simp

theorem finite_data {t : Finset (Site d)} (hf : ∀ x ∉ t, f x = 0) :
    Moment f (9/4) 1 ∧ weightedLp f (order d) := by
  exact ⟨moment_one.mpr (summable_of_ne_finset_zero (s := t) fun x hx => by simp [hf x hx]),
    summable_of_ne_finset_zero (s := t) fun x hx => by
      simp [hf x hx,Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0)]⟩

/-- D11, lines 391–396. Use the exact finite-range comparison walk,
with the same numerator at zero and the same quadratic coefficient. -/
theorem walk_data (hd : 7 ≤ d) (h : Admissible S) (hc : 0 < c) (a : ℝ) :
    Input (pointMass d a) (walkDen S c) a c := by
  have hd' : 0 < d := by omega
  have hp := variance_pos hd' h
  have ht := finite_data (f := pointMass d a) (t := {0}) (by
    intro x hx; simp only [mem_singleton] at hx; simp [pointMass,hx])
  have hu := finite_data (f := walkDen S c) (t := insert 0 h.finite.toFinset) (by
    intro x hx
    simp only [mem_insert,h.finite.mem_toFinset,not_or] at hx
    simp [walkDen,pointMass,hx.1,stepKernel,hx.2])
  refine Input.of_iso ht.1 hu.1 ht.2 hu.2 ?_ (point_fourier a 0) ?_ (walk_trace hd h c) ?_
  · intro σ ε x
    change walkDen S c (move σ ε x) = _
    have he : stepKernel S (move σ ε x) = stepKernel S x := congrFun (step_move h σ ε) x
    simp only [walkDen,pointMass,he,map_eq_zero_iff _ (move σ ε).injective]
  · rw [walk_fourier h]
    have hcard := Symbol.card_pos h.finite (steps_exist hd' h)
    simp [Symbol.step_eq h.finite,Symbol.phase,degree,
      ← Set.ncard_eq_toFinset_card _ h.finite,show (S.ncard:ℝ) ≠ 0 from hcard.ne']
  · obtain ⟨D,hD,hg⟩ := generated_gap hd' h
    refine ⟨(2*c/variance S)/D,by positivity,?_⟩
    intro k hk
    rw [walk_fourier h,Complex.ofReal_re,div_mul_eq_mul_div]
    exact (div_le_iff₀ hD).mpr (by
      rw [mul_assoc,mul_comm (1 - stepSymbol S k)]
      exact mul_le_mul_of_nonneg_left (hg k hk) (by positivity))

end C710.Deconvolution.Endpt
