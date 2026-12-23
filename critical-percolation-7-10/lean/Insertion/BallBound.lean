module

public import Insertion.HeatTail
public import Insertion.ShortTime

@[expose] public section


/-! A07, lines 859–882. The finite grid upper bound with all three errors.
Here d is the dimension of a coordinate fibre and h = n+1. -/
noncomputable section
namespace C710.BallCount

open MeasureTheory Finset Numeric Geometry
open scoped ENNReal

variable {d n R P : ℕ} {a T : ℝ}

theorem unit_step (hr : 0 < R) (i : Fin d) : Pi.single i 1 ∈ ballSteps d R := by
  simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)

theorem constants_pos (d : ℕ) (hr : 2 ≤ R) (ha : 0 < a) (hu : a < Real.pi) :
    0 < curvature d R a ∧ 0 < gap d R a := by
  have hh : 0 < R := by omega
  have hm := Symbol.card_pos (ball_admissible (d+1) R hh).finite ⟨_,unit_step hh 0⟩
  have hs : 0 < size d (R-1) := (Set.ncard_pos (fullBall_finite _ _)).mpr
    ⟨0,by simp [fullBall,l1]⟩
  have hv : 0 < variance d R 0 := by
    rw [variance_formula]
    apply mul_pos (by positivity)
    refine sum_pos' (fun _ _ => by positivity) ⟨0,mem_range.mpr hh,?_⟩
    simpa using hs
  have hcos {t : ℝ} (ht : 0 < t) (ht' : t ≤ Real.pi) : 0 < 1-Real.cos t :=
    sub_pos.mpr (by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht' ht)
  have hp : 0 < pairs d R := by
    unfold pairs
    omega
  have hca := hcos ha hu.le
  have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
  have hcg := hcos (show 0 < a/(2*R) by positivity)
    ((div_le_self ha.le (by linarith : (1:ℝ) ≤ 2*R)).trans hu.le)
  unfold curvature gap
  constructor <;> positivity

def errors (d R n : ℕ) (a T : ℝ) :=
  nearError (d+1) n (curvature d R a) T +
    (degree (ballSteps (d+1) R) : ℝ)⁻¹ * farError n (gap d R a) T

theorem errors_nonneg (hd : 2*(n+1) < d+1) (hr : 2 ≤ R)
    (ha : 0 < a) (hu : a < Real.pi) (ht : 0 < T) : 0 ≤ errors d R n a T := by
  obtain ⟨hc,hg⟩ := constants_pos d hr ha hu
  have he : 2*((n:ℝ)+1) < ((d+1:ℕ):ℝ) := by exact_mod_cast hd
  have hp : 0 < ((d+1:ℕ):ℝ)/2 - (n+1:ℝ) := by linarith
  unfold errors nearError density farError timeWeight
  positivity

theorem long_time (hd : 2*(n+1) < d+1) (hr : 2 ≤ R)
    (ha : 0 < a) (hu : a < Real.pi) (ht : 0 < T) :
    (∫⁻ t in Set.Ioi T, ENNReal.ofReal (timeWeight n t * heat (ballSteps (d+1) R) t)) ≤
      ENNReal.ofReal (errors d R n a T) := by
  obtain ⟨hc,hg⟩ := constants_pos d hr ha hu
  let c := curvature d R a
  let g := gap d R a
  let η := (degree (ballSteps (d+1) R) : ℝ)⁻¹
  let F := fun t : ℝ => timeWeight n t * (density (d+1) c * t^(-((d+1:ℕ):ℝ)/2))
  let G := fun t : ℝ => timeWeight n t * Real.exp (-(g*t))
  have hm : Measurable (fun t => ENNReal.ofReal (F t)) := by unfold F timeWeight; fun_prop
  have hb (t : ℝ) (ht' : t ∈ Set.Ioi T) :
      ENNReal.ofReal (timeWeight n t * heat (ballSteps (d+1) R) t) ≤
        ENNReal.ofReal (F t) + ENNReal.ofReal η * ENNReal.ofReal (G t) := by
    have hp := ht.trans ht'
    have hη : 0 ≤ η := by unfold η; positivity
    rw [← ENNReal.ofReal_mul hη,← ENNReal.ofReal_add
      (by unfold F timeWeight density; positivity) (by unfold G timeWeight; positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (full_heat (by omega) ha hu hc hp)
      (show 0 ≤ timeWeight n t by unfold timeWeight; positivity)).trans_eq ?_
    unfold F G c g η
    ring
  refine (setLIntegral_mono' measurableSet_Ioi hb).trans_eq ?_
  rw [lintegral_add_left hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he : 2*((n:ℝ)+1) < ((d+1:ℕ):ℝ) := by exact_mod_cast hd
  have hp : 0 < ((d+1:ℕ):ℝ)/2 - (n+1:ℝ) := by linarith
  unfold F G c g η
  rw [near_integral hd hc ht,far_integral n hg ht,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by unfold nearError density; positivity)
      (by unfold farError timeWeight; positivity)]
  rfl

/-- A07, lines 859–871, with the spatial volume in dimension d+1. -/
theorem integral_bound (P : ℕ) [NeZero P] (hd : 2*(n+1) < d+1) (hr : 2 ≤ R)
    (ha : 0 < a) (hu : a < Real.pi) (ht : 0 < T) :
    walkIntegral (ballSteps (d+1) R) (n+1) ≤
      Grid.short (ballSteps (d+1) R) P n T + errors d R n a T := by
  have hr' : 0 < R := by omega
  have h := ball_admissible (d+1) R hr'
  have hne : (ballSteps (d+1) R).Nonempty := ⟨_,unit_step hr' 0⟩
  have hs : 0 ≤ Grid.short (ballSteps (d+1) R) P n T := by
    unfold Grid.short
    refine mul_nonneg (by positivity) (add_nonneg (by unfold timeWeight; positivity) ?_)
    exact sum_nonneg fun _ hx => mul_nonneg (sq_nonneg _)
      (pow_nonneg (inv_pos.mpr (Grid.mode_pos h.finite (unit_step hr') hx)).le _)
  have he := errors_nonneg hd hr ha hu ht
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hs he)).mp
  rw [gamma_representation h.finite (unit_step hr') hd, ENNReal.ofReal_add hs he,
    ← Set.Ioc_union_Ioi_eq_Ioi ht.le]
  exact (lintegral_union_le _ _ _).trans (add_le_add
    (Grid.short_time h hne (unit_step hr') P n ht) (long_time hd hr ha hu ht))

end C710.BallCount
