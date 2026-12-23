module

public import Insertion.OrbitCeiling

@[expose] public section


/-! N25–N28, lines 691–705, 733–746. In the two cases with n=2 and
large delay, allocate one extra Green power to the orbit square. -/
noncomputable section
namespace C710.Orbit
open MeasureTheory Symbol
attribute [local irreducible] sites

theorem transfer_cost (t : ℕ) (x : Point) :
    cost 2 t x ≤ Real.sqrt (coeff 1 (2*t) 0 * energy 3 x) := by
  let u := fun k => 1-stepSymbol nnSteps k
  have hc : Continuous u := continuous_const.sub (Torus.step_continuous nn.finite)
  have h := cauchy (by decide : 2*3 < 10)
    (hc.mul ((Torus.step_continuous nn.finite).abs.pow t)) (mode_continuous x).abs
  have h1 (k) : density 3 k * (u k * |stepSymbol nnSteps k|^t * |mode x k|) =
      density 2 k * (|stepSymbol nnSteps k|^t * |mode x k|) := by
    have he : (u k)⁻¹ ^ 3 * u k = (u k)⁻¹ ^ 2 := by
      by_cases hz : u k = 0
      · simp [hz]
      field_simp
    rw [mul_assoc (u k),← mul_assoc]
    exact congrArg (· * (|stepSymbol nnSteps k|^t * |mode x k|)) he
  have h2 (k) : density 3 k * (u k * |stepSymbol nnSteps k|^t)^2 =
      density 1 k * (stepSymbol nnSteps k^(2*t)) := by
    have he : (u k)⁻¹ ^ 3 * u k^2 = (u k)⁻¹ ^ 1 := by
      by_cases hz : u k = 0
      · simp [hz]
      field_simp
    rw [mul_pow,← pow_mul (|stepSymbol nnSteps k|),mul_comm t 2,pow_mul (|stepSymbol nnSteps k|),sq_abs,
      ← pow_mul (stepSymbol nnSteps k),← mul_assoc]
    exact congrArg (· * stepSymbol nnSteps k^(2*t)) he
  simpa only [coeff,phase,Pi.zero_apply,Int.cast_zero,mul_zero,Finset.sum_const_zero,
    Real.cos_zero,mul_one,energy,cost,Pi.pow_apply,Pi.mul_apply,h1,h2,sq_abs] using h

end C710.Orbit
