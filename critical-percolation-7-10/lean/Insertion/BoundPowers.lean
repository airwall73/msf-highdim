module

public import Insertion.BoundData

@[expose] public section


/-! M14, C04, 1058–1073 and 1558–1569. At p₂ a nonconstant
connection costs α J G. Keep this prescribed step at every leg. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open Triangle (J)

theorem powers_mix (f g : PositiveKernel 10) (n : ℕ) :
    convPow (conv f g) n = conv (convPow f n) (convPow g n) := by
  induction n with
  | zero => exact (Spread.conv_atom (Spread.atom 10)).symm
  | succ n ih =>
    simp only [convPow,ih]
    rw [commute_four]

theorem steps_green {n : ℕ} (hn : n ≤ 4) (l : ℕ) :
    conv (convPow J l) (convPow walkGreen n) =
      fun x => ENNReal.ofReal (coeff n l x) := by
  induction l with
  | zero =>
    rw [show convPow J 0 = Spread.atom 10 from rfl,Spread.conv_atom,
      WalkBridge.exact_power (by omega : 2*n < 10)]
    rfl
  | succ l ih =>
    rw [convPow,conv_comm _ J,conv_assoc,ih]
    funext x
    rw [Triangle.average_real (ReturnCertificate.green_pos hn l),
      ← ReturnCertificate.advance hn]

theorem U_start :
    U StartingPoint.start ≤ fun x => ENNReal.ofReal alpha * conv J walkGreen x := by
  intro x
  by_cases hx : x = 0
  · simp [U,puncture,hx]
  have he := WalkBridge.green_step 0
  rw [Spread.pow_one] at he
  have ht := Squares.spatial_start x
  change ENNReal.ofReal (T StartingPoint.start x) ≤ ENNReal.ofReal alpha * walkGreen x at ht
  have hw : walkGreen x = conv J walkGreen x := by
    simpa [show convPow walkGreen 0 = Spread.atom 10 from rfl,Spread.atom,hx] using congrFun he x
  simpa [U,puncture,hx,hw] using ht

theorem powers_initial {n : ℕ} (hn : n ≤ 4) (x : Point) :
    convPow (U StartingPoint.start) n x ≤ ENNReal.ofReal (alpha^n * coeff n n x) := by
  have ht := pow_mono U_start n x
  rw [pow_scale,powers_mix,steps_green hn] at ht
  rw [ENNReal.ofReal_mul (pow_nonneg alpha_nn _),ENNReal.ofReal_pow alpha_nn]
  exact ht

theorem U_mono (h : StartingPoint.start ≤ p) : U StartingPoint.start ≤ U p := by
  intro x
  by_cases hx : x = 0
  · simp [U,puncture,hx]
  simpa [U,puncture,hx,positiveTau] using C710.Diagrams.tau_mono (S:=nnSteps) h x

theorem U_pivot (h : Zone p j) :
    U p ≤ U StartingPoint.start + (fun x => ENNReal.ofReal (rise p) * Prefixes.V p 2 1 x) := by
  intro x
  by_cases hx : x = 0
  · simp [U,puncture,hx]
  have ht := Triangle.pivotal (local_bk h.half) StartingPoint.start x
  have he : conv J (convPow (positiveTau nnSteps p) 2) = Prefixes.V p 2 1 := by
    rw [Prefixes.V,Spread.pow_one]
  rw [Pi.add_apply,he] at ht
  simpa only [U,puncture,ite_eq_right hx,Pi.add_apply] using! ht

theorem step_mix (p : unitInterval) (n m l t : ℕ) :
    conv (Prefixes.V p n l) (Prefixes.V p m t) = Prefixes.V p (n+m) (l+t) := by
  rw [Prefixes.V,Prefixes.V,commute_four,Prefixes.add_steps,Prefixes.add_steps]
  rfl

theorem U_mixed (p : unitInterval) (n : ℕ) :
    conv (fun x => ENNReal.ofReal (rise p)*Prefixes.V p 2 1 x) (convPow (U p) n) ≤
      (fun x => (ENNReal.ofReal (rise p)*ENNReal.ofReal (z nnSteps p)^n) *
        Prefixes.V p (2+n) (1+n) x) := by
  apply (conv_mono le_rfl (pow_mono (puncture_step p) n)).trans
  unfold smeared
  rw [pow_scale,powers_mix]
  rw [show conv (convPow (positiveStep nnSteps) n) (convPow (positiveTau nnSteps p) n) =
    Prefixes.V p n n from rfl,conv_scale_both,step_mix]

end C710.NoBLE.Directed.Spatial.Cut.Strip
