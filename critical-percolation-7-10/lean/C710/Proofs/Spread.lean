module

public import C710.Proofs.Diagrams
public import C710.Proofs.Symbol

@[expose] public section


/-! Spread-out diagram estimates in §3, lines 513–520. -/

noncomputable section
namespace C710.Spread

open Numeric Diagrams MeasureTheory
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}

/-- Line 514. The unit mass at zero. -/
def atom (d : ℕ) : PositiveKernel d := fun x => if x = 0 then 1 else 0

theorem conv_atom (f : PositiveKernel d) : conv (atom d) f = f := by
  funext x
  simp [conv, atom, ite_mul]

theorem conv_atom_right (f : PositiveKernel d) : conv f (atom d) = f := by
  rw [conv_comm, conv_atom]

theorem pow_one (f : PositiveKernel d) : convPow f 1 = f := conv_atom f

theorem pow_two (f : PositiveKernel d) : convPow f 2 = conv f f := by
  rw [convPow, pow_one]

theorem conv_add (f g h : PositiveKernel d) : conv f (g + h) = conv f g + conv f h := by
  funext x
  simp only [conv, Pi.add_apply, mul_add, ENNReal.tsum_add]

theorem atom_le (S : Set (Site d)) (p : unitInterval) : atom d ≤ positiveTau S p := by
  intro x
  by_cases hx : x = 0
  · subst x
    have h0 : connection (0 : Site d) 0 = Set.univ :=
      Set.eq_univ_of_forall fun _ => SimpleGraph.Reachable.refl _
    simp [atom, positiveTau, tau, h0]
  · simp [atom, hx]

/-- S16, lines 513–514. The cubic expansion with T ≤ δ + U, stated without
subtracting infinite values in the extended nonnegative reals. -/
theorem triple_le {T U : PositiveKernel d} (h : T ≤ atom d + U) :
    convPow T 3 ≤ atom d + conv U (convPow T 0) +
      conv U (convPow T 1) + conv U (convPow T 2) := by
  have step (n : ℕ) : convPow T (n + 1) ≤ convPow T n + conv U (convPow T n) := by
    have hh := conv_mono (le_refl (convPow T n)) h
    rw [conv_add, conv_atom_right, conv_comm (convPow T n) U] at hh
    exact hh
  exact (step 2).trans (add_le_add_left ((step 1).trans
    (add_le_add_left (step 0) _)) _)

/-- S17, line 517. Positivity and T(0) = 1 give the factor three. -/
theorem t_le (h : positiveTau S p ≤ atom d + smeared S p) :
    tDiagram S p ≤ 1 + 3 * vDiagram S p := by
  let T := positiveTau S p
  let U := smeared S p
  have h01 : convPow T 0 ≤ convPow T 1 := by rw [pow_one]; exact atom_le _ _
  have h12 : convPow T 1 ≤ convPow T 2 := conv_mono h01 le_rfl
  refine iSup_le fun x => (triple_le h x).trans ?_
  have hv : conv U (convPow T 2) x ≤ vDiagram S p :=
    le_iSup (fun y => conv U (convPow T 2) y) x
  have h0 : atom d x ≤ 1 := by unfold atom; split <;> simp
  have h1 := (conv_mono (le_refl U) h12 x).trans hv
  have h2 := (conv_mono (le_refl U) h01 x).trans h1
  simp only [Pi.add_apply]
  apply (add_le_add (add_le_add (add_le_add h0 h2) h1) hv).trans
  exact le_of_eq (by ring)

/-- S16, lines 513–520. The first-step inequality and the three bounds from
Fourier inversion are the inputs to the algebra of S17. -/
structure Comparison (S : Set (Site d)) (p : unitInterval) : Prop where
  first : positiveTau S p ≤ atom d + smeared S p
  fourier : ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
    ∀ x, conv (conv (positiveStep S) (positiveStep S)) (convPow (positiveTau S p) n) x ≤
      ENNReal.ofReal ((109 / 100) ^ n * walkIntegral S n)

theorem two_steps (S : Set (Site d)) (p : unitInterval) (n : ℕ) :
    conv (positiveStep S) (conv (smeared S p) (convPow (positiveTau S p) n)) =
      fun x => ENNReal.ofReal (z S p) *
        conv (conv (positiveStep S) (positiveStep S)) (convPow (positiveTau S p) (n + 1)) x := by
  unfold smeared
  rw [conv_scale, conv_comm (positiveStep S), conv_scale, conv_comm _ (positiveStep S),
    conv_assoc (positiveStep S) (positiveTau S p), conv_comm (positiveTau S p),
    ← conv_assoc, convPow]

theorem integral_nonneg (hf : S.Finite) (hne : S.Nonempty) (n : ℕ) :
    0 ≤ walkIntegral S n := by
  unfold walkIntegral
  apply MeasureTheory.integral_nonneg
  intro k
  have hj := (abs_le.mp (Symbol.step_abs_le hf hne k)).2
  exact mul_nonneg (sq_nonneg _) (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hj)) _)

theorem step_le (S : Set (Site d)) (x : Site d) :
    positiveStep S x ≤ ENNReal.ofReal (1 / (degree S : ℝ)) := by
  by_cases hx : x ∈ S
  · simp [positiveStep, stepKernel, hx, one_div]
  · simp [positiveStep, stepKernel, hx]

/-- S17, lines 515–520. Bound v by the first step and the three Fourier majorants
using K₁ = 1.01 and K₂ = 1.09. -/
theorem v_le (hf : S.Finite) (hne : S.Nonempty) (hz : z S p ≤ 101 / 100)
    (h : Comparison S p) :
    vDiagram S p ≤ ENNReal.ofReal
      (spreadMajorant (degree S) (walkIntegral S 1) (walkIntegral S 2) (walkIntegral S 3)) := by
  let Z := ENNReal.ofReal (101 / 100)
  let B := fun n : ℕ => (109 / 100 : ℝ) ^ n * walkIntegral S n
  have hB (n : ℕ) : 0 ≤ B n := mul_nonneg (by positivity) (integral_nonneg hf hne n)
  have hZ : ENNReal.ofReal (z S p) ≤ Z := ENNReal.ofReal_le_ofReal hz
  rw [v_eq, ENNReal.mul_iSup]
  refine iSup_le fun x => ?_
  have h0 := conv_mono (le_refl (positiveStep S)) (triple_le h.first) x
  simp only [conv_add, conv_atom_right, two_steps, Pi.add_apply] at h0
  have hu (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 3) :=
    mul_le_mul' hZ (h.fourier n hn hn' x)
  have h1 := hu 1 (by decide) (by decide)
  have h2 := hu 2 (by decide) (by decide)
  have h3 := hu 3 (by decide) (by decide)
  apply (mul_le_mul' hZ (h0.trans (add_le_add
    (add_le_add (add_le_add (step_le S x) h1) h2) h3))).trans
  have he : spreadMajorant (degree S) (walkIntegral S 1) (walkIntegral S 2) (walkIntegral S 3) =
      (101 / 100) * (1 / (degree S : ℝ)) + (101 / 100) ^ 2 * (B 1 + B 2 + B 3) := by
    simp [spreadMajorant, B]
  rw [he]
  change Z * (ENNReal.ofReal (1 / (degree S : ℝ)) + Z * ENNReal.ofReal (B 1) +
      Z * ENNReal.ofReal (B 2) + Z * ENNReal.ofReal (B 3)) ≤
    ENNReal.ofReal ((101 / 100) * (1 / (degree S : ℝ)) +
      (101 / 100) ^ 2 * (B 1 + B 2 + B 3))
  have hb1 := hB 1
  have hb2 := hB 2
  have hb3 := hB 3
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 101 / 100),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (101 / 100) ^ 2),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_add (by positivity) hb3,
    ENNReal.ofReal_add hb1 hb2]
  unfold Z
  exact le_of_eq (by ring)

end C710.Spread
