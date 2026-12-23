module

public import C710.Proofs.TriangleLimit

@[expose] public section


/-! Integration to the critical point and evaluation of the two numerical bounds. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

def base (x : Point) := alpha^3 * coeff 3 0 x
def growth (r : ℝ) := 3*width*A^4*r
abbrev B := barBound (coeff 3 0 0) (coeff 3 0 neighbour) (coeff 4 0 0)
abbrev V := openBound (coeff 2 0 0) (coeff 3 0 0) (coeff 3 0 neighbour) (coeff 4 0 0)

theorem base_pos (x : Point) : 0 ≤ base x :=
  mul_nonneg (by norm_num [alpha]) ((order (by decide : 2*3 < 10)).2 x)

theorem growth_pos {r : ℝ} (hr : 0 ≤ r) : 0 ≤ growth r :=
  mul_nonneg (by unfold A width alpha; positivity) hr

theorem integrate {r : ℝ} (_hr : 0 ≤ r) (hu : (q:ℝ) ≤ pTwo + width/20) {f : ℝ≥0∞}
    (hf : f ≤ ENNReal.ofReal (A^4*r)) :
    3 * (amount start q * f) ≤ ENNReal.ofReal (growth r) := by
  have hm : amount start q ≤ ENNReal.ofReal width := by
    apply ENNReal.ofReal_le_ofReal
    change 20*((q:ℝ)-pTwo) ≤ width
    linarith
  apply (mul_le_mul_right (mul_le_mul' hm hf) 3).trans
  rw [← ENNReal.ofReal_mul (by norm_num [width]),growth,mul_assoc 3,mul_assoc 3,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  simp [mul_assoc]

/-- NB4, lines 830–837. Apply the integrated comparison before passage
to the critical point. The second step keeps the exact return integral. -/
theorem subcritical (h : Prefixes.Initial) (hb : Tails.ConnectionBK nnSteps q)
    (hl : start ≤ q) (hp : q < pc nnSteps) (hu : (q:ℝ) ≤ pTwo + width/20)
    (hf : Inversion.FourierCeiling nnSteps q A) (x : Point) :
    cube q x ≤ ENNReal.ofReal (base x + growth (coeff 4 0 0)) ∧
    conv J (cube q) x ≤ ENNReal.ofReal (base neighbour + growth (walkIntegral nnSteps 4)) := by
  have hh := triple hl hb
  rw [ENNReal.ofReal_add (base_pos x) (growth_pos ((order (by decide)).2 _)),
    ENNReal.ofReal_add (base_pos neighbour) (growth_pos walk_nonneg)]
  refine ⟨(hh x).trans (add_le_add (start_bound h x)
    (integrate ((order (by decide)).2 _) hu (one_step hp hf x))),?_⟩
  apply (conv_mono (le_refl J) hh x).trans
  rw [Spread.conv_add,Pi.add_apply]
  apply add_le_add (start_step h x)
  rw [conv_comm J,conv_scale,conv_scale,conv_comm _ J]
  exact integrate walk_nonneg hu (two_step hp hf x)

theorem bar (h : ∀ x, cube (pc nnSteps) x ≤ ENNReal.ofReal (base x + growth (coeff 4 0 0))) :
    barTriangle ≤ ENNReal.ofReal B := by
  have hh : B = max (base 0 - 1) (base neighbour) + growth (coeff 4 0 0) := rfl
  have hn : 0 ≤ B := by
    rw [hh]
    exact add_nonneg (le_max_of_le_right (base_pos _)) (growth_pos ((order (by decide)).2 _))
  refine iSup_le fun x => tsub_le_iff_right.mpr ((h x).trans ?_)
  by_cases hx : x = 0
  · subst x
    rw [ite_eq_left rfl,← ENNReal.ofReal_one,← ENNReal.ofReal_add hn zero_le_one,hh]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (base 0-1) (base neighbour)])
  rw [ite_eq_right hx,add_zero,hh]
  exact ENNReal.ofReal_le_ofReal (add_le_add (le_max_of_le_right
    (mul_le_mul_of_nonneg_left ((spatial green_input x).1 hx) (by norm_num [alpha]))) le_rfl)

theorem opened (hp : (pc nnSteps : ℝ) < pTwo + width/20)
    (h : ∀ x, conv J (cube (pc nnSteps)) x ≤
      ENNReal.ofReal (base neighbour + growth (walkIntegral nnSteps 4))) :
    openTriangle ≤ ENNReal.ofReal V := by
  apply le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (show 20*(pc nnSteps:ℝ) ≤ 20*pTwo + width by linarith)) (iSup_le h))
  rw [← ENNReal.ofReal_mul (by norm_num [pTwo,width]),two_identity]
  exact le_rfl

/-- NB4, lines 830–842. The origin loses exactly one. The second
majorant uses the average at a neighbour and the signed three-term integral. -/
theorem critical (h : Prefixes.Initial) (hb : ∀ p, Tails.ConnectionBK nnSteps p)
    (hl : start < pc nnSteps) (hp : (pc nnSteps:ℝ) < pTwo + width/20)
    (hf : ∀ p, start ≤ p → p < pc nnSteps → Inversion.FourierCeiling nnSteps p A) :
    barTriangle ≤ ENNReal.ofReal B ∧ openTriangle ≤ ENNReal.ofReal V := by
  have hh := transfer hl (B := fun x => ENNReal.ofReal (base x + growth (coeff 4 0 0)))
    (V := fun _ => ENNReal.ofReal (base neighbour + growth (walkIntegral nnSteps 4)))
    (fun q hq ht => subcritical h (hb q) hq ht
      ((show (q:ℝ) < (pc nnSteps:ℝ) from ht).trans hp).le (hf q hq ht))
  exact ⟨bar fun x => (hh x).1,opened hp fun x => (hh x).2⟩

/-- NB5, lines 842–844. The five exact enclosures for the real inverse
coefficients are the required part of the Q07 computation. -/
structure Enclosures : Prop where
  second : coeff 2 0 0 < 120561/100000
  third_lower : 150817/100000 < coeff 3 0 0
  third_upper : coeff 3 0 0 < 150818/100000
  adjacent : coeff 3 0 neighbour < 30257/100000
  fourth : coeff 4 0 0 < 220269/100000

/-- R19, lines 617–622. NB5 and the retained subtraction already
imply the strict return-integral test 0.405. -/
theorem return_test (h : Enclosures) : walkIntegral nnSteps 4 < 405/1000 := by
  rw [two_identity]
  linarith [h.second,h.third_lower,h.fourth]

/-- NB6, lines 833–836. Discharge the two actual critical suprema
from NB5 and the spatial and Fourier starting data. -/
theorem bounds (h : Prefixes.Initial) (hb : ∀ p, Tails.ConnectionBK nnSteps p)
    (hl : start < pc nnSteps) (hp : (pc nnSteps:ℝ) < pTwo + width/20)
    (hf : ∀ p, start ≤ p → p < pc nnSteps → Inversion.FourierCeiling nnSteps p A)
    (he : Enclosures) :
    barTriangle < ENNReal.ofReal (38464/100000) ∧ openTriangle < ENNReal.ofReal (29280/100000) := by
  obtain ⟨hB,hV⟩ := critical h hb hl hp hf
  exact critical_bounds hB hV he.second he.third_lower he.third_upper he.adjacent he.fourth

end C710.Triangle
