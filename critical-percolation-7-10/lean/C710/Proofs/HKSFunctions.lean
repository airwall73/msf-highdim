module

public import C710.Proofs.SubcriticalMoment
public import C710.Proofs.Walk

@[expose] public section


/-! Section 3. The regular-frequency versions of the HKS bootstrap functions. -/
noncomputable section
namespace C710.HKS

open MeasureTheory Filter Topology Finset Lace Criterion Bootstrap
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q r a : unitInterval} {T : Site d → ℝ}

open Symbol

def green (S : Set (Site d)) (k : Frequency d) := (1-stepSymbol S k)⁻¹

def comparison (S : Set (Site d)) (k l : Frequency d) :=
  (1-stepSymbol S k) * ((green S (l+k) + green S (l-k)) / 2 * green S l +
    4 * green S (l+k) * green S (l-k))

/-- S02 and X02, lines 444–450. Every denominator must be regular.
The shifted frequencies are evaluated via the periodic Fourier series. -/
def regular (S : Set (Site d)) (k l : Frequency d) : Prop :=
  k ∈ torusBox d ∧ l ∈ torusBox d ∧ 0 < 1-stepSymbol S k ∧
  0 < 1-stepSymbol S l ∧ 0 < 1-stepSymbol S (l+k) ∧ 0 < 1-stepSymbol S (l-k)

def product (S : Set (Site d)) (p : unitInterval) (k : Frequency d) :=
  z S p * stepSymbol S k * (fourier (tau S p) k).re

def delta (S : Set (Site d)) (p : unitInterval) (k l : Frequency d) :=
  (product S p (l+k) + product S p (l-k)) / 2 - product S p l

open Classical in
def test (S : Set (Site d)) (p : unitInterval) (t : Frequency d × Frequency d) :=
  if regular S t.1 t.2 then |delta S p t.1 t.2| / comparison S t.1 t.2 else 0

def g2 (S : Set (Site d)) (p : unitInterval) := sSup (profile S p '' torusBox d)
def g3 (S : Set (Site d)) (p : unitInterval) := sSup (Set.range (test S p))

/-- S02, lines 444–450. The comparison is at least the unshifted loss. -/
theorem comparison_le (h : Admissible S) (hne : S.Nonempty)
    {k l : Frequency d} (hr : regular S k l) :
    1-stepSymbol S k ≤ comparison S k l := by
  obtain ⟨_,_,hk,hl,ha,hb⟩ := hr
  have ht (x : Frequency d) (hx : 0 < 1 - stepSymbol S x) : 1/2 ≤ green S x := by
    rw [green,← one_div]
    exact one_div_le_one_div_of_le hx (by linarith [(abs_le.mp (step_abs_le h.finite hne x)).1])
  have hg := ht _ hl
  have h₁ := ht _ ha
  have h₂ := ht _ hb
  apply le_mul_of_one_le_right hk.le
  apply le_add_of_nonneg_of_le (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem line_sum (h : Admissible S) (hs : Summable (tau S p)) :
    Summable (line S p) := (average_summable h.finite hs).mul_left _

theorem line_symbol (h : Admissible S) (hs : Summable (tau S p)) (k : Frequency d) :
    (fourier (line S p) k).re = product S p k := by
  have hh := (average_eq h.finite hs k).mul_left (z S p : ℂ)
  have he : fourier (line S p) k =
      (z S p:ℂ) * (fourier (stepKernel S) k * fourier (tau S p) k) := by
    rw [← hh.tsum_eq]
    exact tsum_congr fun x => by simp [line,mul_assoc]
  rw [he,← Walk.real_step h]
  simp [product,mul_assoc]

/-- S13, lines 444–450 and 502–506. The second difference has a cosine
loss, even arbitrarily close to the singular set of the comparison. -/
theorem delta_sum (h : Admissible S) (hs : Summable (tau S p)) (k l : Frequency d) :
    HasSum (fun x => line S p x * (Real.cos (phase l x) * (Real.cos (phase k x)-1)))
      (delta S p k l) := by
  have ha (t) := cosine_sum (line_sum h hs) t
  simp only [line_symbol h hs] at ha
  refine (((ha (l+k)).add (ha (l-k))).div_const 2 |>.sub (ha l)).congr_fun fun x => ?_
  rw [show phase (l+k) x = phase l x + phase k x by simp [phase,add_mul,sum_add_distrib],
    show phase (l-k) x = phase l x - phase k x by simp [phase,sub_mul,sum_sub_distrib],
    Real.cos_add,Real.cos_sub]
  ring

theorem angular_bound (h : Admissible S) (hne : S.Nonempty)
    {C : ℝ} (hc : 0 < C) (hg : ∀ k ∈ torusBox d, frequencyNorm k ^ 2 ≤ C*(1-stepSymbol S k))
    {k l : Frequency d} (hr : regular S k l) (x : Site d) :
    |Real.cos (phase l x) * (Real.cos (phase k x)-1)| ≤
      (d:ℝ)^2 * C * comparison S k l * bracket x ^ 2 := by
  have hu := cos_defect (phase k x)
  have h0 : 0 ≤ defect (phase k x) := (defect_bounds _).1
  have h₁ : |Real.cos (phase k x)-1| ≤ phase k x ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    nlinarith [mul_nonneg (sq_nonneg (phase k x)) h0]
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (phase_bound k x) 2
  rw [sq_abs,mul_pow,mul_pow] at h₂
  apply (h₁.trans h₂).trans
  have h₃ := (hg k hr.1).trans (mul_le_mul_of_nonneg_left (comparison_le h hne hr) hc.le)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₃ (sq_nonneg (bracket x)))
    (sq_nonneg (d:ℝ))).trans_eq (by ring)

end C710.HKS
