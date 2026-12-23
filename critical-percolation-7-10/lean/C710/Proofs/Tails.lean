module

public import C710.Proofs.Diagrams

@[expose] public section


/-! Spatial estimates of §2.1. Nonnegative sums are tested on arbitrary
finite subsets so that a divergent real series cannot satisfy a bound. -/

noncomputable section
namespace C710.Tails

open MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {S : Set (Site d)} {T : Site d → ℝ} {C L : ℝ}

/-- T03 and T05, lines 136–145. The Plancherel weight, divided by its lower
bound on the coordinate tail, controls every finite partial sum. Deriving
these weights from the subcritical Fourier estimates remains an input. -/
def CoordinateBounds (T : Site d → ℝ) (C L : ℝ) : Prop :=
  ∀ i : Fin d, ∃ w : Site d → ℝ, (∀ x, 0 ≤ w x) ∧
    (∀ x, L ≤ ‖x i‖ → 1 ≤ w x) ∧
    ∀ s : Finset (Site d), ∑ x ∈ s, w x * T x ^ 2 ≤ C / L ^ 3

/-- T06, lines 143–145. Each site on the tail contributes at least its
squared weight to the sum over coordinates. -/
theorem sum_coordinates (hL : 0 < L) (hc : CoordinateBounds T C L)
    (s : Finset (Site d)) (hs : ∀ x ∈ s, L ≤ ‖x‖) :
    ∑ x ∈ s, T x ^ 2 ≤ (d : ℝ) * C / L ^ 3 := by
  unfold CoordinateBounds at hc
  choose w hn hw hb using hc
  calc
    _ ≤ ∑ x ∈ s, ∑ i : Fin d, w i x * T x ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have hi := mt (pi_norm_lt_iff hL).mpr (hs x hx).not_gt
      push Not at hi
      obtain ⟨i, hi⟩ := hi
      exact (le_mul_of_one_le_left (sq_nonneg _) (hw i x hi)).trans
        (Finset.single_le_sum (f := fun j => w j x * T x ^ 2)
          (fun j _ => mul_nonneg (hn j x) (sq_nonneg _)) (Finset.mem_univ i))
    _ ≤ ∑ _ : Fin d, C / L ^ 3 := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => hb i s
    _ = _ := by simp [mul_div_assoc]

/-- T06, lines 128–129 and 135–147. Pass the uniform subcritical bound to
the critical function via T04, on every finite subset of the tail. -/
theorem critical_tail {a : unitInterval} (ha : a < pc S)
    (hc : ∀ p : unitInterval, a < p → p < pc S → ∀ L ≥ 8, CoordinateBounds (tau S p) C L)
    (hL : 8 ≤ L) (s : Finset (Site d)) (hs : ∀ x ∈ s, L ≤ ‖x‖) :
    ∑ x ∈ s, tau S (pc S) x ^ 2 ≤ (d : ℝ) * C / L ^ 3 := by
  obtain ⟨u, hm, hu, ht⟩ := exists_seq_strictMono_tendsto' ha
  have hl : Tendsto (fun n => ∑ x ∈ s, tau S (u n) x ^ 2) atTop
      (𝓝 (∑ x ∈ s, tau S (pc S) x ^ 2)) :=
    tendsto_finsetSum _ fun x _ => (Coupling.tau_tendsto S hm.monotone ht x).pow 2
  exact le_of_tendsto hl (Eventually.of_forall fun n =>
    sum_coordinates (by linarith : 0 < L) (hc _ (hu n).1 (hu n).2 L hL) s hs)

/-- T06, lines 128–129. The actual series on the complement of B_L converges
and satisfies the same estimate as its finite subsums. -/
theorem square_series (h : ∀ s : Finset (Site d), (∀ x ∈ s, L ≤ ‖x‖) →
    ∑ x ∈ s, T x ^ 2 ≤ C / L ^ 3) :
    Summable (fun x => if L < ‖x‖ then T x ^ 2 else 0) ∧
    (∑' x, if L < ‖x‖ then T x ^ 2 else 0) ≤ C / L ^ 3 := by
  have hb (s : Finset (Site d)) : (∑ x ∈ s, if L < ‖x‖ then T x ^ 2 else 0) ≤ C / L ^ 3 := by
    rw [← Finset.sum_filter]
    exact h _ fun _ hx => (Finset.mem_filter.mp hx).2.le
  have hs := summable_of_sum_le (fun x => by split <;> positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- Equation (4), lines 126–131. Common bounds on nonnegative T at large
scales. The tail also includes the boundary of the box. -/
structure Bounds (T : Site d → ℝ) (C : ℝ) : Prop where
  const : 0 ≤ C
  nonneg : ∀ x, 0 ≤ T x
  mass : ∀ L ≥ 8, ∀ s : Finset (Site d), (∀ x ∈ s, ‖x‖ ≤ L) → ∑ x ∈ s, T x ≤ C * L ^ 2
  tail : ∀ L ≥ 8, ∀ s : Finset (Site d), (∀ x ∈ s, L ≤ ‖x‖) → ∑ x ∈ s, T x ^ 2 ≤ C / L ^ 3
  point : ∀ x, T x ≤ C / bracket x ^ 4

/-- TAIL, lines 126–153. Combine T02, T06 and T08 with a single constant. -/
theorem bounds {a : unitInterval} {A B D : ℝ} (ha : a < pc S)
    (hT02 : ∀ L ≥ 8, ∀ s : Finset (Site d), (∀ x ∈ s, ‖x‖ ≤ L) →
      ∑ x ∈ s, tau S (pc S) x ≤ A * L ^ 2)
    (hc : ∀ p : unitInterval, a < p → p < pc S → ∀ L ≥ 8, CoordinateBounds (tau S p) B L)
    (hT08 : ∀ x, tau S (pc S) x ≤ D / bracket x ^ 4) :
    ∃ C, Bounds (tau S (pc S)) C := by
  let M := max (max 0 A) (max ((d : ℝ) * B) D)
  have ha' : A ≤ M := le_max_of_le_left (le_max_right _ _)
  have hb : (d : ℝ) * B ≤ M := le_max_of_le_right (le_max_left _ _)
  have hd : D ≤ M := le_max_of_le_right (le_max_right _ _)
  refine ⟨M, le_max_of_le_left (le_max_left _ _), fun _ => measureReal_nonneg, ?_, ?_, ?_⟩
  · exact fun L hL s hs => (hT02 L hL s hs).trans (mul_le_mul_of_nonneg_right ha' (sq_nonneg _))
  · intro L hL s hs
    exact (critical_tail ha hc hL s hs).trans (div_le_div_of_nonneg_right hb
      (pow_nonneg (by linarith) _))
  · exact fun x => (hT08 x).trans (div_le_div_of_nonneg_right hd (by positivity))

/-- T09, lines 155–158. A power sum estimate on each dyadic annulus, tested
on all finite subsets, with exponent e and constant A. -/
def ShellBound (T : Site d → ℝ) (q e A : ℝ) : Prop :=
  ∀ L ≥ (8 : ℝ), ∀ s : Finset (Site d), (∀ x ∈ s, L ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L) →
    ∑ x ∈ s, T x ^ q ≤ A * L ^ e

theorem between {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) (hq' : q ≤ 2) :
    x ^ q ≤ x + x ^ 2 := by
  rcases hx.eq_or_lt with rfl | h
  · simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  rcases le_total x 1 with h1 | h1
  · have hu := Real.rpow_le_rpow_of_exponent_ge h h1 hq
    rw [Real.rpow_one] at hu
    exact hu.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have hu := Real.rpow_le_rpow_of_exponent_le h1 hq'
    norm_num at hu
    exact hu.trans (le_add_of_nonneg_left hx)

/-- T09, lines 155–157. Interpolate the mass and squared tail by comparing
(L⁵T)^q with L⁵T + (L⁵T)² on the shell. -/
theorem shell_low (h : Bounds T C) {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2) :
    ShellBound T q (7 - 5 * q) (5 * C) := by
  intro L hL s hs
  have hl : 0 < L := by linarith
  have hm := h.mass (2 * L) (by linarith) s fun x hx => (hs x hx).2
  have ht := h.tail L hL s fun x hx => (hs x hx).1
  have he : L ^ (5 * q) = (L ^ 5) ^ q := by
    simpa using Real.rpow_natCast_mul hl.le 5 q
  rw [Real.rpow_sub hl, he, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  norm_num
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ s, (T x * L ^ 5 + (T x ^ 2) * (L ^ 5) ^ 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← Real.mul_rpow (h.nonneg x) (by positivity), ← mul_pow]
      exact between (mul_nonneg (h.nonneg x) (by positivity)) hq hq'
    _ ≤ C * (2 * L) ^ 2 * L ^ 5 + C / L ^ 3 * (L ^ 5) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
        (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = _ := by field_simp; ring

/-- T09, lines 157–158. For q ≥ 2 extract the pointwise fourth-power
decay for the excess exponent q − 2, then sum the squares. -/
theorem shell_high (h : Bounds T C) {q : ℝ} (hq : 2 ≤ q) :
    ShellBound T q (5 - 4 * q) (C * C ^ (q - 2)) := by
  intro L hL s hs
  have hl : 0 < L := by linarith
  have hc := h.const
  have ht := h.tail L hL s fun x hx => (hs x hx).1
  calc
    _ ≤ ∑ x ∈ s, T x ^ 2 * (C / L ^ 4) ^ (q - 2) := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hbr : L ≤ bracket x := by unfold bracket; linarith [(hs x hx).1]
      have hp := (h.point x).trans (div_le_div_of_nonneg_left hc (by positivity)
        (pow_le_pow_left₀ hl.le hbr 4))
      have he := Real.rpow_add_of_nonneg (h.nonneg x) (by norm_num : (0 : ℝ) ≤ 2)
        (sub_nonneg.mpr hq)
      rw [show 2 + (q - 2) = q by ring] at he
      norm_num at he
      rw [he]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h.nonneg x) hp (sub_nonneg.mpr hq))
        (sq_nonneg _)
    _ ≤ C / L ^ 3 * (C / L ^ 4) ^ (q - 2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by
      have he : (L ^ 4) ^ (q - 2) = L ^ (4 * (q - 2)) := by
        simpa using (Real.rpow_natCast_mul hl.le 4 (q - 2)).symm
      rw [Real.div_rpow hc (by positivity), he,
        show 5 - 4 * q = -(3 + 4 * (q - 2)) by ring,
        Real.rpow_neg hl.le, Real.rpow_add hl]
      norm_num
      ring

end C710.Tails
