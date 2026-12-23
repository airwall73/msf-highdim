module

public import C710.Proofs.Smeared

@[expose] public section


/-! The two weights in §2.2 and their transfer to the kernels of §2.3. -/

noncomputable section
namespace C710.Lace

open Filter Finset

variable {d : ℕ} {S : Set (Site d)} {f T : Site d → ℝ} {a b q : ℝ}

theorem bracket_pos (x : Site d) : 0 < bracket x := by unfold bracket; positivity

theorem weight_nonneg (b : ℝ) (x : Site d) : 0 ≤ bracket x ^ b :=
  Real.rpow_nonneg (bracket_pos x).le _

/-- Lines 168–172. A global position-space bound T(x) ≤ C r^(-a),
written with the weight on the left. -/
def Decay (T : Site d → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, bracket x ^ a * |T x| ≤ C

/-- Lines 168–172. Absolute moment (6) corresponds to b = 9/4 and q = 1.
The weighted power sum in (7) uses q = 5/3. -/
def Moment (f : Site d → ℝ) (b q : ℝ) : Prop :=
  Summable (fun x => (bracket x ^ b * |f x|) ^ q)

theorem moment_one : Moment f b 1 ↔ Summable (fun x => bracket x ^ b * |f x|) := by
  simp [Moment]

theorem moment_lp : Moment f b (5 / 3) ↔ weightedLp f b := by
  simp only [Moment, weightedLp, abs_mul, abs_of_nonneg (weight_nonneg b _)]

/-- L15, lines 195 and 275–276. The off-origin estimate alone is enough
to transfer weighted summability from a positive majorant. -/
theorem moment_of_bound {g : Site d → ℝ} (hq : 0 ≤ q)
    (hg : Summable (fun x => (bracket x ^ b * g x) ^ q))
    (h : ∀ x ≠ 0, |f x| ≤ g x) : Moment f b q := by
  let F := fun x => if x = 0 then 0 else (bracket x ^ b * |f x|) ^ q
  have hn (x) : 0 ≤ (bracket x ^ b * |f x|) ^ q :=
    Real.rpow_nonneg (mul_nonneg (weight_nonneg _ _) (abs_nonneg _)) _
  have hh : Summable (fun x => if x = 0 then 0 else (bracket x ^ b * g x) ^ q) :=
    hg.congr_cofinite (by filter_upwards [eventually_cofinite_ne 0] with x hx; simp [hx])
  have hs : Summable F := by
    apply hh.of_nonneg_of_le
    · intro x
      unfold F
      split <;> simp [hn]
    intro x
    unfold F
    split
    · exact le_rfl
    · exact Real.rpow_le_rpow (mul_nonneg (weight_nonneg _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (h x (by assumption)) (weight_nonneg _ _)) hq
  exact hs.congr_cofinite (by filter_upwards [eventually_cofinite_ne 0] with x hx; simp [F, hx])

/-- K02, lines 309 and 320–322. Add the point mass to Π. -/
def numerator (f : Site d → ℝ) (x : Site d) : ℝ :=
  (if x = 0 then 1 else 0) + f x

/-- K02, line 309. The signed real convolution D*N. -/
def average (S : Set (Site d)) (N : Site d → ℝ) (x : Site d) : ℝ :=
  ∑' y, stepKernel S y * N (x - y)

/-- K02, lines 309 and 320–322. F = δ₀ − z D*N. -/
def denominator (S : Set (Site d)) (z : ℝ) (f : Site d → ℝ) (x : Site d) : ℝ :=
  (if x = 0 then 1 else 0) - z * average S (numerator f) x

/-- D00, lines 320–322. Changing the origin term preserves each weighted sum. -/
theorem numerator_moment (h : Moment f b q) : Moment (numerator f) b q := by
  unfold Moment at *
  apply h.congr_cofinite
  filter_upwards [eventually_cofinite_ne (0 : Site d)] with x hx
  simp [numerator, hx]

theorem average_sum (hf : S.Finite) (N : Site d → ℝ) (x : Site d) :
    average S N x = (degree S : ℝ)⁻¹ * ∑ y ∈ hf.toFinset, N (x - y) := by
  rw [average, tsum_eq_sum (s := hf.toFinset), mul_sum]
  · refine sum_congr rfl fun y hy => ?_
    rw [stepKernel, Set.indicator_of_mem (hf.mem_toFinset.mp hy)]
  · intro y hy
    have hn : y ∉ S := fun hm => hy (hf.mem_toFinset.mpr hm)
    simp [stepKernel, hn]

/-- D00, lines 320–322. A signed multiple of the finite step average of N,
with an arbitrary change at zero, preserves the weighted power sum. -/
theorem denominator_moment (hf : S.Finite) (z : ℝ) (hb : 0 ≤ b) (hq : 0 < q)
    (h : Moment f b q) : Moment (denominator S z f) b q := by
  let N := numerator f
  let A := fun x => |N x| + ∑ y ∈ hf.toFinset, |N (x - y)|
  let c := |z * (degree S : ℝ)⁻¹|
  have hc : 0 ≤ c := abs_nonneg _
  have hn (x) : 0 ≤ A x := add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hs : Summable (fun x => (bracket x ^ b * A x) ^ q) :=
    Tails.shifts (T := fun x => |N x|) (fun _ => abs_nonneg _) hb hq
      (numerator_moment h) hf.toFinset
  apply moment_of_bound (g := fun x => c * A x) hq.le
  · refine (hs.mul_left (c ^ q)).congr fun x => ?_
    rw [← Real.mul_rpow hc (mul_nonneg (weight_nonneg _ _) (hn x)), mul_left_comm]
  intro x hx
  rw [denominator, ite_eq_right hx, zero_sub, abs_neg, average_sum hf, ← mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (le_add_of_nonneg_left (abs_nonneg _))) hc

/-- D00, lines 320–327. Transfer both estimates to exactly the N and F used
in the hypotheses of the deconvolution lemma. -/
theorem transfer (hf : S.Finite) (z : ℝ) (hb : 0 ≤ b)
    (hA : Moment f (9 / 4) 1) (hP : weightedLp f b) :
    Summable (fun x => bracket x ^ (9 / 4 : ℝ) *
      (|numerator f x| + |denominator S z f x|)) ∧
    weightedLp (numerator f) b ∧ weightedLp (denominator S z f) b := by
  have h := moment_lp.mpr hP
  refine ⟨?_, moment_lp.mp (numerator_moment h),
    moment_lp.mp (denominator_moment hf z hb (by norm_num) h)⟩
  simp_rw [mul_add]
  exact (moment_one.mp (numerator_moment hA)).add
    (moment_one.mp (denominator_moment hf z (by norm_num) (by norm_num) hA))

end C710.Lace
