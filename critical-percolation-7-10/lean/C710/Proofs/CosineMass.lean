module

public import C710.Proofs.SecondFourier
public import C710.Proofs.InteriorBounds
public import C710.Proofs.Torus

@[expose] public section


/-! Section 3. From uniform directional cosine bounds to absolute second moments. -/
noncomputable section
namespace C710.Spectral

open Filter Topology Finset Lace Criterion Deconvolution Deconvolution.Endpt

variable {d j : ℕ} {S : Set (Site d)} {f N F T : Site d → ℝ} {B c : ℝ}
  {k : Frequency d} {i : Fin d} {p : unitInterval}

open Symbol

/-- S14, line 506. One joint allowance for the absolute mass and all
normalized cosine losses. A finite-subset bound avoids implicit summability. -/
structure CosineMass (S : Set (Site d)) (f : Site d → ℝ) : Prop where
  sum : Summable f
  mass : (∑' x, |f x|) ≤ 181/1000
  bound : ∀ k ∈ torusBox d, ∀ s : Finset (Site d),
    ∑ x ∈ s, |f x| * (1 - Real.cos (phase k x)) ≤
      (181/1000 - ∑' x, |f x|) * (1-stepSymbol S k)

theorem CosineMass.loss (hf : CosineMass S f) (hk : k ∈ torusBox d) :
    (∑' x, |f x| * (1 - Real.cos (phase k x))) ≤
      (181/1000 - ∑' x, |f x|) * (1-stepSymbol S k) := by
  have hn (x) := mul_nonneg (abs_nonneg (f x)) (sub_nonneg.mpr (Real.cos_le_one (phase k x)))
  exact (summable_of_sum_le hn (hf.bound k hk)).tsum_le_of_sum_le (hf.bound k hk)

theorem small_axis (s : Finset (Site d)) (i : Fin d) :
    ∃ t : ℝ, 0 < t ∧ Pi.single i t ∈ torusBox d ∧
      ∀ x ∈ s, |t*(x i : ℝ)| ≤ Real.pi := by
  let M := 1 + ∑ x ∈ s, |(x i:ℝ)|
  have hm : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hp : 0 < M := zero_lt_one.trans_le hm
  let t := Real.pi/M
  have ht : 0 < t := div_pos Real.pi_pos hp
  have ht' : t ≤ Real.pi := div_le_self Real.pi_pos.le hm
  have hb (j : Fin d) : |(Pi.single i t : Frequency d) j| ≤ Real.pi := by
    by_cases hj : j = i
    · simpa [hj,abs_of_pos ht] using ht'
    · simpa [hj] using Real.pi_pos.le
  refine ⟨t,ht,⟨fun j => (abs_le.mp (hb j)).1,fun j => (abs_le.mp (hb j)).2⟩,?_⟩
  intro x hx
  rw [abs_mul,abs_of_pos ht]
  have hh : |(x i:ℝ)| ≤ M := (single_le_sum (f := fun y => |(y i:ℝ)|)
    (fun _ _ => abs_nonneg _) hx).trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_left hh ht.le).trans_eq (div_mul_cancel₀ _ hp.ne')

/-- S15, line 506. Take a small enough axis step for the given finite
subset. The uniform bound is independent of that step and of the subset. -/
theorem CosineMass.axis (hf : CosineMass S f) {A : ℝ} (hA : 0 < A)
    (hu : ∀ k, 1-stepSymbol S k ≤ A*frequencyNorm k ^ 2)
    (s : Finset (Site d)) (i : Fin d) :
    ∑ x ∈ s, (x i : ℝ)^2 * |f x| ≤ Real.pi^2 * A := by
  obtain ⟨t,ht,hk,hx⟩ := small_axis s i
  have hr : frequencyNorm (Pi.single i t) ^ 2 = t^2 := by
    rw [frequencyNorm,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    simp [Pi.single_apply,ite_pow]
  have hw := hu (Pi.single i t)
  rw [hr] at hw
  have hm : 181/1000 - ∑' x, |f x| ≤ 1 := by
    have ht' : 0 ≤ ∑' x, |f x| := tsum_nonneg fun _ => abs_nonneg _
    linarith
  have hL := (hf.bound _ hk s).trans ((mul_le_mul_of_nonneg_left hw
    (sub_nonneg.mpr hf.mass)).trans (mul_le_of_le_one_left (by positivity) hm))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [mul_sum]
  calc
    _ ≤ Real.pi^2 * ∑ x ∈ s, |f x| * (1-Real.cos (phase (Pi.single i t) x)) := by
      rw [mul_sum]
      refine sum_le_sum fun x hxs => ?_
      have ha := Torus.quadratic_cos (hx x hxs)
      rw [div_pow,sq_abs,← mul_div_assoc] at ha
      have hh := (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mp ha
      rw [show phase (Pi.single i t) x = t*(x i:ℝ) by simp [phase,Pi.single_apply]]
      apply le_trans _ (mul_left_comm (Real.pi^2) |f x| _).ge
      rw [← mul_assoc, mul_comm _ |f x|]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t*(x i:ℝ))]) (abs_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans_eq (by ring)

theorem bracket_square (x : Site d) :
    bracket x ^ 2 ≤ 2 + 2 * ∑ i, (x i:ℝ)^2 := by
  have hh : ‖x‖ ≤ Real.sqrt (∑ i, (x i:ℝ)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Int.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).mpr
      (by
        rw [sq_abs]
        exact single_le_sum (f := fun j => (x j:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have hh' := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hh'
  unfold bracket
  nlinarith [sq_nonneg (‖x‖-1)]

/-- S15, line 506. Sum the coordinate tests, then take all finite subsets. -/
theorem CosineMass.weight (hf : CosineMass S f) {A : ℝ} (hA : 0 < A)
    (hu : ∀ k, 1-stepSymbol S k ≤ A*frequencyNorm k ^ 2) :
    Finite f ∧ Spectral.mass f ≤ 2 + 2 * (d:ℝ) * (Real.pi^2 * A) := by
  have hb (s : Finset (Site d)) :
      ∑ x ∈ s, bracket x ^ 2 * |f x| ≤ 2 + 2 * (d:ℝ) * (Real.pi^2 * A) := by
    have ha : ∑ x ∈ s, |f x| ≤ 1 :=
      (hf.sum.abs.sum_le_tsum s (fun _ _ => abs_nonneg _)).trans (hf.mass.trans (by norm_num))
    have hh := sum_le_sum (s := univ) fun i _ => hf.axis hA hu s i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at hh
    apply (sum_le_sum (s := s) (fun x _ => mul_le_mul_of_nonneg_right (bracket_square x)
      (abs_nonneg (f x)))).trans
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,sum_mul]
    linarith
  have hs := summable_of_sum_le (fun x => mul_nonneg (sq_nonneg (bracket x)) (abs_nonneg (f x))) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

end C710.Spectral
