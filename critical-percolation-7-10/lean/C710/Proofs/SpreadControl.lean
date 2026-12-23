module

public import C710.Proofs.SecondFourier
public import C710.Proofs.HKSBootstrap

@[expose] public section


/-! Uniform control of the two ordinary lace multipliers in section 3. -/
noncomputable section
namespace C710.Spectral

open Filter Topology Finset Lace Criterion Deconvolution Deconvolution.Endpt

variable {d j : ℕ} {S : Set (Site d)} {f N F T : Site d → ℝ} {B c : ℝ}
  {k : Frequency d} {i : Fin d} {p : unitInterval}

theorem from_upper {g : Site d → ℝ} (he : ∀ x, f (-x) = f x)
    (hu : HasSum g B) (hh : ∀ x, bracket x ^ 2 * |f x| ≤ g x) : Controlled f B := by
  have hs := hu.summable.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _)) hh
  exact ⟨hs,he,(hs.tsum_le_tsum hh hu.summable).trans_eq hu.tsum_eq⟩

theorem Controlled.mono (hf : Controlled f B) (h : B ≤ c) : Controlled f c :=
  ⟨hf.finite,hf.even,hf.le.trans h⟩

theorem Controlled.num (hf : Controlled f B) : Controlled (numerator f) (1+B) := by
  refine Controlled.mono (from_upper (g := fun x => (if x = 0 then 1 else 0) + bracket x ^ 2 * |f x|)
    (fun x => by simp [numerator,hf.even]) ((hasSum_ite_eq (0:Site d) (1:ℝ)).add
      (Summable.hasSum hf.finite)) ?_) (add_le_add le_rfl hf.le)
  intro x
  by_cases hx : x = 0
  · simpa [hx,numerator,bracket] using abs_add_le (1:ℝ) (f 0)
  simp [hx,numerator]

theorem even_average (h : Admissible S) (he : ∀ x, N (-x) = N x) (x : Site d) :
    average S N (-x) = average S N x := by
  rw [average_sum h.finite,average_sum h.finite]
  have hn (y : Site d) (hy : y ∈ h.finite.toFinset) : -y ∈ h.finite.toFinset :=
    h.finite.mem_toFinset.mpr (h.symmetric _ (h.finite.mem_toFinset.mp hy))
  congr 1
  refine sum_bij (fun y _ => -y) hn (fun _ _ _ _ hh => neg_injective hh)
    (fun y hy => ⟨-y,hn y hy,neg_neg _⟩) ?_
  intro y _
  rw [show -x-y = -(x- -y) by abel,he]

theorem translate_bound (x y : Site d) : bracket x ≤ bracket y * bracket (x-y) := by
  have hh := norm_add_le (x-y) y
  rw [sub_add_cancel] at hh
  unfold bracket
  linarith [mul_nonneg (norm_nonneg y) (norm_nonneg (x-y))]

def shiftCost (s : Finset (Site d)) := ∑ y ∈ s, bracket y ^ 2

theorem majorant (hf : Finite N) (s : Finset (Site d)) :
    HasSum (fun x => ∑ y ∈ s, bracket y ^ 2 * (bracket (x-y) ^ 2 * |N (x-y)|))
      (shiftCost s * mass N) := by
  unfold shiftCost
  rw [sum_mul]
  exact hasSum_sum fun y _ => ((Equiv.subRight y).hasSum_iff.mpr
    (Summable.hasSum hf)).mul_left _

/-- SF, line 511. The finite step operator preserves uniform absolute
second moments. Here zD contributes a factor p ≤ 1 for each translate. -/
theorem Controlled.denom (h : Admissible S) (hne : S.Nonempty) (p : unitInterval)
    (hf : Controlled (numerator f) B) :
    Controlled (denominator S (z S p) f) (1+shiftCost h.finite.toFinset * B) := by
  let N := numerator f
  let s := h.finite.toFinset
  have hc : 0 ≤ shiftCost s := sum_nonneg fun _ _ => sq_nonneg _
  have hm := Symbol.card_pos h.finite hne
  have hz (x : Site d) : z S p * average S N x = (p:ℝ) * ∑ y ∈ s, N (x-y) := by
    rw [z,average_sum h.finite]
    unfold s
    field_simp
  have he (x : Site d) : denominator S (z S p) f (-x) = denominator S (z S p) f x := by
    simp [denominator,even_average h hf.even]
  refine Controlled.mono (from_upper he ((hasSum_ite_eq (0:Site d) (1:ℝ)).add
    (majorant hf.finite s)) ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf.le hc))
  intro x
  change bracket x ^ 2 * |(if x = 0 then 1 else 0) - z S p * average S N x| ≤ _
  rw [hz]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg (bracket x))).trans
  rw [mul_add]
  refine add_le_add ?_ ?_
  · by_cases hx : x = 0 <;> simp [hx,bracket]
  rw [abs_mul,abs_of_nonneg p.property.1]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) p.property.2).trans
    (abs_sum_le_sum_abs _ _)) (sq_nonneg _)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bracket_pos _).le
    (translate_bound x y) 2) (abs_nonneg _)

end C710.Spectral
