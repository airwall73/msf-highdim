module

public import C710.Proofs.TriangleFourier

@[expose] public section


/-! An elementary lazy-walk proof of the monotonicity used in NB3. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

variable {f g : Point → ℝ}

def blend (f : Point → ℝ) (x : Point) := f x + Lace.average nnSteps f x

theorem symm_blend (h : Shape f) (σ : Equiv.Perm Axis) (ε : Axis → Bool) (x : Point) :
    blend f (signedPerm σ ε x) = blend f x := by
  let a := Prefixes.move σ ε
  have he (z) : f (a z) = f z := h.invariant σ ε z
  have ha (z) : a z ∈ nnSteps ↔ z ∈ nnSteps := nn.invariant σ ε z
  rw [blend,blend,h.invariant,Lace.average_sum nn.finite,Lace.average_sum nn.finite]
  congr 2
  symm
  refine sum_bij (fun z _ => a z) (fun z hz => nn.finite.mem_toFinset.mpr
    ((ha z).mpr (nn.finite.mem_toFinset.mp hz))) (fun _ _ _ _ h' => a.injective h') ?_ ?_
  · intro y hy
    refine ⟨a.symm y,nn.finite.mem_toFinset.mpr ((ha _).mp ?_),a.apply_symm_apply y⟩
    rw [a.apply_symm_apply]
    exact nn.finite.mem_toFinset.mp hy
  intro z _
  change f (x-z) = f (a x-a z)
  rw [← map_sub,he]

theorem abs_blend (h : Shape f) (x : Point) :
    blend f (fun i => |x i|) = blend f x := by
  let ε := fun i => decide (x i < 0)
  have he : (fun i => |x i|) = signedPerm (Equiv.refl _) ε x := by
    funext i
    by_cases hi : x i < 0
    · simp [signedPerm,ε,hi,abs_of_neg hi]
    simp [signedPerm,ε,hi,abs_of_nonneg (not_lt.mp hi)]
  rw [he,symm_blend h]

/-- AUX2, lines 566 and 838–842. Pair the holding term with each
oriented step. Only the crossing from zero towards a positive site
requires swapping the two contributions. -/
theorem pair (h : Shape f) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, x i ≤ y i)
    {z : Point} (hz : z ∈ nnSteps) :
    f y + f (y-z) ≤ f x + f (x-z) := by
  have hh := h.decreasing x y (fun i => by have ht := hx i; have := hy i; omega)
  obtain ⟨i,rfl|rfl⟩ := (Bootstrap.unit_step z).mp hz
  · by_cases hc : x i = 0 ∧ 0 < y i
    · rw [add_comm (f x)]
      apply add_le_add <;> apply h.decreasing <;> intro j <;>
        have ht := hx j <;> have := hy j <;> by_cases hj : j = i
      all_goals
        simp only [Pi.sub_apply,Pi.single_apply]
        split <;> subst_vars <;> omega
    refine add_le_add hh (h.decreasing _ _ fun j => ?_)
    have ht := hx j
    have := hy j
    simp only [Pi.sub_apply,Pi.single_apply]
    split <;> subst_vars <;> omega
  refine add_le_add hh (h.decreasing _ _ fun j => ?_)
  have ht := hx j
  have := hy j
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.single_apply]
  split <;> omega

theorem blend_sum (f : Point → ℝ) (x : Point) :
    blend f x = (degree nnSteps : ℝ)⁻¹ *
      ∑ z ∈ nn.finite.toFinset, (f x + f (x-z)) := by
  have hh := Symbol.card_pos nn.finite ⟨_,unit_mem 0⟩
  rw [blend,Lace.average_sum nn.finite,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ nn.finite,mul_add]
  change f x + _ = (degree nnSteps:ℝ)⁻¹ * ((degree nnSteps:ℝ) * f x) + _
  rw [inv_mul_cancel_left₀ hh.ne']

theorem blend_shape (h : Shape f) : Shape (blend f) where
  invariant := symm_blend h
  decreasing x y hxy := by
    rw [← abs_blend h y,← abs_blend h x,blend_sum,blend_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
    intro z hz
    apply pair h (fun i => abs_nonneg _) _ (nn.finite.mem_toFinset.mp hz)
    intro i
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    exact_mod_cast hxy i

theorem blend_pos (h : ∀ x, 0 ≤ f x) (x : Point) : 0 ≤ blend f x := by
  rw [blend_sum]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => add_nonneg (h _) (h _))

end C710.Triangle
