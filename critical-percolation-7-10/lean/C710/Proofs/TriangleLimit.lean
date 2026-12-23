module

public import C710.Proofs.TrianglePivotal

@[expose] public section


/-! Passage to the critical point for both diagrams, including the possible infinite sums. -/
noncomputable section
namespace C710.Triangle

open Filter Topology Finset MeasureTheory Orbit Symbol Numeric StartingPoint Diagrams
open scoped ENNReal

variable {n m : ℕ} {p q : unitInterval} {x y : Point}

theorem product_limit {f g : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (hf : Monotone f) (hg : Monotone g)
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => f n * g n) atTop (𝓝 (a*b)) := by
  by_cases h : a = 0
  · have hh (n) : f n = 0 := nonpos_iff_eq_zero.mp ((hf.ge_of_tendsto ha n).trans_eq h)
    simp [hh,h]
  by_cases h' : b = 0
  · have hh (n) : g n = 0 := nonpos_iff_eq_zero.mp ((hg.ge_of_tendsto hb n).trans_eq h')
    simp [hh,h']
  exact ENNReal.Tendsto.mul ha (.inl h) hb (.inl h')

theorem conv_limit {f g : ℕ → PositiveKernel 10} {F G : PositiveKernel 10}
    (hf : Monotone f) (hg : Monotone g) (ha : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hb : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (G x))) (x : Point) :
    Tendsto (fun n => conv (f n) (g n) x) atTop (𝓝 (conv F G x)) := by
  refine Coupling.tsum_tendsto (f := fun n y => f n y * g n (x-y))
    (g := fun y => F y * G (x-y)) (fun _ _ h y => mul_le_mul' (hf h y) (hg h _)) ?_
  exact fun y => product_limit (fun _ _ h => hf h _) (fun _ _ h => hg h _) (ha y) (hb _)

/-- NB4 and T04, lines 826–831. Both convolutions are increasing limits
from below in the extended nonnegative reals. -/
theorem convergence {r : ℕ → unitInterval} (hm : Monotone r)
    (ht : Tendsto r atTop (𝓝 (pc nnSteps))) (x : Point) :
    Tendsto (fun n => cube (r n) x) atTop (𝓝 (cube (pc nnSteps) x)) ∧
    Tendsto (fun n => conv J (cube (r n)) x) atTop (𝓝 (conv J (cube (pc nnSteps)) x)) := by
  have hh : Monotone fun n => positiveTau nnSteps (r n) := fun _ _ h => tau_mono (hm h)
  have hu (x) : Tendsto (fun n => positiveTau nnSteps (r n) x) atTop
      (𝓝 (positiveTau nnSteps (pc nnSteps) x)) :=
    ENNReal.tendsto_ofReal (Coupling.tau_tendsto nnSteps hm ht x)
  have hv (m : ℕ) : Monotone fun n => convPow (positiveTau nnSteps (r n)) m :=
    fun _ _ h => pow_mono (hh h) _
  have h (m : ℕ) (x : Point) : Tendsto (fun n => convPow (positiveTau nnSteps (r n)) m x)
      atTop (𝓝 (convPow (positiveTau nnSteps (pc nnSteps)) m x)) := by
    induction m generalizing x with
    | zero => exact tendsto_const_nhds
    | succ m ih => exact conv_limit (hv m) hh ih hu x
  exact ⟨h 3 x,conv_limit (f := fun _ => J) monotone_const (hv 3)
    (fun _ => tendsto_const_nhds) (h 3) x⟩

/-- NB4, lines 826–831. Uniform pointwise bounds on the open interval
transfer to both critical diagrams without assuming finiteness there. -/
theorem transfer (hs : start < pc nnSteps) {B V : Point → ℝ≥0∞}
    (hu : ∀ q : unitInterval, start ≤ q → q < pc nnSteps → ∀ x,
      cube q x ≤ B x ∧ conv J (cube q) x ≤ V x) (x : Point) :
    cube (pc nnSteps) x ≤ B x ∧ conv J (cube (pc nnSteps)) x ≤ V x := by
  obtain ⟨r,hr,hb,ht⟩ := exists_seq_strictMono_tendsto' hs
  obtain ⟨ha,hc⟩ := convergence hr.monotone ht x
  have hh (n) := hu (r n) (hb n).1.le (hb n).2 x
  exact ⟨le_of_tendsto ha (Eventually.of_forall fun n => (hh n).1),
    le_of_tendsto hc (Eventually.of_forall fun n => (hh n).2)⟩

end C710.Triangle
