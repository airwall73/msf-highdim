module

public import Insertion.LoopStart

@[expose] public section


/-! S12/S14, lines 176–195, 450–456, 491–506. Monotone limits in both initial estimates. -/
noncomputable section
namespace C710.HKS.Gap
open Blocks Diagrams Double
open scoped ENNReal
variable {d : ℕ} {T X : PositiveKernel d} {k : Frequency d} {G ρ : ℝ≥0∞}

open MeasureTheory Torus Numeric Inversion Finset
open scoped ComplexConjugate
variable {S : Set (Site d)} {f : Site d → ℝ} {v : Frequency d → ℂ}

open Filter Topology Spread

theorem energy_mono {X X' R R' : PositiveKernel d} (hx : X ≤ X') (hr : R ≤ R')
    (a : Site d) : energy X R a ≤ energy X' R' a :=
  ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j =>
    mul_le_mul' (mul_le_mul' (hx i) (hx j)) (pow_le_pow_left' (hr _) _)

theorem energy_limit {U V : ℕ → PositiveKernel d} {X R : PositiveKernel d}
    (hu : Monotone U) (hv : Monotone V)
    (hx : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (X i)))
    (hr : ∀ i, Tendsto (fun n => V n i) atTop (𝓝 (R i))) (a : Site d) :
    Tendsto (fun n => energy (U n) (V n) a) atTop (𝓝 (energy X R a)) := by
  let F := fun n (b : Pair d) => U n b.1 * U n b.2 * (V n (a+b.1+b.2))^2
  let Y := fun b : Pair d => X b.1 * X b.2 * (R (a+b.1+b.2))^2
  have hm : Monotone F := fun _ _ hij b =>
    mul_le_mul' (mul_le_mul' (hu hij b.1) (hu hij b.2)) (pow_le_pow_left' (hv hij _) _)
  have ht (b) : Tendsto (fun n => F n b) atTop (𝓝 (Y b)) := by
    unfold F Y
    simp only [sq]
    have mu (i) : Monotone (fun n => U n i) := fun _ _ hij => hu hij i
    have mv (i) : Monotone (fun n => V n i) := fun _ _ hij => hv hij i
    exact product_limit (fun _ _ hij => mul_le_mul' (mu _ hij) (mu _ hij))
      (fun _ _ hij => mul_le_mul' (mv _ hij) (mv _ hij))
      (product_limit (mu _) (mu _) (hx _) (hx _)) (product_limit (mv _) (mv _) (hr _) (hr _))
  apply Coupling.tsum_tendsto (f := fun n i => ∑' j, F n (i,j)) (g := fun i => ∑' j, Y (i,j))
  · exact fun _ _ hij i => ENNReal.tsum_le_tsum fun j => hm hij (i,j)
  exact fun i => Coupling.tsum_tendsto (f := fun n j => F n (i,j)) (g := fun j => Y (i,j))
    (fun _ _ hij j => hm hij _) (fun j => ht (i,j))

theorem initial_quad {p : unitInterval} (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (hc : Common S) (hz : z S p = 1)
    (hk : k ∈ torusBox d) (hk0 : k ≠ 0) :
    Quadratic (smeared S p) (conv (positiveTau S p) (smeared S p))
      (lost k (smeared S p)) (ENNReal.ofReal (1-stepSymbol S k)) := by
  let D := positiveStep S
  let A := fun n => conv D (trunc S n)
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have hx := (initial_line h hn hz).trans (limit_upper h)
  have hy : smeared S p ≤ limitWalk S := fun i => (hx i).trans
    ((le_add_of_nonneg_left (bot_le : (0:ℝ≥0∞) ≤ atom d i)).trans (super h i))
  have ht : positiveTau S p ≤ limitWalk S :=
    (Deletion.first_step h p).trans (add_le_add le_rfl hx |>.trans (super h))
  have hu' : Monotone (trunc S) := fun _ _ hij i => increasing h i hij
  have hm : Monotone A := fun _ _ hij => conv_mono le_rfl (hu' hij)
  have ha := step_limit h (tending h)
  have hr : Monotone (fun n => conv (trunc S n) (A n)) :=
    fun _ _ hij => conv_mono (hu' hij) (hm hij)
  have hb (x) : Tendsto (fun n => conv (trunc S n) (A n) x)
      atTop (𝓝 (conv (limitWalk S) (conv D (limitWalk S)) x)) := by
    refine Coupling.tsum_tendsto
      (f := fun n i => trunc S n i * A n (x-i))
      (g := fun i => limitWalk S i * conv D (limitWalk S) (x-i)) ?_ ?_
    · exact fun _ _ hij i => mul_le_mul' (hu' hij i) (hm hij _)
    exact fun i => product_limit (increasing h i) (fun _ _ hij => hm hij _) (tending h i) (ha _)
  have hw : Monotone (fun n => lost k (trunc S n)) :=
    fun _ _ hij i => mul_le_mul_left (hu' hij i) _
  have hl (i) : Tendsto (fun n => lost k (trunc S n) i) atTop (𝓝 (lost k (limitWalk S) i)) :=
    ENNReal.Tendsto.mul_const (tending h i) (.inr ENNReal.ofReal_ne_top)
  have hp := lazy_quad hd h hu hc hk hk0
  exact ⟨fun a => (energy_mono hx (conv_mono ht hx) a).trans
    (le_of_tendsto' (energy_limit hm hr ha hb a) (fun n => (hp n).ret a)),
    (energy_mono hx (fun i => mul_le_mul_left (hy i) _) 0).trans
      (le_of_tendsto' (energy_limit hm hw ha hl 0) (fun n => (hp n).mark))⟩

end C710.HKS.Gap
