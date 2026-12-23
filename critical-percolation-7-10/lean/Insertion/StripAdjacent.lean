module

public import Insertion.StripReturn
public import Insertion.StripIndependent

@[expose] public section


/-! M14–M16 (1558–1569). At most one leg of the independent
product has length one. The cut endpoint itself contributes zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness

theorem edge_tau (hp : p < pc nnSteps) (h : Window p) (hd : u0 p ≤ Gate.detourPrice j)
    (a : Dir) : T p (edge a) ≤ 11/10*(p:ℝ) := by
  have he : next (rev a) 0 = edge a := by simp [next]
  rw [T,← he,tau_edge]
  have ht := mul_left_cancel₀ h.range.lo.ne' ((mu_atom hp).symm.trans (mu_formula p))
  have h₁ : 0 < 1-(p:ℝ) := by linarith [h.hi]
  rw [eq_div_iff h₁.ne'] at ht
  have h₂ : Gate.detourPrice j ≤ 42/10000 := by fin_cases j <;> norm_num [Gate.detourPrice]
  have h₃ : 0 ≤ u0 p := measureReal_nonneg
  linarith only [ht,hd,h₂,h.lo,mul_nonneg p.property.1 h₃]

theorem bridge_edge (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : Window p) (hd : u0 p ≤ Gate.detourPrice j) :
    ∑ x ∈ shell, ∑ i, bridge p i x ≤ 11/10 * loopCap j := by
  have hb : (p:ℝ) ≤ 1/2 := by linarith [hw.hi]
  rw [shell,sum_image edge_inj.injOn,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (closed_sum hp h hu hf hb) (by norm_num : (0:ℝ) ≤ 11/10))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_erase_add univ _ (mem_univ i),at_edge,add_zero,mul_sum]
  refine sum_le_sum fun a ha => ?_
  have hn := (edge_inj.ne (mem_erase.mp ha).1).symm
  have hh := (mul_le_mul_of_nonneg_left (right_leg p i (edge a)) p.property.1).trans
    (hit_roll hb hn 7)
  have ht : left p i (edge a) ≤ 11/10*(p:ℝ) :=
    (measureReal_mono (show removed 0 (edge i) (edge a) ⊆ connection 0 (edge a) from
      fun _ hw => extend Set.sdiff_subset hw)).trans (edge_tau hp hw hd a)
  exact (mul_le_mul hh ht measureReal_nonneg
    ((mul_nonneg p.property.1 measureReal_nonneg).trans hh)).trans_eq (by ring)

def insideMass (j : Fin 6) := 11/10 * loopCap j + massCap j
def insideSquare (j : Fin 6) := 11/10 * loopCap j + weightedCap j

theorem merge_shell {D : Finset Point} {m a b : ℝ} {f : Test} {s : Finset Point}
    (hf : 0 ≤ f) (hz : f 0 = 0) (he : ∀ i ∈ D, R i = 1)
    (hm : ∑ x ∈ D, f x ≤ m)
    (ho : ∀ t : Finset Point, 0 ∉ t → Disjoint t D →
      (∑ x ∈ t, f x ≤ a) ∧ ∑ x ∈ t, f x*R x ≤ b) :
    ∑ x ∈ s, f x ≤ m+a ∧ ∑ x ∈ s, f x*R x ≤ m+b := by
  let t := s.erase 0
  have h₀ : 0 ∉ t \ D := fun h => notMem_erase _ _ (sdiff_subset h)
  have hs : Disjoint (t \ D) D :=
    Finset.disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have hu : ∑ x ∈ t ∩ D, f x ≤ m :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => hf x).trans hm
  have ht : ∑ x ∈ t ∩ D, f x * R x ≤ m := by
    apply le_trans _ hu
    refine sum_le_sum fun x hx => ?_
    rw [he x (mem_inter.mp hx).2,mul_one]
  constructor
  · rw [← sum_erase s hz,← sum_inter_add_sum_sdiff _ D]
    exact add_le_add hu (ho _ h₀ hs).1
  rw [← sum_erase s (f:=fun x => f x*R x) (a:=(0:Point)) (by simp [hz]),
    ← sum_inter_add_sum_sdiff _ D]
  exact add_le_add ht (ho _ h₀ hs).2

theorem bridge_bound (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : Window p) (hd : u0 p ≤ Gate.detourPrice j)
    (hc : weights p 0 ≤ ENNReal.ofReal (weightCap j)) (s : Finset Point) :
    ∑ x ∈ s, ∑ i, bridge p i x ≤ insideMass j ∧
    ∑ x ∈ s, (∑ i, bridge p i x)*R x ≤ insideSquare j := by
  have hb : (p:ℝ) ≤ 1/2 := by linarith [hw.hi]
  refine merge_shell (s:=s) (D:=shell) (f:=fun x => ∑ i, bridge p i x)
    (m:=11/10*loopCap j) (a:=massCap j) (b:=weightedCap j)
    (fun x => sum_nonneg fun i _ => bridge_nn p i x)
    (sum_eq_zero fun i _ => at_zero p i) ?_ (bridge_edge hp h hu hf hw hd) ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact Plaquette.unit_sq _
  intro t h₀ hs
  exact ⟨((bridge_bill hb h₀ hs 6).trans (bill_le hp t 6)).trans (charge_le hp h hu hf hb),
    (bridge_six hb hs).trans (terms_le hp h hu hf hb hc h₀ hs)⟩
end C710.NoBLE.Directed.Spatial.Cut.Strip
