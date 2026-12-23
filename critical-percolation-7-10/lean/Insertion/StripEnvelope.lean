module

public import Insertion.StripTransfer

@[expose] public section


/-! M14–M19, 1558–1575. A finite transfer bound for the actual rooted
and directed sums at every positive order, with arbitrarily small error.
The directed sum includes the extra cut of the root at the origin. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Filter Topology

theorem root_valid : admissibleNode root :=
  ⟨fun _ => ⟨0,rfl⟩,fun h => False.elim (h rfl)⟩

theorem start_valid (i : Dir) : admissibleNode (start i) :=
  ⟨fun _ => ⟨edge i,rfl⟩,fun h => False.elim (h rfl)⟩

def rootCost (p : unitInterval) (V : Finset Point) (n : ℕ) (y : Point) :=
  propagate p V (n+1) root 0 y

def sliceCost (p : unitInterval) (V : Finset Point) (n : ℕ) (i : Dir) (y : Point) :=
  ∑ b ∈ V, link p root 0 (rev i) 0 b * propagate p V n (incoming (rev i) 0) b y

def directedCost (p : unitInterval) (V : Finset Point) (n : ℕ) (i : Dir) (y : Point) :=
  propagate p V (n+1) (start i) (edge i) y + sliceCost p V n i y

theorem trunc_root (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (V : Finset Point) (n : ℕ) (y : Point) :
    trunc p V (n+1) root y ≤ rootCost p V n y := by
  have ht := dominate hp hb V (n+1) y root root_valid (Set.empty_subset _)
    {0} (by rw [coe_singleton]; rfl)
  rwa [sum_singleton] at ht

theorem trunc_directed (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    {V : Finset Point} (hv : 0 ∈ V) (n : ℕ) (i : Dir) (y : Point) :
    trunc p V (n+1) (start i) y + truncExtra p V n i y ≤ directedCost p V n i y := by
  have ht := dominate hp hb V (n+1) y (start i) (start_valid i) (Set.empty_subset _)
    {edge i} (by rw [coe_singleton]; rfl)
  have he := pass_bond hp (dominate hp hb V n y) root_valid (Set.empty_subset _)
    (A:={0}) (by rw [coe_singleton]; rfl) (rev i) hv
  rw [sum_singleton] at ht he
  exact add_le_add ht he

theorem approximate {a : Point → ℝ} {f g : Finset Point → Point → ℝ}
    (h : ∀ y, Tendsto (fun V => f V y) atTop (𝓝 (a y)))
    (hu : ∀ V : Finset Point, 0 ∈ V → ∀ y, f V y ≤ g V y)
    (s : Finset Point) (w : Point → ℝ) (hw : 0 ≤ w) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ V in atTop, (∑ y ∈ s, a y * w y) < (∑ y ∈ s, g V y * w y) + δ := by
  have ht := tendsto_finsetSum s (fun y _ => (h y).mul_const (w y))
  have he := ht.eventually (lt_mem_nhds (sub_lt_self _ hd))
  filter_upwards [he,eventually_ge_atTop ({0}:Finset Point)] with V hV h₀
  exact sub_lt_iff_lt_add.mp (lt_of_lt_of_le hV (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (hu V (h₀ (mem_singleton_self _)) y) (hw y)))

theorem finite_prices (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (n : ℕ) (s : Finset Point) (i : Dir) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ V in atTop,
    (∑ x ∈ s, |(actual hp (n+1)).xi.fn x| * 1) < (∑ x ∈ s, rootCost p V n x * 1) + δ ∧
    (∑ x ∈ s, |((actual hp (n+1)).directed i).fn x| * 1) <
      (∑ x ∈ s, directedCost p V n i x * 1) + δ ∧
    (∑ x ∈ s, |(actual hp (n+1)).xi.fn x| * R x) < (∑ x ∈ s, rootCost p V n x * R x) + δ ∧
    (∑ x ∈ s, |((actual hp (n+1)).directed i).fn x| * displaced i x) <
      (∑ x ∈ s, directedCost p V n i x * displaced i x) + δ := by
  have hr (y) : Tendsto (fun V => trunc p V (n+1) root y) atTop
      (𝓝 |(actual hp (n+1)).xi.fn y|) := by
    rw [future_origin]
    exact trunc_limit hp _ _ _
  have ht (y) : Tendsto (fun V =>
      trunc p V (n+1) (start i) y + truncExtra p V n i y) atTop
      (𝓝 |((actual hp (n+1)).directed i).fn y|) := by
    rw [future_directed]
    exact (trunc_limit hp _ _ _).add (extra_limit hp _ _ _)
  have h₁ := approximate (g:=fun V => rootCost p V n) hr (fun V _ => trunc_root hp hb V n) s
  have h₂ := approximate (g:=fun V => directedCost p V n i) ht
    (fun _ h => trunc_directed hp hb h n i) s
  exact (h₁ (fun _ => 1) (fun _ => zero_le_one) hd).and
    ((h₂ (fun _ => 1) (fun _ => zero_le_one) hd).and
    ((h₁ R (fun _ => sq_nonneg _) hd).and (h₂ (displaced i) (fun _ => sq_nonneg _) hd)))

end C710.NoBLE.Directed.Spatial.Cut.Strip
