module

public import C710.Proofs.Numeric

@[expose] public section


/-! The multigraph reduction of §2.2. Endpoints label each edge separately
so that parallel edges have distinct indices. -/

namespace C710.Packing

open Finset

variable {V E : Type} [Fintype V] [Fintype E]

/-- L12, lines 228–243. A spanning tree has |V|−1 edges and crosses every
nonconstant two-colouring, the cut characterization of connectivity. -/
def Tree (u v : E → V) (t : Finset E) : Prop :=
  t.card + 1 = Fintype.card V ∧ ∀ c : V → Bool, Function.Surjective c →
    ∃ e ∈ t, c (u e) ≠ c (v e)

/-- L12, lines 238–239. A packing uses pairwise disjoint sets of edges. -/
def Packed (u v : E → V) (k : ℕ) : Prop :=
  ∃ t : Fin k → Finset E, (∀ i, Tree u v (t i)) ∧
    Pairwise fun i j => Disjoint (t i) (t j)

/-- LNW, lines 232–239. Nash-Williams' spanning-tree packing theorem for a
finite multigraph. This is the external implication used in L12. -/
def NashWilliams : Prop :=
  ∀ (V E : Type) [Fintype V] [Nonempty V] [Fintype E] (u v : E → V) (k : ℕ),
    (∀ (h : ℕ) (c : V → Fin h), Function.Surjective c →
      k * (h - 1) ≤ ∑ e, if c (u e) ≠ c (v e) then 1 else 0) → Packed u v k

omit [Fintype V] in
/-- L12, lines 230–239. The crossing count in the expanded multigraph is
exactly the original crossing capacity for every partition. -/
theorem crossing_count (u v : E → V) (cap : E → ℕ) {h : ℕ} (c : V → Fin h) :
    (∑ e : Σ i, Fin (cap i), if c (u e.1) ≠ c (v e.1) then 1 else 0) =
      ∑ i, if c (u i) ≠ c (v i) then cap i else 0 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : c (u i) = c (v i) <;> simp [hi]

/-- L12, lines 228–243. Under LNW, replacing e by kₑ copies yields the 100
edge-disjoint trees required by the Hölder argument. -/
theorem hundred_trees [Nonempty V] (hLNW : NashWilliams) (u v : E → V) (cap : E → ℕ)
    (hcap : ∀ (h : ℕ) (c : V → Fin h), Function.Surjective c →
      100 * (h - 1) ≤ ∑ e, if c (u e) ≠ c (v e) then cap e else 0) :
    Packed (fun e : Σ i, Fin (cap i) => u e.1) (fun e => v e.1) 100 := by
  apply hLNW
  intro h c hc
  rw [crossing_count]
  exact hcap h c hc

end C710.Packing
