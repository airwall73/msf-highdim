module

public import C710.Proofs.MiddleGraph
public import C710.Proofs.ReflectedGraph
public import C710.Proofs.LocalOrders

@[expose] public section


/-! Coordinate identifications for every position of the two marks in §2.2. -/

noncomputable section
namespace C710.Isolation

open Blocks Marks Packing Routes Lace

/-- L16, lines 211–226 and 264–275. Apply the seven explicit graph
maps to the four cuts and both directions of each exterior. -/
theorem Deco.pieces {d : ℕ} (D : Deco d) (h : Admissible D.S) (hn : D.e ≠ D.f)
    (n : ℕ) (dual : Bool) (s : Finset (Site d)) (w : Site d → ℝ) :
    PiecesAt (D.chain n) (testLine dual s w) n D.e
      (represents (realizes D.S D.p dual D.a D.b s w)) := by
  constructor
  · intro he o
    simp_rw [fun y => (D.triangles n o y).1]
    exact (Deco.triangle_sum hn 0 he o).one
  · intro he x
    simp_rw [fun y => (D.triangles n x y).2]
    exact (Deco.triangle_sum hn _ he x).one
  · intro i hi he u
    unfold join
    rw [ENNReal.tsum_comm]
    simp_rw [D.straight]
    exact D.pair_sum hn hi (2*i+1) (by omega) (by omega) (by omega) false u
  · intro i hi he v
    rw [D.reverse_sum h hi]
    exact D.pair_sum hn hi (2*(i+1)+1) (by omega) (by omega) (by omega) true v.swap
  · intro he v
    simp_rw [join,fun y => (D.triangles n 0 y).1,D.straight]
    exact (Deco.tri_rail hn 0 1 (by decide) he v).one
  · intro he u
    simp_rw [D.reflect h]
    exact (Deco.tri_rail hn _ _ (by omega) he (-u)).one
  · intro i _ he u v
    simp_rw [D.straight]
    exact (Deco.parallel hn _ he u v).one
  intro i hi he u v
  exact Deco.middle_sum hn hi he u v

/-- L16, lines 186–189 and 211–275. The coordinate comparisons require
only symmetry of the actual plain and smeared kernels. -/
theorem reindex {d : ℕ} {S : Set (Site d)} (h : Admissible S) : Reindex S := by
  intro p _ dual a b _ _ n e f he s w _
  exact (Deco.mk S p a b e f).pieces h (position he).2.2 n dual s w

/-- LADDER, lines 168–172 and 195–277. Both positive-order tests with
no outstanding local inequalities. LNW and LEXP are external. -/
theorem ladder {d : ℕ} {S : Set (Site d)} (hd : 7 ≤ d) (h : Admissible S)
    (hs : Marked.SubcriticalSum S) (nw : NashWilliams) : Criterion.LocalOrders S :=
  local_orders hd h hs nw (reindex h)

end C710.Isolation
