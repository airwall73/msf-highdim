module

public import C710.Proofs.RootOffsets

@[expose] public section


/-! The coordinate identifications still needed for the seven graphs in §2.2.
The comparison is non-strict because a marked identification has zero weight. -/

noncomputable section
namespace C710.Isolation

open Blocks Marks Routes Packing Lace
open scoped ENNReal

variable {d n : ℕ} {S : Set (Site d)} {p : unitInterval} {a b : ℝ}
  {e f : Tag} {K : Chain (Site d) (Pair d)} {W : PositiveKernel d}
  {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

def placed (S : Set (Site d)) (p : unitInterval) (n : ℕ) (a b : ℝ) (e f : Tag) :=
  insertions (original S p) n (both n a b e f)

/-- LADDER, lines 211–226 and 264–275. A list of *local* scalar comparisons.
The two fields with a second graph split the Q and H terms. No exterior sums
or bounds on any order occur here. -/
structure PiecesAt (K : Chain (Site d) (Pair d)) (W : PositiveKernel d) (n : ℕ) (e : Tag)
    (R : Piece → Option Piece → ℝ≥0∞ → Prop) : Prop where
  left : e.1 ≠ 0 → ∀ o, R .a none (∑' y, K.left o y)
  right : e.1 ≠ 2*n+2 → ∀ x, R .a none (∑' y, K.right x y)
  forward : ∀ i < n, 2*i+2 < e.1 → ∀ u,
    R .bq (some .bh) (∑' y, (K.P i ◇ K.Q i) u y)
  backward : ∀ i < n, e.1 < 2*i+2 → ∀ v,
    R .bq (some .bh) (∑' y, (rev (K.P (i+1)) ◇ rev (K.Q i)) v y)
  initial : e.1 = 0 → ∀ v, R .ab none (∑' x, W x * (K.left ◇ K.P 0) 0 (shift x v))
  terminal : e.1 = 2*n+2 → ∀ u,
    R .ab none (∑' x, W x * (K.right ◇ rev (K.P n)) x u)
  first : ∀ i ≤ n, e.1 = 2*i+1 → ∀ u v,
    R .b none (∑' x, W x * K.P i u (shift x v))
  second : ∀ i < n, e.1 = 2*i+2 → ∀ u v,
    R .bqb (some .bhb) (∑' x, W x * (K.P i ◇ K.Q i ◇ K.P (i+1)) u (shift x v))

/-- L13, lines 245–275. An admissible choice of the two occurrence indices,
ordinary or smeared lines and fixed offsets in the listed rooted graph. -/
def realizes (S : Set (Site d)) (p : unitInterval) (dual : Bool) (a b : ℝ)
    (s : Finset (Site d)) (w : Site d → ℝ) (P : Piece) (z : ℝ≥0∞) :=
  ∃ i j sm c, P.Allowed i j ∧ z = localSum S p dual a b P i j sm s w c

def represents (R : Piece → ℝ≥0∞ → Prop) (P : Piece) (Q : Option Piece) (z : ℝ≥0∞) :=
  ∃ u v, R P u ∧ (match Q with | none => v = 0 | some q => R q v) ∧ z ≤ u + v

/-- L16, lines 186–189, 211–226 and 264–275. Local coordinate
reindexing, including the reversed pieces and the zero mark in H. This
hypothesis only compares explicit block sums to the enumerated graphs. -/
def Reindex (S : Set (Site d)) : Prop :=
  ∀ p : unitInterval, p ≤ pc S → ∀ dual a b, 0 ≤ a → 0 ≤ b →
    ∀ n e f, (e,f) ∈ positions n → ∀ s w, Test dual s w →
      PiecesAt (placed S p n a b e f) (testLine dual s w) n e
        (represents (realizes S p dual a b s w))

/-- LADDER, lines 220–275. At most two applications of the translated
graph inequality are needed for any one local bound. -/
theorem PiecesAt.bound {R : Piece → ℝ≥0∞ → Prop} {C : ℝ≥0∞}
    (h : PiecesAt K W n e (represents R)) (hb : ∀ P z, R P z → z ≤ C) :
    PiecesAt K W n e (fun _ _ z => z ≤ C+C) := by
  have H {P Q z} (hz : represents R P Q z) : z ≤ C+C := by
    obtain ⟨u,v,hu,hv,hh⟩ := hz
    refine hh.trans (add_le_add (hb _ _ hu) ?_)
    cases Q with
    | none => change v = 0 at hv; exact hv.le.trans bot_le
    | some q => exact hb _ _ hv
  exact ⟨fun he o => H (h.left he o),fun he x => H (h.right he x),
    fun i hi he u => H (h.forward i hi he u),fun i hi he v => H (h.backward i hi he v),
    fun he v => H (h.initial he v),fun he u => H (h.terminal he u),
    fun i hi he u v => H (h.first i hi he u v),fun i hi he u v => H (h.second i hi he u v)⟩

end C710.Isolation
