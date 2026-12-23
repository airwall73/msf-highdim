module

public import C710.Proofs.MarkBounds

@[expose] public section


/-! Uniform local estimates on every marked piece from §2.2. -/

noncomputable section
namespace C710.Marks

open Packing Lace
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a b M : ℝ} {dual : Bool}
  {s : Finset (Site d)} {w : Site d → ℝ}

/-- LADDER, lines 245–265. Ordinary, first-marked or second-marked
kernel at an occurrence. The indices distinguish parallel edges. -/
def factor (S : Set (Site d)) (p : unitInterval) (a b : ℝ) (i j e : ℕ)
    (sm : Bool) : PositiveKernel d :=
  if e = i then fun x => mark a x * ordinary S p sm x
  else if e = j then fun x => mark b x * ordinary S p sm x
  else ordinary S p sm

/-- LADDER, lines 245–253. Each line receives the capacity used in
the corresponding partition certificate. -/
theorem Budget.rated (h : Budget S p dual a b M) (i j e : ℕ) (sm : Bool) :
    Rated (Piece.cap dual i j e) M (factor S p a b i j e sm) := by
  unfold Piece.cap factor
  split
  · exact h.lead _
  split
  · exact h.other _
  exact h.plain _

/-- LADDER, lines 224–226 and 264–265. The test reads the displacement
of the right root, with the sign reversed because the test edge is 01. -/
def finalLine (P : Piece) (dual : Bool) (s : Finset (Site d)) (w : Site d → ℝ) :
    PositiveKernel d :=
  if P.first.isEmpty then fun _ => 1 else fun x => testLine dual s w (-x)

def pieceLine (S : Set (Site d)) (p : unitInterval) (dual : Bool) (a b : ℝ)
    (P : Piece) (i j : ℕ) (sm : ℕ → Bool) (s : Finset (Site d)) (w : Site d → ℝ)
    (e : P.Occurrence) : PositiveKernel d :=
  if e.val < P.edges.length then factor S p a b i j e.val (sm e.val)
  else finalLine P dual s w

def root (P : Piece) : P.Vertex := ⟨0,by have := P.roots; omega⟩

/-- LADDER, lines 220–275. Rooted sum in (8) including any exposed
offsets. The offset of edge 01 is normally zero. -/
def localSum (S : Set (Site d)) (p : unitInterval) (dual : Bool) (a b : ℝ)
    (P : Piece) (i j : ℕ) (sm : ℕ → Bool) (s : Finset (Site d)) (w : Site d → ℝ)
    (c : P.Occurrence → Site d) :=
  ∑' x : Rooted (Site d) (root P), ∏ e,
    pieceLine S p dual a b P i j sm s w e (delta P.left P.right c x e)

/-- LADDER, lines 220–275. All seven estimates, uniform in the
assignment of ordinary and smeared factors, translations, tests,
both allowable marks and the optional absence of the second mark. -/
theorem local_estimate (nw : NashWilliams) (h : Budget S p dual a b M) (hw : Test dual s w)
    (P : Piece) (i j : ℕ) (ha : P.Allowed i j) (sm : ℕ → Bool) (c : P.Occurrence → Site d) :
    localSum S p dual a b P i j sm s w c ≤ ENNReal.ofReal (M^9) := by
  refine P.local_bound nw dual i j ha h.one _ ?_ c
  intro e
  unfold Piece.capacity pieceLine
  split
  · exact h.rated _ _ _ _
  unfold finalLine
  split
  · exact rated_sup (zero_le_one.trans h.one) fun _ => ENNReal.one_le_ofReal.mpr h.one
  exact (test_rated hw).neg.weaken h.one

/-- LADDER, lines 245–277. A common finite constant for all local sums
at all subcritical parameters, derived from (4), (5) and LNW. -/
theorem seven (nw : NashWilliams) (hs : S.Finite) {B : ℝ}
    (ht : Tails.Bounds (tau S (pc S)) B) (dual : Bool)
    (ha : dual = true → Decay (tau S (pc S)) a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ≤ pc S, ∀ s w, Test dual s w →
      ∀ (P : Piece) (i j : ℕ), P.Allowed i j → ∀ sm c,
        localSum S p dual (if dual then a else 2) (if dual then 1/2 else 1/4)
          P i j sm s w c ≤ ENNReal.ofReal C := by
  obtain ⟨M,hM,h⟩ := budget hs ht dual ha
  exact ⟨M^9,one_le_pow₀ hM,fun p hp _ _ hw P i j hij sm c =>
    local_estimate nw (h p hp) hw P i j hij sm c⟩

end C710.Marks
