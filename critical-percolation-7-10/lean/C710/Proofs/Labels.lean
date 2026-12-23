module

public import C710.Proofs.TaggedLines

@[expose] public section


/-! From occurrence labels to the two index fields of the packing estimates. -/

noncomputable section
namespace C710.Isolation.Deco

open Blocks Packing Routes Marks
open scoped ENNReal

variable {d : ℕ} (D : Deco d) {P : Piece} {dual : Bool}
  {s : Finset (Site d)} {w : Site d → ℝ}

/-- L16, lines 245–275. Distinct dummy numbers distinguish the edges
outside the two routes. Only the left summand can carry a mark. -/
abbrev Label := Tag ⊕ ℕ

def render (l : Label) (sm : Bool) (x : Site d) :=
  match l with
  | .inl t => D.edge t sm x
  | .inr _ => Marks.ordinary D.S D.p sm x

def coord (l : List Label) (t : Tag) := l.idxOf (.inl t)

def valid (P : Piece) (l : List Label) (t : Tag) :=
  if P.first = [] then Sum.inl t ∉ l
  else ∃ i, i ∈ P.first ∧ ∃ hi : i < l.length, l[i] = .inl t

variable {D} {l : List Label}

/-- L13 and L16, lines 245–275. The second tag is absent or at
a different occurrence. The first tag obeys the table restriction. -/
theorem indices (hn : l.Nodup) (hl : l.length = P.edges.length)
    (he : valid P l D.e) (hne : D.e ≠ D.f) :
    P.Allowed (coord l D.e) (coord l D.f) := by
  unfold Piece.Allowed coord
  rw [← hl]
  refine ⟨?_,List.idxOf_le_length,?_⟩
  · unfold valid at he
    split at he
    next h => rw [ite_eq_left h]; exact List.idxOf_eq_length he
    next h =>
      obtain ⟨i,hi,hi',ht⟩ := he
      rw [ite_eq_right h, ← ht,hn.idxOf_getElem i hi']
      exact hi
  intro hf heq
  have hh := List.getElem_idxOf (heq.trans_lt hf)
  simp only [heq,List.getElem_idxOf hf] at hh
  exact hne (Sum.inl.inj hh.symm)

/-- L16, lines 245–275. On every listed edge the index-based factor
equals the directly tagged factor. -/
theorem tagged (hn : l.Nodup) (hne : D.e ≠ D.f) {i : ℕ} (hi : i < l.length)
    (sm : Bool) (x : Site d) :
    factor D.S D.p D.a D.b (coord l D.e) (coord l D.f) i sm x =
      D.render l[i] sm x := by
  have H (t : Tag) : i = coord l t ↔ l[i] = .inl t := by
    constructor
    · intro h
      subst i
      exact List.getElem_idxOf hi
    intro h
    rw [coord,← h,hn.idxOf_getElem i hi]
  simp only [factor,H]
  cases l[i] with
  | inr => simp [render]
  | inl t =>
    by_cases ht : t = D.e
    · simp [render,edge,hit,ht,hne]
    simp [render,edge,hit,ht]
    split <;> simp

variable (D)

def drawn (dual : Bool) (s : Finset (Site d)) (w : Site d → ℝ)
    (P : Piece) (l : List Label) (sm : ℕ → Bool) (c : P.Occurrence → Site d)
    (z : Rooted (Site d) (root P)) (e : P.Occurrence) :=
  let x := delta P.left P.right c z e
  if e.val < P.edges.length then D.render (l[e.val]?.getD (.inr 0)) (sm e.val) x
  else finalLine P dual s w x

def represented (dual : Bool) (s : Finset (Site d)) (w : Site d → ℝ)
    (P : Piece) (z : ℝ≥0∞) :=
  ∃ y, realizes D.S D.p dual D.a D.b s w P y ∧ z ≤ y

variable {D}

/-- L16, lines 220–275. Inject the explicit block variables into the
fixed-root assignments. Allow either orientation on the non-test edges. -/
theorem encode {α : Type} {g : α → ℝ≥0∞}
    (hne : D.e ≠ D.f) (l : List Label) (hl : l.length = P.edges.length) (hn : l.Nodup)
    (he : valid P l D.e) (sm : ℕ → Bool) (c : P.Occurrence → Site d)
    (u : α → Rooted (Site d) (root P)) (hu : Function.Injective u)
    (h : ∀ x, g x = ∏ e, D.drawn dual s w P l sm c (u x) e) :
    D.represented dual s w P (∑' x, g x) := by
  refine ⟨_,⟨_,_,sm,c,indices hn hl he hne,rfl⟩,?_⟩
  unfold localSum
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hu _)
  apply ENNReal.tsum_le_tsum
  intro x
  rw [h]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro e _
  simp only [drawn,pieceLine]
  split
  next ht =>
    have hi := ht.trans_eq hl.symm
    rw [List.getElem?_eq_getElem hi,Option.getD_some,tagged hn hne hi]
  rfl

end C710.Isolation.Deco
