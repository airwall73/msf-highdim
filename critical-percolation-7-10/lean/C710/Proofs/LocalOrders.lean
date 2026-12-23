module

public import C710.Proofs.OrderRate
public import C710.Proofs.Reduction

@[expose] public section


/-! The two positive-order estimates of §2.2, conditional only on
the coordinate identifications of the listed rooted graphs and LNW,
given the ordinary bounds and the spatial envelope. -/

noncomputable section
namespace C710.Isolation

open Marks Packing Lace Criterion
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : ℕ → unitInterval}
  {A B r a b l : ℝ} {dual : Bool}

/-- LADDER, lines 168–172 and 205–277. Convert the local graph bounds
to simultaneous real-valued polynomial-geometric tests at every order. -/
theorem order_tests (h : Admissible S) (hx : Reindex S) (hp : ∀ n, p n ≤ pc S)
    (hr : 0 < r) (hr' : r < 1) (hA : 0 ≤ A)
    (hu : ∀ n, tDiagram S (p n) ≤ ENNReal.ofReal A ∧ blockBound S (p n) (ENNReal.ofReal r))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : l ≤ a+b)
    (hB : 1 ≤ B)
    (hc : ∀ q ≤ pc S, ∀ s w, Test dual s w →
      ∀ (P : Piece) (i j : ℕ), P.Allowed i j → ∀ sm c,
        localSum S q dual a b P i j sm s w c ≤ ENNReal.ofReal B) :
    OrderTests S p dual l := by
  have h0 := zero_le_one.trans hB
  let M := B+B
  have h₁ : 1 ≤ M := by unfold M; linarith
  have h₂ : 0 ≤ M := zero_le_one.trans h₁
  let k := ⌈a+b⌉₊+2
  refine ⟨A+3^k*M^5/r^4,r,k,by positivity,hr,hr',?_⟩
  intro n m g hg
  apply dominated (by positivity) hl hg
  intro s w hw
  obtain ⟨ht,hrb⟩ := hu n
  refine le_trans (all_placements (M := ENNReal.ofReal M ^ 5 * ENNReal.ofReal r ^ (m-3))
    h hrb ha hb (test_le hw) ?_) ?_
  · rintro ⟨e,f⟩ hef
    have H := hx (p n) (hp n) dual a b ha hb m e f hef s w hw
    apply placement h hrb (ENNReal.one_le_ofReal.mpr h₁) (ENNReal.ofReal_lt_one.mpr hr').le hef
    rw [show ENNReal.ofReal M = ENNReal.ofReal B + ENNReal.ofReal B from ENNReal.ofReal_add h0 h0]
    apply H.bound
    rintro P z ⟨i,j,sm,c,hij,rfl⟩
    exact hc _ (hp n) _ _ hw P i j hij sm c
  exact (add_le_add (mul_le_mul' ht le_rfl) le_rfl).trans (polynomial_bound m a b hr hr' hA h₂)

/-- LADDER, lines 168–172, 195 and 245–277. Derive both tests (6) and
(7). For a negative exponent the initial pointwise envelope suffices. -/
theorem local_orders (hd : 7 ≤ d) (h : Admissible S) (hs : Marked.SubcriticalSum S)
    (nw : NashWilliams) (hx : Reindex S) : LocalOrders S := by
  intro q C ρ hw p hp hw' B ht
  obtain ⟨r,hr,hr',hle⟩ := rate hw.rate
  let A := |∫ k : Frequency d, C^3 * (‖k‖ ^ (2*3))⁻¹ ∂torusMeasure d|
  have hA : 0 ≤ A := abs_nonneg _
  have hu (n) : tDiagram S (p n) ≤ ENNReal.ofReal A ∧
      blockBound S (p n) (ENNReal.ofReal r) := by
    obtain ⟨hf,hb⟩ := hw.bounds _ (hw' n).1 (hw' n).2
    exact ⟨(Marked.triangle hd hw.positive hf hs (hp.below n)).trans
      (ENNReal.ofReal_le_ofReal (le_abs_self _)), le_trans hb hle⟩
  have H {a b l D : ℝ} {dual : Bool} := order_tests (a := a) (b := b) (l := l) (B := D)
    (dual := dual) h hx (fun n => (hw' n).2.le) hr hr' hA hu
  constructor
  · obtain ⟨M,hM,hc⟩ := seven (a := 2) nw h.finite ht false (by simp)
    exact H (a := 2) (b := 1/4) (by norm_num) (by norm_num) (by norm_num) hM hc
  intro t hdec
  let u := if 0 ≤ t then t else 4
  have hu' : 0 ≤ u ∧ t ≤ u ∧ Decay (tau S (pc S)) u := by
    unfold u
    split
    · exact ⟨by assumption,le_rfl,hdec⟩
    exact ⟨by norm_num,by linarith,Criterion.start ht⟩
  obtain ⟨M,hM,hc⟩ := seven (a := u) nw h.finite ht true (fun _ => hu'.2.2)
  exact H (b := 1/2) hu'.1 (by norm_num) (add_le_add_left hu'.2.1 _) hM hc

end C710.Isolation
