module

public import Insertion.OrbitPrices

@[expose] public section


/-! N22–N24I and P11–P15, lines 682–738 and 769–792.
One can use the product-rule price or certify Minkowski by
polynomial inequalities at each of the six endpoint classes. -/
noncomputable section
namespace C710.Continuation
open Orbit
open scoped ENNReal

/-- M is the allowed total price. U bounds the additional W,
and P bounds V. Squaring is done only after checking the sign. -/
structure SquareCheck (n : ℕ) (M U P : ℝ) : Prop where
  pos : 0 < P
  room : 0 ≤ M - ((n:ℝ)+4)*U - P
  square : 16*U*P ≤ (M - ((n:ℝ)+4)*U - P)^2

theorem SquareCheck.bound {n : ℕ} {M U P : ℝ} (h : SquareCheck n M U P) (hu : 0 < U) :
    (2*Real.sqrt U + Real.sqrt P)^2 + n*U ≤ M := by
  have hh : 4*Real.sqrt U*Real.sqrt P ≤ M - ((n:ℝ)+4)*U - P := by
    apply le_of_sq_le_sq _ h.room
    rw [mul_pow,mul_pow,Real.sq_sqrt hu.le,Real.sq_sqrt h.pos.le]
    norm_num
    exact h.square
  linarith only [hh,Real.sq_sqrt hu.le,Real.sq_sqrt h.pos.le]

/-- Open pointwise prices. The first alternative uses the N24
estimate of the differentiated line (713–726). The second
uses the W and V estimates from N22 (696–705). -/
def EndpointCheck (p : unitInterval) (g A B C : ℝ) (n l : ℕ) (x : Point) (M : ℝ) : Prop :=
  ∃ U : ℝ, 0 < U ∧ Uprice g A B C (n+1) (l+1) x ≤ U ∧
    ((∃ D : ℝ, 0 ≤ D ∧ markedRate p n l x ≤ ENNReal.ofReal D ∧ D+n*U ≤ M) ∨
     ∃ P : ℝ, (alpha*g)^(n+2) * cost (n+2) (l+1) x ≤ P ∧ SquareCheck n M U P)

theorem EndpointCheck.pivot {p : unitInterval} {g A B C M : ℝ} {n l : ℕ} {x : Point}
    (hc : EndpointCheck p g A B C n l x M) (hp : p < pc nnSteps) (hf : F2 p ≤ g)
    (ht : TraceBound p A B C) (hn : n ≤ 1) :
    pivotPrice p n l x ≤ ENNReal.ofReal M := by
  obtain ⟨U,hu,hw,h⟩ := hc
  have hh := (w_price hp hf ht (n := n+1) (by omega) (l+1) x).trans (ENNReal.ofReal_le_ofReal hw)
  rcases h with ⟨D,hd,hm,hle⟩|⟨P,hp',hc⟩
  · apply le_trans _ (ENNReal.ofReal_le_ofReal hle)
    rw [ENNReal.ofReal_add hd (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact add_le_add hm (mul_le_mul_right hh _)
  have hv := (v_price hp hf (n := n+2) (by omega) (l+1) x).trans (ENNReal.ofReal_le_ofReal hp')
  exact (minkowski p n l x hu hc.pos hh hv).trans (ENNReal.ofReal_le_ofReal (hc.bound hu))

/-- Remaining derivative and price tests in the five outer rows
(682–738 and 769–792), including the origin in column (1,6). -/
def RateChecks : Prop :=
  ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    ∃ A B C, TraceBound p A B C ∧
      EndpointCheck p (outer j) A B C 1 6 0 (allowance j 0) ∧
      (∀ x ≠ 0, EndpointCheck p (outer j) A B C 0 0 x (allowance j 1)) ∧
      ∀ l : Fin 4, ∀ x ≠ 0, EndpointCheck p (outer j) A B C 1 l.val x (allowance j l.succ.succ)

theorem RateChecks.prices (h : RateChecks) : PivotPrices := by
  intro j hj p hp hs
  obtain ⟨A,B,C,ht,h₀,h₁,h₂⟩ := h j hj p hp hs
  have hf : F2 p ≤ outer j := (hs p ⟨hp.1,le_rfl⟩).1
  exact ⟨h₀.pivot hp.2.2 hf ht le_rfl,
    fun x hx => (h₁ x hx).pivot hp.2.2 hf ht (by decide),
    fun l x hx => (h₂ l x hx).pivot hp.2.2 hf ht le_rfl⟩

end C710.Continuation
