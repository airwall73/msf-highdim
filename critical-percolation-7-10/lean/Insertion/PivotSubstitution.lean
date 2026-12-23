module

public import Insertion.PivotTable

@[expose] public section


/-! P11–P15. From the trace bound, product rule and six orbit integrals
to all thirty prices at lines 682–738, 769–792. -/
noncomputable section
namespace C710.Continuation.Derivative
open NoBLE.Finite (val)
open Orbit
open scoped ENNReal

inductive Slot : Fin 6 → ℕ → ℕ → Point → Prop where
  | root : Slot 0 1 6 0
  | single {x : Point} (hx : x ≠ 0) : Slot 1 0 0 x
  | double (l : Fin 4) {x : Point} (hx : x ≠ 0) : Slot l.succ.succ 1 l.val x

variable {i : Fin 6} {n l : ℕ} {x : Point} {p : unitInterval} {j : Fin 5}

theorem Slot.order (h : Slot i n l x) : n = degree i := by
  cases h with
  | root | single => rfl
  | double r _ => fin_cases r <;> rfl

/-- Open, lines 691–705 and 733–746. Ordinary nonnegative integral
upper bounds for the origin and the entire punctured lattice. -/
def OrbitInputs : Prop :=
  ∀ i n l x, Slot i n l x →
    cost (n+1) l x ≤ val (table i).i10 ∧ cost (n+1) (l+1) x ≤ val (table i).i11 ∧
    cost (n+2) l x ≤ val (table i).i20 ∧ cost (n+2) (l+1) x ≤ val (table i).i21 ∧
    cost (n+3) (l+1) x ≤ val (table i).i31 ∧ cost (n+3) (l+2) x ≤ val (table i).i32

def weightBound (j : Fin 5) (n l : ℕ) (x : Point) :=
  let b := params j
  Uprice (outer j) (val b.A) (val b.B) (val b.C) (n+1) (l+1) x

def productBound (j : Fin 5) (n l : ℕ) (x : Point) :=
  let b := params j
  let g := gamma j
  2 * weightBound j n l x + g^(n+2)*cost (n+2) (l+1) x +
    2/5*g^n*((val b.D)^2*cost (n+1) (l+1) x +
      2*val b.D*val b.E*cost (n+2) (l+1) x + (val b.E)^2*cost (n+3) (l+1) x) +
    4/5*g^(n+1)*(val b.D*cost (n+1) l x + val b.E*cost (n+2) l x)

/-- Open, N21 at lines 682–689 and the product rule at 707–726.
All coefficients are fixed before the choice of p or x. -/
structure Differentiated (p : unitInterval) (j : Fin 5) : Prop where
  trace : TraceBound p (val (params j).A) (val (params j).B) (val (params j).C)
  product : ∀ i n l x, Slot i n l x → markedRate p n l x ≤ ENNReal.ofReal (productBound j n l x)

theorem gamma_pos (j : Fin 5) : 0 < gamma j := by
  fin_cases j <;> norm_num [gamma,outer,alpha]

theorem w_pos (j : Fin 5) (i : Fin 6) : 0 < w j i := by
  have ha : 0 < val (params j).A := by fin_cases j <;> norm_num [val,params]
  have ht : 0 < val (table i).i21 := by fin_cases i <;> norm_num [val,table]
  have hg := gamma_pos j
  unfold w
  dsimp only
  apply mul_pos (by positivity)
  apply add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos ha ht) ?_) ?_ <;>
    unfold val <;> positivity

theorem weight_le (ho : OrbitInputs) (hs : Slot i n l x) (j : Fin 5) :
    weightBound j n l x ≤ w j i := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := ho i n l x hs
  have hg := gamma_pos j
  unfold weightBound Uprice w
  dsimp only
  rw [← hs.order]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hg.le _)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by unfold val; positivity))
    (mul_le_mul_of_nonneg_left hc (by unfold val; positivity)))
      (mul_le_mul_of_nonneg_left hb (by unfold val; positivity))

theorem product_le (ho : OrbitInputs) (hs : Slot i n l x) (j : Fin 5) :
    productBound j n l x ≤ derivative j i := by
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := ho i n l x hs
  have hg := gamma_pos j
  have hw := weight_le ho hs j
  simp only [productBound,derivative,← hs.order]
  have hv (a) : 0 ≤ val a := by unfold val; positivity
  have ht := hv (params j).D
  have hu := hv (params j).E
  gcongr

theorem endpoint (ho : OrbitInputs) (ht : Differentiated p j) (hs : Slot i n l x) :
    EndpointCheck p (outer j) (val (params j).A) (val (params j).B) (val (params j).C)
      n l x (allowance j i) := by
  have hg := gamma_pos j
  have hw := w_pos j i
  refine ⟨w j i,hw,weight_le ho hs j,Or.inl ⟨derivative j i,?_,
    (ht.product i n l x hs).trans (ENNReal.ofReal_le_ofReal (product_le ho hs j)),?_⟩⟩
  · simp only [derivative,val]; positivity
  rw [hs.order]
  exact margins j i

/-- Remaining analytic inequalities along each segment, lines 682–726. -/
def SegmentBounds : Prop :=
  ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p → Differentiated p j

theorem prices (ho : OrbitInputs) (hb : SegmentBounds) : PivotPrices := by
  apply RateChecks.prices
  intro j hj p hp hs
  have ht := hb j hj p hp hs
  exact ⟨_,_,_,ht.trace,endpoint ho ht .root,fun _ hx => endpoint ho ht (.single hx),
    fun l _ hx => endpoint ho ht (.double l hx)⟩

end C710.Continuation.Derivative
