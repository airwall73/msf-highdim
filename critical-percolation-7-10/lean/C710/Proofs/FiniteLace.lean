module

public import C710.Proofs.Exhaustion

@[expose] public section


/-! Finite graph BCHSS input and the positive diagram comparison on induced graphs. -/

noncomputable section
namespace C710.Exhaustion

open Finset Blocks Lace MeasureTheory
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {V : Finset (Site d)}

/-- LBCH1, lines 176–190. The induced graph kernels for (4.12)–(4.21).
The two arguments of an edge are actual vertices, not a displacement. -/
structure Net (d : ℕ) where
  V : Finset (Site d)
  T : Site d → Site d → ℝ≥0∞
  X : Site d → Site d → ℝ≥0∞

def graphNet (hs : S.Finite) (p : unitInterval) (V : Finset (Site d)) : Net d :=
  ⟨V,fun x y => ENNReal.ofReal (prob S p V x y),fun x y => ENNReal.ofReal (step hs p V x y)⟩

namespace Net

variable (G : Net d)

def tri (x : Site d) (a : Pair d) :=
  G.T x a.1 * G.T x a.2 * G.T a.1 a.2

def bond (a b : Pair d) := G.T a.1 b.1 * G.X a.2 b.2

def bridge (b c : Pair d) :=
  G.T b.1 b.2 * G.T b.1 c.2 * G.T b.2 c.1 * G.T c.1 c.2 +
    if b.2 = c.1 then
      ∑ w ∈ G.V, G.T c.1 w * G.T w b.1 * G.T w c.2 * G.T b.1 c.2
    else 0

def link (a c : Pair d) := ∑ b ∈ G.V ×ˢ G.V, G.bond a b * G.bridge b c

def links : ℕ → Pair d → Site d → ℝ≥0∞
  | 0, a, x => ∑ b ∈ G.V ×ˢ G.V, G.bond a b * G.tri x b
  | n+1, a, x => ∑ c ∈ G.V ×ˢ G.V, G.link a c * links n c x

def diagram (n : ℕ) (x : Site d) :=
  ∑ a ∈ G.V ×ˢ G.V, G.tri 0 a * G.links n a x

/-- L02, lines 176–195. Comparison data for every occurrence of
an ordinary or smeared line, including those incident on a root. -/
structure Below (T X : PositiveKernel d) : Prop where
  ordinary : ∀ x y, G.T x y ≤ T (x-y)
  smeared : ∀ x y, G.X x y ≤ X (x-y)

variable {G} {T X : PositiveKernel d}

/-- L02, line 186. Comparison at either end. -/
theorem Below.tri_le (h : G.Below T X) (x : Site d) (a : Pair d) :
    G.tri x a ≤ triangle T x a :=
  mul_le_mul' (mul_le_mul' (h.ordinary _ _) (h.ordinary _ _)) (h.ordinary _ _)

/-- L02, line 187. Comparison for the two parallel entering lines. -/
theorem Below.bond_le (h : G.Below T X) (a b : Pair d) :
    G.bond a b ≤ first T X a b := mul_le_mul' (h.ordinary _ _) (h.smeared _ _)

/-- L02, lines 188–189. Bound Q and H separately, preserving the
identification v = s while extending the sum over w. -/
theorem Below.bridge_le (h : G.Below T X) (b c : Pair d) :
    G.bridge b c ≤ second T b c := by
  unfold bridge second square identified
  apply add_le_add
  · exact mul_le_mul' (mul_le_mul' (mul_le_mul' (h.ordinary _ _) (h.ordinary _ _))
      (h.ordinary _ _)) (h.ordinary _ _)
  split
  · refine le_trans (sum_le_sum fun _ _ => ?_) (ENNReal.sum_le_tsum G.V)
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (h.ordinary _ _) (h.ordinary _ _))
      (h.ordinary _ _)) (h.ordinary _ _)
  exact le_rfl

/-- L02, lines 179 and 187–189. Dominate one pair without imposing
a bound on the order or assuming transitivity of the finite graph. -/
theorem Below.link_le (h : G.Below T X) (a c : Pair d) :
    G.link a c ≤ pair T T X a c := by
  unfold link pair
  exact le_trans (sum_le_sum fun b _ => mul_le_mul' (h.bond_le a b) (h.bridge_le b c))
    (ENNReal.sum_le_tsum _)

/-- L02, lines 176–190. Induction through all intact pairs. -/
theorem Below.links_le (h : G.Below T X) (n : ℕ) (a : Pair d) (x : Site d) :
    G.links n a x ≤ chain T X n a x := by
  induction n generalizing a with
  | zero =>
    rw [links,chain]
    exact le_trans (sum_le_sum fun b _ => mul_le_mul' (h.bond_le a b) (h.tri_le x b))
      (ENNReal.sum_le_tsum _)
  | succ n ih =>
    rw [links,chain]
    exact le_trans (sum_le_sum fun c _ => mul_le_mul' (h.link_le a c) (ih c))
      (ENNReal.sum_le_tsum _)

end Net

/-- L02, lines 186–195. Translation invariance is used only for the
dominating lattice kernels. -/
theorem below (h : Admissible S) (p : unitInterval) (V : Finset (Site d)) :
    (graphNet h.finite p V).Below (positiveTau S p) (smeared S p) := by
  obtain ⟨ht,hx⟩ := even_lines h p
  constructor
  · intro x y
    rw [flip ht x y]
    exact ENNReal.ofReal_le_ofReal (prob_le h p V x y)
  intro x y
  rw [flip hx x y,smear_sum h.finite]
  exact ENNReal.ofReal_le_ofReal (step_le h p V x y)

/-- L02, lines 176–195. The full finite-box majorant at order n+1
is bounded by the unrestricted lattice diagram. -/
theorem diagram_le (h : Admissible S) (p : unitInterval) (V : Finset (Site d))
    (n : ℕ) (x : Site d) :
    (graphNet h.finite p V).diagram n x ≤ majorant S p n x := by
  have hb := below h p V
  unfold Net.diagram majorant
  exact le_trans (sum_le_sum fun a _ => mul_le_mul' (hb.tri_le 0 a) (hb.links_le n a x))
    (ENNReal.sum_le_tsum _)

/-- LBCH3, line 195. The finite remainder in BCHSS (3.9)–(3.10),
written by subtraction with Jτ in the induced graph. -/
def residual (hs : S.Finite) (p : unitInterval) (V : Finset (Site d))
    (a : ℕ → Site d → ℝ) (m : ℕ) (x : Site d) :=
  prob S p V 0 x - (tail hs p V 0 x +
    ∑ i ∈ range (m+1), ∑ y ∈ V, signed a i y * tail hs p V y x)

/-- LBCH1 and LBCH3, lines 176–195. A common family of finite-graph
coefficients (BCHSS §3.2, (3.9), (3.10), (3.13), (3.33), (3.36) and
§4.1, (4.21)). Coefficients are extended by zero outside V. -/
structure FiniteOrders (hs : S.Finite) (p : unitInterval) (V : Finset (Site d))
    (a : ℕ → Site d → ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ a i x
  support : ∀ i x, x ∉ V → a i x = 0
  atZero : a 0 0 = 0
  double : ∀ x ≠ 0, a 0 x ≤ (bondLaw S p).real (inside V ⁻¹' doubleEvent x)
  positive : ∀ n x, ENNReal.ofReal (a (n+1) x) ≤ (graphNet hs p V).diagram n x
  remainder : ∀ n x, x ∈ V → ENNReal.ofReal |residual hs p V a (n+1) x| ≤
    ∑ y ∈ V, ENNReal.ofReal (a (n+1) y) * (graphNet hs p V).X y x

/-- LBCH1 and LBCH3, lines 176–195. Only the finite-graph results are
external. No limiting coefficients, convergence or infinite sums enter. -/
def FiniteBCH (hs : S.Finite) : Prop :=
  ∀ (p : unitInterval) (V : Finset (Site d)), 0 ∈ V → ∃ a, FiniteOrders hs p V a

end C710.Exhaustion
