module

public import Insertion.DirectedLimit
public import C710.Proofs.SquareStart

@[expose] public section


/-! INIT and P04, lines 576, 749–755, 769–795 and 1571–1592.
Both calculations use the same finite lace identities. Only the positive
diagram comparisons and the spatial coefficients depend on the box. -/
noncomputable section
namespace C710.NoBLE.Directed
open Orbit Numeric Finset Continuation

/-- Open order comparisons at lines 1571–1577. The cost at each order is
uniform over all frequencies and paid with a computed summable sequence. -/
def Paid (f : Wave → ℕ → ℂ) (a : ℝ) :=
  ∃ g, Computed g a ∧ ∀ k n, ‖f k n‖ ≤ g n

theorem Paid.sum {f : Wave → ℕ → ℂ} {a : ℝ} (h : Paid f a) (k : Wave) :
    Summable (f k) := by
  obtain ⟨g,hg,hf⟩ := h
  exact Summable.of_norm_bounded hg.allowance.sum (hf k)

theorem Paid.bound {f : Wave → ℕ → ℂ} {a : ℝ} (h : Paid f a) (k : Wave) :
    ‖∑' n, f k n‖ ≤ a := by
  have hs := (h.sum k).norm
  obtain ⟨g,hg,hf⟩ := h
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (hf k) hg.allowance.sum).trans hg.allowance.bound)

/-- Outstanding diagram inequalities (lines 1571–1577), including the
single-direction price p I. The verifier must use the same L as FiniteLace. -/
structure Diagrams (p : unitInterval) (L : Laces) (I : ℝ) : Prop where
  xi : ∃ a, Paid (fun k n => (L k n).xi) a
  psi : ∀ i, ∃ a, Paid (fun k n => (L k n).psi i) a
  directed : ∀ i, Paid (fun k n => (L k n).directed i) I
  pi : ∀ i j, Paid (fun k n => (L k n).pi i j) (p * I)
  small : 20 * (p : ℝ) * I < 1 - mu p

variable {p : unitInterval} {L : Laces} {I : ℝ}

theorem Diagrams.converges (h : Diagrams p L I) : Converges L :=
  ⟨h.xi.choose_spec.sum,fun k i => (h.psi i).choose_spec.sum k,
    fun k i => (h.directed i).sum k,fun k i a => (h.pi i a).sum k⟩

def ratio (p : unitInterval) (I : ℝ) := 20 * (p : ℝ) * I / (1 - mu p)

theorem Diagrams.price (h : Diagrams p L I) (hp : p < pc nnSteps) :
    0 ≤ ratio p I ∧ ratio p I < 1 ∧
    ∀ k i, mass ((limit L k).pi i) ≤ (1-mu p)*ratio p I := by
  have hm := sub_pos.mpr (mu_range hp).2
  have hi : 0 ≤ I := (norm_nonneg _).trans ((h.directed (true,0)).bound 0)
  have hp' := p.property.1
  refine ⟨by unfold ratio; positivity,(div_lt_one hm).mpr h.small,fun k i => ?_⟩
  unfold mass
  refine (sum_le_sum (s := univ) fun j _ => (h.pi i j).bound k).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card Dir = 20 by decide,
    ratio,mul_div_cancel₀ _ hm.ne']
  push_cast
  ring

/-- Open coefficient comparisons at lines 576, 749–755 and 1577–1592.
The terms are fixed by the directed block formulas at every order. -/
structure Tests (p : unitInterval) (B : ℝ) (l : Finite.Limits)
    (L : Laces) (u v : Orders) (a S c e : ℝ) : Prop where
  finite : FiniteLace p L
  estimates : ∃ I, Diagrams p L I
  numerator : ∀ k i, fourier (u i) k = phi p k (limit L k) i
  denominator : ∀ k i, fourier (v i) k = den p k (limit L k) i
  iso : ∀ n, Criterion.Isotropic (u n)
  symm : ∀ n, Criterion.Isotropic (v n)
  phiCost : OrderBound (fun n x => bracket x^2 * |u n x|) B
  denCost : OrderBound (fun n x => bracket x^2 * |v n x|) B
  radius : OrderBound (fun n x => |center u c n x|) e
  signed : OrderBound (fun n x => correction v a n x * euclidean x^2) S
  limits : Finite.val l.floor ≤ c ∧ c ≤ Finite.val l.cap ∧ e ≤ Finite.error l ∧
    Finite.val l.slope ≤ a ∧ S ≤ Finite.val l.trace

variable {B a S c e : ℝ} {l : Finite.Limits} {u v : Orders}

theorem Tests.orders (h : Tests p B l L u v a S c e) (hp : p < pc nnSteps) :
    OrderChecks p u v B a S c e := by
  obtain ⟨I,hI⟩ := h.estimates
  obtain ⟨hq,hu,hb⟩ := hI.price hp
  exact ⟨h.iso,h.symm,h.phiCost,h.denCost,h.radius,h.signed,_,_,.powers hq hu,
    truncations hp (h.finite.equations hI.converges) ⟨hq,hu,hb,h.numerator,h.denominator⟩⟩

theorem Tests.at_point (h : Tests p B l L u v a S c e) (hp : p < pc nnSteps) :
    Finite.ExpansionAt p B l := ⟨u,v,a,S,c,e,h.orders hp,h.limits⟩

/-- Open initial diagram and coefficient tests, lines 576, 784, 1571–1592. -/
def InitialTests := ∃ B L u v a S c e, Tests StartingPoint.start B Finite.startLimits L u v a S c e

theorem start (h : InitialTests) : Finite.StartExpansion := by
  obtain ⟨B,L,u,v,a,S,c,e,h⟩ := h
  exact ⟨B,h.at_point NoSquare.start_below⟩

end C710.NoBLE.Directed
