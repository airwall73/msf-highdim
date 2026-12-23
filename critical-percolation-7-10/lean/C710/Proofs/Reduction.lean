module

public import C710.Proofs.Approach
public import C710.Proofs.Averaging
public import C710.Proofs.Ladder
public import C710.Proofs.Criterion

@[expose] public section


/-! The reduced set of hypotheses for Proposition 1.2 after the §2.3 passage. -/

noncomputable section
namespace C710.Criterion

open Lace Filter Topology
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {a : unitInterval} {C : ℝ} {ρ : ℝ≥0∞}
  {p : ℕ → unitInterval} {u : ℕ → Site d → ℝ} {f : Site d → ℝ}

/-- CRIT, lines 126–153, 195 and 310–312, 407–410. Four external
specializations. The finite graph expansion still needs a lattice proof. -/
structure Literature (S : Set (Site d)) : Prop where
  /-- LAB, line 312. Susceptibility divergence. -/
  sharp : Divergence S
  /-- LEXP, lines 195 and 310. Subcritical summability. -/
  decay : Marked.SubcriticalSum S
  /-- LBK, lines 149 and 195. Two finite disjoint connection witnesses. -/
  bk : ∀ q : unitInterval, Tails.ConnectionBK S q
  /-- LHARA, lines 407–410. Asymptotic of the reference walk. -/
  walk : Hara S

/-- L02, lines 176–195 and 275. The lattice pivot construction and
the two positive diagram comparisons, along a subcritical approach. -/
def LatticeExpansion (S : Set (Site d)) : Prop :=
  ∀ p : ℕ → unitInterval, Approach S p → ∃ a R, Family S p a R

/-- T02, lines 132–135. The subcritical box estimate before T04. -/
def BoxMass (S : Set (Site d)) (a : unitInterval) : Prop :=
  ∃ A : ℝ, ∀ q : unitInterval, a < q → q < pc S → ∀ L ≥ 8, ∀ s : Finset (Site d),
    (∀ x ∈ s, ‖x‖ ≤ L) → ∑ x ∈ s, tau S q x ≤ A * L ^ 2

/-- T03 and T05, lines 136–145. Subcritical coordinate estimates on
the same interval, with a constant independent of p and L. -/
def CoordinateTails (S : Set (Site d)) (a : unitInterval) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ q : unitInterval, a < q → q < pc S → ∀ L ≥ 8,
    Tails.CoordinateBounds (tau S q) B L

/-- T02 and TAIL, lines 132–153. Critical transfer of the box estimate
and completion of all three bounds in (4). -/
theorem spatial_bounds (h : Admissible S) (ha : a < pc S) (hm : BoxMass S a)
    (ht : CoordinateTails S a) (hb : Tails.ConnectionBK S (pc S)) :
    ∃ B, Tails.Bounds (tau S (pc S)) B := by
  obtain ⟨A,hA⟩ := hm
  obtain ⟨B,hB,hu⟩ := ht
  apply Tails.from_coordinates (A := A) h hb ha hB _ hu
  intro L hL s hsite
  obtain ⟨v,hv,hh,hl⟩ := exists_seq_strictMono_tendsto' ha
  apply le_of_tendsto (tendsto_finsetSum _ fun x _ =>
    Coupling.tau_tendsto S hv.monotone hl x)
  exact Eventually.of_forall fun n => hA _ (hh n).1 (hh n).2 L hL s hsite

/-- LADDER, lines 211–277. Only the single-positive-order tests are
left, given the unmarked bounds and the three spatial estimates. -/
def LocalOrders (S : Set (Site d)) : Prop :=
  ∀ (a : unitInterval) (C : ℝ) (ρ : ℝ≥0∞), Window S a C ρ →
    ∀ p : ℕ → unitInterval, Approach S p → (∀ n, a < p n ∧ p n < pc S) →
    ∀ B, Tails.Bounds (tau S (pc S)) B → MarkedOrders S p

/-- L07 and LADDER, lines 195–277. Use the same lattice family for
the signed equation and for both uniform bounds, at every parameter. -/
theorem subcritical_data (hd : 7 ≤ d) (h : Admissible S) (hl : Literature S)
    (hw : Window S a C ρ) (ha : Approach S p) (hp : ∀ n, a < p n ∧ p n < pc S)
    {B : ℝ} (ht : Tails.Bounds (tau S (pc S)) B)
    (hexp : LatticeExpansion S) (hm : MarkedOrders S p) :
    ∃ u, Equation S p u ∧ Uniform (tau S (pc S)) u := by
  obtain ⟨t,R,hf⟩ := hexp p ha
  have hb (n) := hw.bounds _ (hp n).1 (hp n).2
  have hz (n) := (order_zero (hp n).2.le (hf.expansion n).zero (hl.bk (p n)).double ht).1
  have hs (n) : Summable (fun j : ℕ × Site d => signed (t n) j.1 j.2) :=
    absolute h (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Marked.triangle hd hw.positive (hb n).1 hl.decay (ha.below n)))
      (hb n).2 hw.rate (hf.expansion n).bound (hz n)
  refine ⟨fun n => kernel (t n), fun n => ?_,
    uniform_of_orders hf (fun n => (hp n).2.le) (fun n => (hl.bk _).double) ht hs hm⟩
  exact equation_of_expansion hd h (steps_exist (by omega) h) hw.positive (hb n).1
    hl.decay (ha.below n) (hb n).2 hw.rate (hf.expansion n) (hz n)

/-- IR, lines 309–316. The full critical kernel data justified before
applying either the interior or the endpoint deconvolution estimate. -/
structure CriticalKernel (S : Set (Site d)) (f : Site d → ℝ) : Prop where
  /-- K02 and D02, lines 309–312 and 340–341. This symmetry comes from L07. -/
  symmetry : Isotropic f
  /-- K02 and D02, lines 309–312 and 340–341. The same symmetry for F. -/
  denominatorSymmetry : Isotropic (denominator S (zc S) f)
  mass : Moment f (9/4) 1
  envelopes : Envelopes (tau S (pc S)) f
  numeratorMass : (fourier (numerator f) 0).re = (zc S)⁻¹
  ir : infrared (tau S (pc S)) (numerator f) (denominator S (zc S) f) (curvature S f)

/-- K01 through K08 and IR, lines 309–316. Select one limit, derive
the weak tests and Taylor expansion there and obtain the actual quotient. -/
theorem critical_kernel (hd : 7 ≤ d) (h : Admissible S) (hs : Marked.SubcriticalSum S)
    (ha : Approach S p) (he : Equation S p u) (hu : Uniform (tau S (pc S)) u)
    (hC : 0 < C) (hf : ∀ n, fourierBound S (p n) C) : ∃ f, CriticalKernel S f := by
  obtain ⟨f,φ,hφ,hc,hm,hP⟩ := compactness hu
  have he' : Equation S (p ∘ φ) (u ∘ φ) := fun n => he (φ n)
  have ha' := ha.subseq hφ
  obtain ⟨hn,_,hz⟩ := zero_limit h.finite ha' he' hc
  have ht := taylor h he' hc hm hz
  obtain ⟨hw,hb,_⟩ := weak_limit hd h ha' hs hc he' hC (fun n => hf (φ n))
  exact ⟨f,limit_symmetry h he' hc,denominator_symmetry h he' hc,hm,hP,hn,
    infrared_limit hd h (steps_exist (by omega) h) ha' hc he' hs hw hb ht⟩

/-- D10, lines 379–389. The interior estimate for critical kernels. -/
def InteriorStep (S : Set (Site d)) : Prop :=
  ∀ f, CriticalKernel S f → Interior (tau S (pc S)) (numerator f)
    (denominator S (zc S) f) (curvature S f)

/-- WEAK, lines 391–405. Endpoint weak derivatives after IT1 for the same kernel. -/
def EndpointStep (S : Set (Site d)) : Prop :=
  ∀ f, CriticalKernel S f → Derivatives S f

/-- CRIT, lines 114–122 and 413–419. The internal gaps for a graph.
IF and IB remain antecedents of the original proposition. -/
structure Gaps (S : Set (Site d)) : Prop where
  /-- T02, lines 132–135. -/
  box : ∀ a C ρ, Window S a C ρ → BoxMass S a
  /-- T03 and T05, lines 136–145. -/
  tail : ∀ a C ρ, Window S a C ρ → CoordinateTails S a
  /-- L02, lines 176–195. -/
  lattice : LatticeExpansion S
  /-- LADDER, lines 211–277. -/
  orders : LocalOrders S
  /-- D10, lines 379–389. -/
  interior : InteriorStep S
  /-- WEAK, lines 391–405. -/
  endpoint : EndpointStep S

/-- CRIT, lines 114–122 and 413–419. Conditional proof from the explicit
internal and external inputs. No independently chosen transform, walk
data, Taylor expansion or multiplier equation is required. -/
theorem spatial_of_gaps
    (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (gaps : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Gaps S) :
    claim_spatialCriterion := by
  intro d S hd h h₀
  obtain ⟨_,C,ρ,hz,hC,hr,hb⟩ := h₀
  have hl := lit d S hd h
  have hg := gaps d S hd h
  obtain ⟨a,hw⟩ := window_of_z hd h hz hC hr hb
  obtain ⟨p,ha,hp⟩ := approach_window hd h hw hl.sharp
  obtain ⟨B,hT⟩ := spatial_bounds h hw.below (hg.box a C ρ hw) (hg.tail a C ρ hw) (hl.bk _)
  obtain ⟨u,he,hu⟩ := subcritical_data hd h hl hw ha hp hT hg.lattice
    (hg.orders a C ρ hw p ha hp B hT)
  obtain ⟨f,hf⟩ := critical_kernel hd h hl.decay ha he hu hC
    (fun n => (hw.bounds _ (hp n).1 (hp n).2).1)
  have hD := endpoint_data hd h.finite hT hf.mass hf.envelopes hf.ir (hg.interior _ hf)
  obtain ⟨_,hA,heq⟩ := endpoint_equivalent hd h ha.positive (walk_input hd h) hl.walk
    hf.numeratorMass hD (hg.endpoint _ hf)
  exact ratio hA heq

end C710.Criterion
