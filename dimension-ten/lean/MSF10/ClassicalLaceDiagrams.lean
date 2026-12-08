import MSF10.Claim20Closing

/-! The numerical and intact-ladder premises of the critical classical lace expansion. -/

noncomputable section

namespace MSF10

open Set
open WP2 (Site)
open scoped Classical ENNReal

open private criticalLadderBlock criticalLadderMass from MSF10.Statements
open private tau_nonneg tau_root from MSF10.Subcritical
open private econv eOne_adj from MSF10.OdeBlock
open private eOne_ne_zero from MSF10.ClassicalTriangle
open private source_pc_pos from MSF10.FiniteSource
open private tau_mul_le_of_adj from MSF10.Claim20Closing
open private triangleWithLastLeg from MSF10.InputDefinitions

/-- [PROPOSITION] The remaining coefficient obligation in the main theorem. The smallness
comparison and the intact ladders are in the normalization of BCHSS v1, (4.45) and the
reverse chain after (4.57). The critical expansion and marked estimates use Hara v3,
Proposition 1.3, Lemmas 1.7–1.8 and Appendix A. -/
def ClassicalLaceCoefficients : Prop :=
  (∀ p ∈ Ico pTwo pc, ∀ k ∈ torusBox, k ≠ 0 →
    |fourierReal (tau p) k| ≤ (5 / 4) * alpha * greenSymbol k) →
  let B := classicalBarTriangle (tau pc)
  let T := classicalOpenTriangle pc (tau pc)
  let T' := sSup (Set.range (cpow (tau pc) 3))
  2 * T * (1 + B) < 811 / 1000 →
  (∀ reverse a (r : ℕ),
    criticalLadderMass reverse (List.replicate r none) a ≤ ENNReal.ofReal ((2 * T * T') ^ r)) →
  Hara.hDiagram 2 < ∞ →
  ∃ lace : Site dd → ℝ, Hara.CriticalExpansion lace ∧ Hara.MarkedEstimates lace ∧
    ∀ x σ sign, lace (signedPermutation x σ sign) = lace x

/-- [PROVED] The certificate's critical triangle product gives the strict premise used
by the coefficient construction. -/
theorem classicalLace_smallness (cert : NumericCertificate) :
    2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000 :=
  cert.hara_two.trans (by norm_num)

/-- [PROVED] The critical normalized ladder estimate uses the BCHSS block bound and the
identification of the finite triangle suprema. -/
theorem classicalLace_ladders (bchss : BCHSSInput)
    (hPlain : BCHSS.plainTriangle pc < ∞) (hOpen : BCHSS.openTriangle pc < ∞)
    (reverse : Bool) (a : Site dd × Site dd) (r : ℕ) :
    criticalLadderMass reverse (List.replicate r none) a ≤ ENNReal.ofReal
      ((2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) ^ r) := by
  have hT := classicalOpenTriangle_nonneg
  have hT' : 0 ≤ sSup (range (cpow (tau pc) 3)) :=
    Real.sSup_nonneg (forall_mem_range.2 (cpow_nonneg_of_nonneg (tau_nonneg pc) 3))
  have hProduct : BCHSS.triangleProduct pc = ENNReal.ofReal
      (classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) := by
    rw [BCHSS.triangleProduct, openTriangle_eq_ofReal hPlain hOpen,
      plainTriangle_eq_ofReal hPlain, ENNReal.ofReal_mul hT]
  simpa only [← mul_assoc] using
    criticalLadderMass_none_le bchss hProduct (mul_nonneg hT hT') r reverse a

/-- [PROVED] The barred triangle in Hara's threshold premise satisfies the certificate's
critical triangle cap. -/
theorem classicalLace_markedTriangle_lt (cert : NumericCertificate)
    (hPlain : BCHSS.plainTriangle pc < ∞) :
    Hara.triangle 0 0 < ENNReal.ofReal (384629 / 10 ^ 6) := by
  rw [haraTriangle_eq_ofReal hPlain]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr cert.classical_B

private theorem markedTriangle_ge_pc : ENNReal.ofReal pc ≤ Hara.triangle 0 0 := by
  have hτ : pc ≤ tau pc eOne := by
    simpa only [tau_root, mul_one] using
      tau_mul_le_of_adj (p := pc) (MSF.Highdim.spreadPc dd 1).property eOne_adj
  let f (a x y : Site dd) := if x = 0 ∧ y = 0 ∧ a = 0 then (0 : ℝ≥0∞) else
    ENNReal.ofReal (tau pc x) * ENNReal.ofReal (tau pc (y - x)) * ENNReal.ofReal (tau pc (a - y))
  have hOne : ENNReal.ofReal pc ≤ f eOne 0 0 := by
    simpa [f, eOne_ne_zero, tau_root] using ENNReal.ofReal_le_ofReal hτ
  rw [haraTriangle_zero]
  exact hOne.trans ((ENNReal.le_tsum (f := f eOne 0) 0).trans
    ((ENNReal.le_tsum (f := fun x => ∑' y, f eOne x y) 0).trans
      (le_iSup (fun a => ∑' x, ∑' y, f a x y) eOne)))

/-- [PROVED] The existential threshold field of `HaraInput` admits a witness for which
its strict triangle premise is impossible. The lower bound comes from the summand
with the displacement `eOne` and both intermediate sites at zero. -/
theorem classicalLace_markedThreshold_vacuous :
    ∃ ε : ℝ, 0 < ε ∧ ∀ lace : Site dd → ℝ,
      Hara.CriticalExpansion lace → Hara.bubble 2 0 < ENNReal.ofReal ε →
      Hara.triangle 0 0 < ENNReal.ofReal ε → Hara.hDiagram 2 < ∞ → Hara.MarkedEstimates lace := by
  refine ⟨pc, source_pc_pos, ?_⟩
  intro _ _ _ htriangle _
  exact ((not_lt_of_ge markedTriangle_ge_pc) htriangle).elim

namespace ClassicalLace

private abbrev Sites := Site dd
private abbrev Endpoints := Sites × Sites
private abbrev line (x : Sites) : ℝ≥0∞ := ENNReal.ofReal (tau pc x)

private def triangle (s u v : Sites) : ℝ≥0∞ := line (u - s) * line (v - u) * line (v - s)

private def ladderTail : ℕ → Endpoints → Sites → ℝ≥0∞
  | 0 => fun a x => ∑' b : Endpoints, BCHSS.B1 pc a.1 a.2 b.1 b.2 * triangle b.1 b.2 x
  | r + 1 => fun a x => ∑' b, criticalLadderBlock false none a b * ladderTail r b x

/-- [PROPOSITION] A critical majorant for the unweighted coefficient comparison of
BCHSS v1, Proposition 4.1. Order zero uses the square of the two-point function from
(4.34). Order `r + 1` uses the incoming triangle, `r` intact blocks and the final
bond-weighted block and triangle from (4.21). -/
def diagramMajorant : ℕ → Sites → ℝ≥0∞
  | 0 => fun x => line x * line x
  | r + 1 => fun x => ∑' a : Endpoints, triangle 0 a.1 a.2 * ladderTail r a x

private theorem triangle_le_B2 (u v x : Sites) : triangle u v x ≤ BCHSS.B2 pc u v x x := by
  rw [BCHSS.B2]
  apply le_add_right
  simp [triangle, BCHSS.B2Type, tau_root, mul_right_comm]

private theorem ladderTail_mass (r : ℕ) (a : Endpoints) :
    (∑' x, ladderTail r a x) ≤ criticalLadderMass false (List.replicate (r + 1) none) a := by
  induction r generalizing a with
  | zero =>
    rw [List.replicate_succ, criticalLadderMass_cons]
    simp only [ladderTail, List.replicate_zero, criticalLadderMass_nil, mul_one]
    calc
      _ = ∑' b : Endpoints, BCHSS.B1 pc a.1 a.2 b.1 b.2 * ∑' x, triangle b.1 b.2 x := by
        rw [ENNReal.tsum_comm]
        simp only [ENNReal.tsum_mul_left]
      _ ≤ ∑' b : Endpoints, BCHSS.B1 pc a.1 a.2 b.1 b.2 *
          ∑' c : Endpoints, BCHSS.B2 pc b.1 b.2 c.1 c.2 := by
        refine ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_
        exact (ENNReal.tsum_le_tsum fun x => triangle_le_B2 b.1 b.2 x).trans
          (ENNReal.tsum_comp_le_tsum_of_injective
            (f := fun x : Sites => (x, x)) (fun _ _ h => congrArg Prod.fst h)
            (fun c : Endpoints => BCHSS.B2 pc b.1 b.2 c.1 c.2))
      _ = ∑' b : Endpoints, ∑' c : Endpoints,
          BCHSS.B1 pc a.1 a.2 b.1 b.2 * BCHSS.B2 pc b.1 b.2 c.1 c.2 := by
        simp only [ENNReal.tsum_mul_left]
      _ = _ := by
        simp only [criticalLadderBlock_false_none_pair]
        exact ENNReal.tsum_comm
  | succ r ih =>
    rw [List.replicate_succ, criticalLadderMass_cons]
    simp only [ladderTail]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (ih b)

private theorem incomingTriangle_mass : (∑' a : Endpoints, triangle 0 a.1 a.2) ≤
    BCHSS.plainTriangle pc := by
  rw [ENNReal.tsum_prod', BCHSS.plainTriangle, triangleWithLastLeg]
  simpa [triangle, line, tau_even] using
    le_iSup (fun a : Sites => ∑' x : Sites, ∑' y : Sites,
      line x * line (y - x) * line (a - y)) (0 : Sites)

private theorem zerothDiagram_mass : (∑' x, diagramMajorant 0 x) ≤ BCHSS.plainTriangle pc := by
  calc
    _ = econv line line 0 := by simp [diagramMajorant, econv, line, tau_even]
    _ ≤ econv (econv line line) line 0 := econv_two_le_three pc 0
    _ = ∑' x : Sites, ∑' y : Sites, line x * line (y - x) * line (0 - y) :=
      (triangle_inner_eq pc (ENNReal.ofReal ∘ tau pc) 0).symm
    _ ≤ _ := le_iSup (fun a : Sites => ∑' x : Sites, ∑' y : Sites,
      line x * line (y - x) * line (a - y)) 0

/-- [PROVED] The positive diagram majorant has finite total mass. The estimate applies the
intact forward ladder bound after summing the final displacement and bounding the terminal
triangle by the corresponding diagonal terms of `B2`, as in BCHSS v1, (4.40)–(4.43). -/
theorem diagramMajorant_finite (hPlain : BCHSS.plainTriangle pc < ∞)
    (hSmall : 2 * classicalOpenTriangle pc (tau pc) * (1 + classicalBarTriangle (tau pc)) < 811 / 1000)
    (hLadders : ∀ a : Endpoints, ∀ r : ℕ,
      criticalLadderMass false (List.replicate r none) a ≤ ENNReal.ofReal
        ((2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))) ^ r)) :
    (∑' nx : ℕ × Sites, diagramMajorant nx.1 nx.2) < ∞ := by
  let q := 2 * classicalOpenTriangle pc (tau pc) * sSup (range (cpow (tau pc) 3))
  have hT := classicalOpenTriangle_nonneg
  have hT' : 0 ≤ sSup (range (cpow (tau pc) 3)) :=
    Real.sSup_nonneg (forall_mem_range.2 (cpow_nonneg_of_nonneg (tau_nonneg pc) 3))
  have hq₀ : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num) hT) hT'
  have hq : q < 1 := (mul_le_mul_of_nonneg_left Tprime_le_one_add_B
    (mul_nonneg (by norm_num) hT)).trans_lt (hSmall.trans (by norm_num))
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  apply ENNReal.add_lt_top.mpr
  refine ⟨zerothDiagram_mass.trans_lt hPlain, ?_⟩
  have hRow (r : ℕ) : (∑' x, diagramMajorant (r + 1) x) ≤
      BCHSS.plainTriangle pc * ENNReal.ofReal (q ^ (r + 1)) := by
    simp only [diagramMajorant]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' a : Endpoints, triangle 0 a.1 a.2 * ENNReal.ofReal (q ^ (r + 1)) :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl ((ladderTail_mass r a).trans (hLadders a _))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul' incomingTriangle_mass le_rfl
  refine (ENNReal.tsum_le_tsum hRow).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  apply ENNReal.mul_lt_top hPlain
  exact (((summable_geometric_of_lt_one hq₀ hq).mul_right q).congr
    (fun r => (pow_succ q r).symm)).tsum_ofReal_lt_top

end ClassicalLace

end MSF10
