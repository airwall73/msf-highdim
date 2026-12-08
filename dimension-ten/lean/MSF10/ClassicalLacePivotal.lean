import MSF10.Continuation

/-! The positive terms and remainders for the classical percolation lace expansion. -/

noncomputable section

namespace MSF10.ClassicalLace

open MeasureTheory Set
open MSF.Highdim (spreadAdj spreadGraph spreadLaw spreadOpened SpreadBond SpreadWgt)
open WP2 (Site)
open scoped Classical ENNReal

open private BlancRenaudieHutchcroft.noCuttingBond BlancRenaudieHutchcroft.clusterOff
  BlancRenaudieHutchcroft.opened BlancRenaudieHutchcroft.via
  from MSF10.InputDefinitions
open private mapBond opened_pullLabels pullLabels pullLabels_preserving from MSF10.OdeBlock
open private signedEquiv signedEquiv_adj from MSF10.Continuation
open private spreadWeight_eq_label from MSF.Highdim.ProofForestLower

private abbrev Sites := Site dd
private abbrev Bonds := BlancRenaudieHutchcroft.Oriented (spreadGraph dd 1)

private def viaVertices (A : Set Sites) : BlancRenaudieHutchcroft.ViaSet (spreadGraph dd 1) :=
  (A, ∅)

private def noCuttingProbability (p : unitInterval) (A : Set Sites) (a b : Sites) : ℝ≥0∞ :=
  spreadLaw dd 1 {ω | BlancRenaudieHutchcroft.noCuttingBond (fun _ => p) ω (viaVertices A) a b}

/-- [PROPOSITION] A step of the positive pivotal recursion of BCHSS v1, (3.33)–(3.34),
and Hara v3, (A.4)–(A.5). The indicator imposes the connection through `A` to the tail
with no earlier pivotal reached through `A`. The next stage uses a fresh label law and
the cluster of `x` with the selected bond deleted. -/
private def pivotalStep (p : unitInterval) (F : Set Sites → Sites → Sites → ℝ≥0∞)
    (A : Set Sites) (x y : Sites) : ℝ≥0∞ :=
  let P : BlancRenaudieHutchcroft.Edges (spreadGraph dd 1) → unitInterval := fun _ => p
  ∑' e : Bonds, ENNReal.ofReal (p : ℝ) *
    ∫⁻ ω, (if BlancRenaudieHutchcroft.noCuttingBond P ω (viaVertices A) x e.val.1 then
      F (BlancRenaudieHutchcroft.clusterOff P ω e x) e.val.2 y else 0) ∂spreadLaw dd 1

/-- [PROPOSITION] The nonnegative classical order-`n` coefficient from the origin. At
order zero the diagonal term belongs to the identity kernel by BCHSS v1, (3.13).
At higher orders the terminal event is the same no-cutting-bond event as in the recursion. -/
def pivotalCoefficient (p : unitInterval) : ℕ → Sites → ℝ≥0∞
  | 0 => fun x => if x = 0 then 0 else noCuttingProbability p univ 0 x
  | n + 1 => fun x => (pivotalStep p)^[n + 1] (noCuttingProbability p) univ 0 x

/-- [PROPOSITION] The positive remainder after order `m` in BCHSS v1, (3.34).
The terminal event is connection through the last deleted-bond cluster. -/
def pivotalRemainder (p : unitInterval) (m : ℕ) (x : Sites) : ℝ≥0∞ :=
  (pivotalStep p)^[m + 1]
    (fun A => BlancRenaudieHutchcroft.onlyVia (fun _ => p) (viaVertices A)) univ 0 x

/-- [PROPOSITION] The candidate signed coefficient, in the convention of Hara v3, (1.22).
The coefficient estimates are needed to justify the real sum. -/
def coefficient (p : unitInterval) (x : Sites) : ℝ :=
  ∑' n, (-1 : ℝ) ^ n * (pivotalCoefficient p n x).toReal

section Relabelling

variable (e : Sites ≃ Sites) (he : ∀ a b, spreadAdj 1 (e a) (e b) ↔ spreadAdj 1 a b)

private def bondEquiv : SpreadBond dd 1 ≃ SpreadBond dd 1 where
  toFun := mapBond e he
  invFun := mapBond e.symm (fun a b => by simpa using (he (e.symm a) (e.symm b)).symm)
  left_inv i := by
    apply Subtype.ext
    change Sym2.map e.symm (Sym2.map e i.val) = i.val
    simp [Sym2.map_map, Sym2.map_id']
  right_inv i := by
    apply Subtype.ext
    change Sym2.map e (Sym2.map e.symm i.val) = i.val
    simp [Sym2.map_map, Sym2.map_id']

private def orientedEquiv : Bonds ≃ Bonds where
  toFun b := ⟨(e b.val.1, e b.val.2), (he _ _).mpr b.property⟩
  invFun b := ⟨(e.symm b.val.1, e.symm b.val.2), (he _ _).mp (by
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact b.property)⟩
  left_inv _ := Subtype.ext (Prod.ext (e.left_inv _) (e.left_inv _))
  right_inv _ := Subtype.ext (Prod.ext (e.right_inv _) (e.right_inv _))

private def labelEquiv : SpreadWgt dd 1 ≃ᵐ SpreadWgt dd 1 :=
  (MeasurableEquiv.piCongrLeft (fun _ => unitInterval) (bondEquiv e he)).symm

private theorem reachable_relabel {R S : Sites → Sites → Prop}
    (h : ∀ a b, R a b ↔ S (e a) (e b)) (a b : Sites) :
    Relation.ReflTransGen R a b ↔ Relation.ReflTransGen S (e a) (e b) := by
  refine ⟨Relation.ReflTransGen.lift e (fun x y => (h x y).mp) a b, fun hs => ?_⟩
  have hr (x y : Sites) (hxy : S x y) : R (e.symm x) (e.symm y) :=
    (h _ _).mpr (by simpa using hxy)
  simpa only [Function.onFun, e.symm_apply_apply] using Relation.ReflTransGen.lift e.symm hr _ _ hs

private theorem opened_eq (p : unitInterval) (ω : SpreadWgt dd 1) (a b : Sites) :
    BlancRenaudieHutchcroft.opened (fun _ => p) ω a b ↔ spreadOpened ω (p : ℝ) a b := by
  constructor
  · rintro ⟨hab, hp⟩
    exact ⟨hab, by rwa [spreadWeight_eq_label ω hab]⟩
  · rintro ⟨hab, hp⟩
    exact ⟨hab, by rwa [spreadWeight_eq_label ω hab] at hp⟩

private theorem opened_relabel (p : unitInterval) (ω : SpreadWgt dd 1) (a b : Sites) :
    BlancRenaudieHutchcroft.opened (fun _ => p) (pullLabels e he ω) a b ↔
      BlancRenaudieHutchcroft.opened (fun _ => p) ω (e a) (e b) := by
  simp only [opened_eq, opened_pullLabels e he]

private theorem cluster_relabel (p : unitInterval) (ω : SpreadWgt dd 1) (b : Bonds) (x : Sites) :
    BlancRenaudieHutchcroft.clusterOff (fun _ => p) (pullLabels e he ω) b x =
      e ⁻¹' BlancRenaudieHutchcroft.clusterOff (fun _ => p) ω (orientedEquiv e he b) (e x) := by
  ext y
  refine reachable_relabel e (fun a c => and_congr (opened_relabel e he p ω a c) ?_) x y
  change s(a, c) ≠ s(b.val.1, b.val.2) ↔ s(e a, e c) ≠ s(e b.val.1, e b.val.2)
  exact not_congr ((Sym2.map.injective e.injective).eq_iff.symm)

private theorem via_relabel (p : unitInterval) (ω : SpreadWgt dd 1) (A : Set Sites) (x y : Sites) :
    BlancRenaudieHutchcroft.via (fun _ => p) (pullLabels e he ω) (viaVertices (e ⁻¹' A)) x y ↔
      BlancRenaudieHutchcroft.via (fun _ => p) ω (viaVertices A) (e x) (e y) := by
  have hConn := reachable_relabel e (opened_relabel e he p ω) x y
  have hAvoid := reachable_relabel e
    (R := fun a b => BlancRenaudieHutchcroft.opened (fun _ => p) (pullLabels e he ω) a b ∧ e a ∉ A ∧ e b ∉ A)
    (S := fun a b => BlancRenaudieHutchcroft.opened (fun _ => p) ω a b ∧ a ∉ A ∧ b ∉ A)
    (fun a b => and_congr (opened_relabel e he p ω a b) Iff.rfl) x y
  simpa [BlancRenaudieHutchcroft.via, viaVertices] using
    and_congr hConn (not_congr (and_congr (Iff.rfl : e x ∉ A ↔ e x ∉ A)
      (and_congr (Iff.rfl : e y ∉ A ↔ e y ∉ A) hAvoid)))

private theorem noCutting_relabel (p : unitInterval) (ω : SpreadWgt dd 1) (A : Set Sites) (x y : Sites) :
    BlancRenaudieHutchcroft.noCuttingBond (fun _ => p) (pullLabels e he ω) (viaVertices (e ⁻¹' A)) x y ↔
      BlancRenaudieHutchcroft.noCuttingBond (fun _ => p) ω (viaVertices A) (e x) (e y) := by
  refine and_congr (via_relabel e he p ω A x y) (not_congr ((orientedEquiv e he).exists_congr fun b => ?_))
  simp only [opened_relabel e he, cluster_relabel e he, mem_preimage, via_relabel e he]
  rfl

include he

private theorem noCuttingProbability_relabel (p : unitInterval) (A : Set Sites) (x y : Sites) :
    noCuttingProbability p (e ⁻¹' A) x y = noCuttingProbability p A (e x) (e y) := by
  have hPre : (labelEquiv e he) ⁻¹' {ω | BlancRenaudieHutchcroft.noCuttingBond (fun _ => p)
      ω (viaVertices (e ⁻¹' A)) x y} =
      {ω | BlancRenaudieHutchcroft.noCuttingBond (fun _ => p) ω (viaVertices A) (e x) (e y)} :=
    Set.ext fun ω => noCutting_relabel e he p ω A x y
  have hMap : (spreadLaw dd 1).map (labelEquiv e he) = spreadLaw dd 1 :=
    (pullLabels_preserving e he).map_eq
  unfold noCuttingProbability
  rw [← hPre, ← (labelEquiv e he).map_apply, hMap]

private theorem pivotalStep_relabel (p : unitInterval) {F : Set Sites → Sites → Sites → ℝ≥0∞}
    (hF : ∀ A x y, F (e ⁻¹' A) x y = F A (e x) (e y)) (A : Set Sites) (x y : Sites) :
    pivotalStep p F (e ⁻¹' A) x y = pivotalStep p F A (e x) (e y) := by
  let w (S : Set Sites) (a c : Sites) (b : Bonds) (ω : SpreadWgt dd 1) : ℝ≥0∞ :=
    if BlancRenaudieHutchcroft.noCuttingBond (fun _ => p) ω (viaVertices S) a b.val.1 then
      F (BlancRenaudieHutchcroft.clusterOff (fun _ => p) ω b a) b.val.2 c else 0
  let term (b : Bonds) : ℝ≥0∞ := ENNReal.ofReal (p : ℝ) * ∫⁻ ω, w A (e x) (e y) b ω ∂spreadLaw dd 1
  change (∑' b : Bonds, ENNReal.ofReal (p : ℝ) * ∫⁻ ω, w (e ⁻¹' A) x y b ω ∂spreadLaw dd 1) = ∑' b, term b
  rw [← (orientedEquiv e he).tsum_eq term]
  refine tsum_congr fun b => congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (p : ℝ) * z) ?_
  rw [← (pullLabels_preserving e he).lintegral_comp_emb (labelEquiv e he).measurableEmbedding
    (w (e ⁻¹' A) x y b)]
  apply lintegral_congr
  intro ω
  simp only [w, noCutting_relabel e he, cluster_relabel e he, hF, orientedEquiv]
  rfl

private theorem iterate_relabel (p : unitInterval) (n : ℕ) (A : Set Sites) (x y : Sites) :
    (pivotalStep p)^[n] (noCuttingProbability p) (e ⁻¹' A) x y =
      (pivotalStep p)^[n] (noCuttingProbability p) A (e x) (e y) := by
  induction n generalizing A x y with
  | zero => exact noCuttingProbability_relabel e he p A x y
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact pivotalStep_relabel e he p ih A x y

end Relabelling

/-- [PROVED] The positive pivotal coefficients are invariant under signed coordinate
permutations. Relabelling the sites relabels the deleted bonds and preserves the product law
in every factor of the recursion. -/
theorem pivotalCoefficient_symmetric (p : unitInterval) (n : ℕ) (x : Sites)
    (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) :
    pivotalCoefficient p n (signedPermutation x σ sign) = pivotalCoefficient p n x := by
  let e := signedEquiv σ sign
  have he := signedEquiv_adj σ sign
  have hOrigin : e.toEquiv 0 = 0 := e.map_zero
  change pivotalCoefficient p n (e.toEquiv x) = pivotalCoefficient p n x
  have hzero : e.toEquiv x = 0 ↔ x = 0 :=
    ⟨fun h => e.injective (h.trans e.map_zero.symm), fun h => h ▸ e.map_zero⟩
  cases n with
  | zero =>
    simp only [pivotalCoefficient, hzero]
    congr 1
    simpa only [preimage_univ, hOrigin] using
      (noCuttingProbability_relabel e.toEquiv he p univ 0 x).symm
  | succ n =>
    simpa only [pivotalCoefficient, preimage_univ, hOrigin] using
      (iterate_relabel e.toEquiv he p (n + 1) univ 0 x).symm

/-- [PROVED] The alternating coefficient inherits signed permutation invariance termwise. -/
theorem coefficient_symmetric (p : unitInterval) (x : Sites)
    (σ : Equiv.Perm (Fin dd)) (sign : Fin dd → Bool) :
    coefficient p (signedPermutation x σ sign) = coefficient p x := by
  unfold coefficient
  exact tsum_congr fun n => by rw [pivotalCoefficient_symmetric]

end MSF10.ClassicalLace
