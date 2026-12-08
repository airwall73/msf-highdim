import MSF10.Defs
import MSF.Highdim.ProofForestLower

/-! Positivity of the critical two-point function.

`tau p x = P(x` is in the open cluster of `0)`. Opening the bonds of a lattice path gives a cylinder of
positive measure, so `tau p x > 0` for every `x != 0` and every `0 < p`.

The lattice path itself is `spreadAdj_reachable` of the released package; the bond set is produced by
induction on the reachability proof, and its cylinder measure is read off from
`Measure.infinitePi_pi` and `unitInterval.volume_Iic`. -/

noncomputable section

namespace MSF10

open MeasureTheory Set
open MSF.Highdim
open WP2 (Site)
open scoped Classical ENNReal Topology

open private spreadAdj_reachable spreadLaw_probability from MSF.Highdim.ProofForestLower

attribute [local instance] spreadLaw_probability

set_option maxHeartbeats 400000

/-- [PROVED] A reachability proof yields a finite set of bonds whose being open forces the
reachability for the open subgraph. -/
theorem exists_open_bond_set {p : ℝ} {a b : Site dd}
    (h : Relation.ReflTransGen (spreadAdj (d := dd) 1) a b) :
    ∃ s : Finset (SpreadBond dd 1), ∀ (ω : SpreadWgt dd 1),
      (∀ bb ∈ s, (ω bb : ℝ) ≤ p) → Relation.ReflTransGen (spreadOpened ω p) a b := by
  induction h with
  | refl => exact ⟨∅, fun ω _ => Relation.ReflTransGen.refl⟩
  | @tail c d hac hcd ih =>
      obtain ⟨s, hs⟩ := ih
      refine ⟨insert ⟨s(c, d), hcd⟩ s, fun ω hω => ?_⟩
      refine Relation.ReflTransGen.tail (hs ω ?_) ?_
      · intro bb hbb
        exact hω bb (Finset.mem_insert_of_mem hbb)
      · have hbond : (ω ⟨s(c, d), hcd⟩ : ℝ) ≤ p :=
          hω ⟨s(c, d), hcd⟩ (Finset.mem_insert_self _ _)
        have hw : spreadWeight ω c d = (ω ⟨s(c, d), hcd⟩ : ℝ) := by
          simp only [spreadWeight]
          rw [dif_pos hcd]
        exact ⟨hcd, by rw [hw]; exact hbond⟩

/-- [PROVED] The cylinder measure of a finite set of bonds at level `p` is `p ^ #s`. -/
theorem cylinder_measure {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (s : Finset (SpreadBond dd 1)) :
    spreadLaw dd 1 {ω : SpreadWgt dd 1 | ∀ bb ∈ s, (ω bb : ℝ) ≤ p}
      = ∏ bb ∈ s, ENNReal.ofReal p := by
  set ps : unitInterval := ⟨p, hp.le, hp1⟩ with hps
  have hIic : {u : unitInterval | (u : ℝ) ≤ p} = Set.Iic ps := by
    ext u
    show (u : ℝ) ≤ p ↔ (u : ℝ) ≤ (ps : ℝ)
    rw [hps]
  have hset : {ω : SpreadWgt dd 1 | ∀ bb ∈ s, (ω bb : ℝ) ≤ p}
      = Set.pi (↑s : Set (SpreadBond dd 1)) (fun _ => {u : unitInterval | (u : ℝ) ≤ p}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe]
  rw [hset, spreadLaw,
    Measure.infinitePi_pi (μ := fun _ => (volume : Measure unitInterval))
      (mt := fun i _ => by rw [hIic]; exact measurableSet_Iic)]
  refine Finset.prod_congr rfl fun bb _ => ?_
  rw [hIic, unitInterval.volume_Iic]

/-- [PROVED] `tau p` is positive off the origin: opening the bonds of a lattice path gives a
cylinder of positive measure inside the cluster event. -/
theorem tau_pos {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {x : Site dd} (hx : x ≠ 0) :
    0 < tau p x := by
  have hreach : Relation.ReflTransGen (spreadAdj (d := dd) 1) (0 : Site dd) x :=
    spreadAdj_reachable le_rfl x
  obtain ⟨s, hs⟩ := exists_open_bond_set (p := p) hreach
  have hsub : {ω : SpreadWgt dd 1 | ∀ bb ∈ s, (ω bb : ℝ) ≤ p}
      ⊆ {ω : SpreadWgt dd 1 | x ∈ spreadCluster ω p (0 : Site dd)} := by
    intro ω hω
    exact hs ω hω
  have hcyl : spreadLaw dd 1 {ω : SpreadWgt dd 1 | ∀ bb ∈ s, (ω bb : ℝ) ≤ p}
      = ∏ bb ∈ s, ENNReal.ofReal p := cylinder_measure hp hp1 s
  have hfac : ∀ bb ∈ s, ENNReal.ofReal p ≠ 0 := fun bb _ => (ENNReal.ofReal_pos.mpr hp).ne'
  have hne0 : (∏ bb ∈ s, ENNReal.ofReal p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac
  have hpos : (0 : ℝ≥0∞) < ∏ bb ∈ s, ENNReal.ofReal p := pos_iff_ne_zero.mpr hne0
  have hple1 : ENNReal.ofReal p ≤ 1 := by
    calc ENNReal.ofReal p ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hp1
      _ = 1 := ENNReal.ofReal_one
  have hle : (∏ bb ∈ s, ENNReal.ofReal p)
      ≤ spreadLaw dd 1 {ω : SpreadWgt dd 1 | x ∈ spreadCluster ω p (0 : Site dd)} := by
    rw [← hcyl]
    exact measure_mono hsub
  have hne_top : (∏ bb ∈ s, ENNReal.ofReal p) ≠ ⊤ := by
    have hconst : (∏ bb ∈ s, ENNReal.ofReal p) = (ENNReal.ofReal p) ^ s.card :=
      Finset.prod_const (ENNReal.ofReal p)
    rw [hconst]
    exact ne_of_lt (lt_of_le_of_lt (pow_le_one₀ zero_le hple1) ENNReal.one_lt_top)
  have hpos' : (0 : ℝ≥0∞) < spreadLaw dd 1 {ω : SpreadWgt dd 1 | x ∈ spreadCluster ω p (0 : Site dd)} :=
    lt_of_lt_of_le hpos hle
  have hne : spreadLaw dd 1 {ω : SpreadWgt dd 1 | x ∈ spreadCluster ω p (0 : Site dd)} ≠ 0 :=
    ne_of_gt hpos'
  have hneT : spreadLaw dd 1 {ω : SpreadWgt dd 1 | x ∈ spreadCluster ω p (0 : Site dd)} ≠ ⊤ := by
    have hle1 : spreadLaw dd 1 {ω : SpreadWgt dd 1 | x ∈ spreadCluster ω p (0 : Site dd)} ≤ 1 := by
      rw [← measure_univ (μ := spreadLaw dd 1)]
      exact measure_mono (subset_univ _)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  have := ENNReal.toReal_pos hne hneT
  simpa only [tau, Measure.real] using this

end MSF10
