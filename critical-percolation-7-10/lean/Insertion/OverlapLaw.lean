module

public import Insertion.CutClose
public import Insertion.InitialTable

@[expose] public section


/-! M13–M16, lines 1556–1569. Small open polygons with a prescribed
set of external vertices outside the initial cluster. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

structure Window (p : unitInterval) : Prop where
  lo : 5275/100000 ≤ (p : ℝ)
  hi : (p : ℝ) ≤ 5315/100000
  small : ∀ x y : Point, x ≠ y → (law p).real (connection x y) ≤ 7/100

theorem sq_lower {x : Point} (hx : x ≠ 0) : 1 ≤ euclidean x ^ 2 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  rw [euclidean,Real.sq_sqrt (by positivity)]
  apply le_trans _ (single_le_sum (f:=fun j => (x j:ℝ)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have h : (1:ℤ) ≤ (x i)^2 := by nlinarith [sq_pos_of_ne_zero hi]
  exact_mod_cast h

theorem window_of_weight (h₁ : 5275/100000 ≤ (p : ℝ)) (h₂ : (p : ℝ) ≤ 5315/100000)
    (hw : weights p 1 ≤ ENNReal.ofReal (7/100)) : Window p := by
  refine ⟨h₁,h₂,fun x y h => ?_⟩
  rw [show law p = bondLaw nnSteps p by rfl,translate nn]
  have hn := sub_ne_zero.mpr h.symm
  have he : W p 0 0 (y-x) ≤ ENNReal.ofReal (7/100) :=
    (le_iSup₂ (f:=fun t (_ : t ≠ 0) => W p 0 0 t) (y-x) hn).trans hw
  simp only [W,show ∀ f : PositiveKernel 10, convPow f 0 = Spread.atom 10 from fun _ => rfl,
    Spread.conv_atom_right,positiveTau,← ENNReal.ofReal_mul (sq_nonneg _)] at he
  exact (le_mul_of_one_le_left (show 0 ≤ tau nnSteps p (y-x) from measureReal_nonneg)
    (sq_lower hn)).trans ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp he)

theorem start_window : Window StartingPoint.start := by
  apply window_of_weight (by norm_num [StartingPoint.start,pTwo]) (by norm_num [StartingPoint.start,pTwo])
  exact (Continuation.checked_shells.columns.weights_le 1).trans
    (ENNReal.ofReal_le_ofReal (by norm_num [Continuation.initial]))

theorem row_window {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    Window p := by
  apply window_of_weight
  · apply le_trans _ (show (Continuation.left i:ℝ) ≤ p from h.1)
    fin_cases i <;> norm_num [Continuation.left,Numeric.endpoint,pTwo,width]
  · apply h.2.1.trans
    fin_cases i <;> norm_num [Continuation.right,Numeric.endpoint,pTwo,width]
  exact ((s p ⟨h.1,le_rfl⟩).2 1).2.trans
    (ENNReal.ofReal_le_ofReal (by fin_cases i <;> norm_num [Continuation.limits]))

def opened (K : Finset Bond) : Event := {w | (K : Config) ⊆ w}

theorem local_open (K : Finset Bond) : DeterminedBy (opened K) (K : Config) := by
  rw [determinedBy_iff]
  intro w r h
  have H (b) (hb : b ∈ K) : b ∈ w ↔ b ∈ r := by simpa [hb] using Set.ext_iff.mp h b
  exact ⟨fun hw b hb => (H b hb).mp (hw hb),fun hr b hb => (H b hb).mpr (hr hb)⟩

theorem open_prob {K : Finset Bond} (hK : (K : Config) ⊆ (graph nnSteps).edgeSet) (p : unitInterval) :
    (law p).real (opened K) = (p:ℝ)^K.card :=
  bondPercolation_real_setOf_subset _ _ _ hK

theorem external (h : Window p) {K : Finset Bond} (hK : (K : Config) ⊆ (graph nnSteps).edgeSet)
    {S T : Finset Point} (hs : 0 ∈ S)
    (hk : ∀ b ∈ K, ∀ x ∈ b, x ∈ S) (hd : Disjoint S T) (hc : S.card*T.card ≤ 4)
    {E : Event} (he : ∀ w ∈ opened K, (∀ t ∈ T, ¬Conn w 0 t) → w ∈ E) :
    (p:ℝ)^K.card * (72/100) ≤ (law p).real E := by
  let F := fun q : Point × Point => {w : Config | Conn (w \ (K:Config)) q.1 q.2}
  have hm (q) : MeasurableSet (F q) := ((conn_meas _ _).comp (mask_meas _)).setOf
  have hh (q) (hq : q ∈ S ×ˢ T) : (law p).real (opened K ∩ F q) ≤ (p:ℝ)^K.card * (7/100) := by
    have hl : DeterminedBy (F q) (K:Config)ᶜ := by
      rw [determinedBy_iff]
      intro w r H
      change Conn (w ∩ (K:Config)ᶜ) _ _ ↔ Conn (r ∩ (K:Config)ᶜ) _ _
      rw [H]
    rw [show law p = bondLaw nnSteps p from rfl, bondLaw,
      bondPercolation_real_inter_of_disjoint _ _ disjoint_compl_right (local_open K) hl
        (local_open K).measurableSet_of_finset (hm q),
      show bondPercolation (graph nnSteps) p = law p from rfl, open_prob hK]
    obtain ⟨ha,hb⟩ := mem_product.mp hq
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg p.property.1 _)
    exact (measureReal_mono (show F q ⊆ connection q.1 q.2 from fun _ b =>
      extend Set.sdiff_subset b)).trans (h.small _ _ (by rintro heq; exact disjoint_left.mp hd (heq ▸ ha) hb))
  have hsub : opened K ⊆ E ∪ ⋃ q ∈ S ×ˢ T, opened K ∩ F q := by
    intro w hw
    by_cases hh' : ∀ t ∈ T, ¬Conn w 0 t
    · exact Or.inl (he w hw hh')
    push Not at hh'
    obtain ⟨t,ht,ha⟩ := hh'
    obtain ⟨s,hs',hb⟩ : ∃ s ∈ S, Conn (w \ (K:Config)) s t := by
      refine follow (P:=fun y => ∃ s ∈ S, Conn (w \ (K:Config)) s y) ha ⟨0,hs,.rfl⟩ ?_
      rintro x y ⟨s,h₁,h₂⟩ e
      by_cases hy : s(x,y) ∈ K
      · exact ⟨y,hk _ hy _ (by simp),.rfl⟩
      exact ⟨s,h₁,h₂.trans (link ⟨e,hy⟩)⟩
    exact Or.inr (Set.mem_biUnion (mem_product.mpr ⟨hs',ht⟩ : (s,t) ∈ S ×ˢ T) ⟨hw,hb⟩)
  have hc' : ((S ×ˢ T).card:ℝ) ≤ 4 := by rw [card_product]; exact_mod_cast hc
  have hx := (measureReal_mono (μ:=law p) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum hh))))
  rw [open_prob hK,sum_const,nsmul_eq_mul] at hx
  linarith only [hx,mul_le_mul_of_nonneg_right hc' (pow_nonneg p.property.1 K.card)]

end C710.NoBLE.Directed.Spatial.Cut
