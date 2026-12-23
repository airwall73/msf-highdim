module

public import C710.Proofs.Symbol
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section


/-! Continuous induction on a compact subcritical interval for Proposition 4.1. -/

namespace C710.Bootstrap

open Filter Set
open scoped ENNReal Topology

/-- E02, line 543. The supremum functions are continuous on compact subcritical
intervals. This analytic input is separated from the first-contact argument
because it requires the weighted estimates in E01. -/
structure SubcriticalContinuity : Prop where
  fourier : ∀ a p : unitInterval, a ≤ p → p < pc nnSteps → ContinuousOn F2 (Icc a p)
  diagrams : ∀ a p : unitInterval, a ≤ p → p < pc nnSteps →
    ∀ i, ContinuousOn (fun q => weights q i) (Icc a p)

theorem closed_box {a p : unitInterval} {g : ℝ} {c : Fin 6 → ℝ}
    (hc : ∀ i, 0 < c i) (hf : ContinuousOn F2 (Icc a p))
    (hw : ∀ i, ContinuousOn (fun q => weights q i) (Icc a p)) :
    IsClosed ({q | inBox q g c} ∩ Icc a p) := by
  have he : {q | inBox q g c} ∩ Icc a p =
      (Icc a p ∩ F2 ⁻¹' Iic g) ∩
        ⋂ i, (Icc a p ∩ (fun q => weights q i) ⁻¹' Iic (ENNReal.ofReal (c i))) := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, mem_iInter, inBox]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, fun i => ⟨h.2, (h.1.2 i).2⟩⟩,
      fun h => ⟨⟨h.1.2, fun i => ⟨(hc i).le, (h.2 i).2⟩⟩, h.1.1⟩⟩
  rw [he]
  exact (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).inter
    (isClosed_iInter fun i =>
      (hw i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)

/-- E03, lines 537–543. If the bounds improve at every endpoint reached inside
the box, continuity prevents a first exit anywhere in the closed interval. -/
theorem no_first_contact {a p : unitInterval} {g g' : ℝ} {c c' : Fin 6 → ℝ}
    (hf : ContinuousOn F2 (Icc a p))
    (hw : ∀ i, ContinuousOn (fun q => weights q i) (Icc a p))
    (hc : ∀ i, 0 < c i) (hf0 : F2 a < g) (hw0 : ∀ i, weights a i < ENNReal.ofReal (c i))
    (hg' : g' < g) (hc' : ∀ i, c' i < c i)
    (improve : ∀ t ∈ Icc a p, (∀ q ∈ Icc a t, inBox q g c) → inBox t g' c') :
    ∀ t ∈ Icc a p, inBox t g' c' := by
  have hstay : Icc a p ⊆ {q | inBox q g c} := by
    apply (closed_box (g := g) hc hf hw).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    · exact ⟨hf0.le, fun i => ⟨(hc i).le, (hw0 i).le⟩⟩
    intro t ht hprev
    have htp : t ∈ Icc a p := ⟨ht.1, ht.2.le⟩
    obtain ⟨hgf, hcw⟩ := improve t htp (fun _ h => hprev h)
    have hl : 𝓝[>] t ≤ 𝓝[Icc a p] t :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (mem_of_superset (Icc_mem_nhdsGT ht.2) (Icc_subset_Icc_left ht.1)))
    have hfe : ∀ᶠ q in 𝓝[>] t, F2 q < g :=
      ((hf t htp).tendsto.eventually (gt_mem_nhds (hgf.trans_lt hg'))).filter_mono hl
    have hwe : ∀ᶠ q in 𝓝[>] t, ∀ i, weights q i < ENNReal.ofReal (c i) := by
      apply eventually_all.mpr
      intro i
      have hlt := (hcw i).2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hc i)).mpr (hc' i))
      exact ((hw i t htp).tendsto.eventually (gt_mem_nhds hlt)).filter_mono hl
    exact (hfe.and hwe).mono fun q h => ⟨h.1.le, fun i => ⟨(hc i).le, (h.2 i).le⟩⟩
  intro t ht
  exact improve t ht fun q hq => hstay ⟨hq.1, hq.2.trans ht.2⟩

/-- EXIT, Proposition 4.1, lines 536–543. E02 suffices for the full statement,
including the Fourier conclusion on the punctured torus and b ≥ p_c. -/
theorem first_exit (hE02 : SubcriticalContinuity) : claim_firstExit := by
  intro a b g g' c c' _ _ _ hc hf0 hw0 hg' hc' himp p hap hpb hp
  have hh : inBox p g' c' := no_first_contact (hE02.fourier a p hap hp)
    (hE02.diagrams a p hap hp) hc hf0 hw0 hg' hc'
    (fun t ht => himp t ht.1 (le_trans (show (t : ℝ) ≤ (p : ℝ) from ht.2) hpb)
      (ht.2.trans_lt hp)) p ⟨hap, le_rfl⟩
  exact ⟨hh, fun _ hk hn => Symbol.fourier_of_F2 (hh.1.trans hg'.le) hk hn⟩

end C710.Bootstrap
