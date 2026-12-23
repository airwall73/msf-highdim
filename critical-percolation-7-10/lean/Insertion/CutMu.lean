module

public import Insertion.CutSingle

@[expose] public section


/-! N29, lines 543 and 749. The root mass equals the manuscript's vacancy normalization. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval}

abbrev axis0 : Point := Pi.single 0 1

theorem next_mem (i : Dir) : next i 0 ∈ nnSteps := by
  simpa [next] using nn.symmetric _ (edge_mem i)

theorem tau_edge (p : unitInterval) (i : Dir) :
    tau nnSteps p (next i 0) = tau nnSteps p axis0 := by
  let σ := Equiv.swap i.2 0
  let ε := fun _ : Fin 10 => !i.1
  have ha : move σ ε axis0 = next i 0 := by
    change signedPerm σ ε axis0 = _
    ext j
    have he : σ j = 0 ↔ j = i.2 := by
      rw [← σ.injective.eq_iff (a:=j) (b:=i.2),show σ i.2 = 0 from Equiv.swap_apply_left _ _]
    cases b : i.1 <;> simp [signedPerm,axis0,ε,he,b,next,edge,Pi.single_apply]
    split <;> simp
  rw [← ha]
  exact congrFun (tau_move nn p σ ε) axis0

theorem vacancy (p : unitInterval) :
    (law p).real firstBondVacant = 1 - (p:ℝ) := by
  have he : s(0,axis0) ∈ (graph nnSteps).edgeSet := by
    have ht := neighbor (true,0) 0
    rw [show next (true,0) 0 = axis0 by ext j; simp [next,axis0,edge,Pi.single_apply]; split <;> simp] at ht
    exact ht
  change (bondLaw nnSteps p).real {w | s(0,axis0) ∈ w}ᶜ = _
  rw [measureReal_compl (measurableSet_mem _),probReal_univ,bondLaw,bondPercolation_cylinder _ _ he]

theorem mu_formula (p : unitInterval) :
    mu p = (p:ℝ) * ((1 - tau nnSteps p axis0) / (1 - (p:ℝ))) := by
  have he : firstBondVacant ∩ (connection 0 axis0)ᶜ = (connection 0 axis0)ᶜ :=
    Set.inter_eq_self_of_subset_right fun _ hn h => hn (link h)
  change (p:ℝ) * ((law p).real (firstBondVacant ∩ (connection 0 axis0)ᶜ) /
    (law p).real firstBondVacant) = _
  rw [he,measureReal_compl (measurableSet_connection _ _),probReal_univ,vacancy]
  rfl

theorem zero_sum (hp : p < pc nnSteps) (i : Dir) : HasSum (zeroCut p i) (mu p) := by
  have hs := single_sum hp i (next i 0)
  have he (C : Cluster) : far ∅ C (next i 0) (next i 0) = Set.univ :=
    Set.eq_univ_of_forall fun _ => Reachable.rfl
  simp only [he,probReal_univ,mul_one,tau_edge] at hs
  have h := raw_mass hp i
  have heq := h.unique hs
  rw [mu_formula]
  convert h using 1
  have ht : (p:ℝ) < 1 := lt_of_lt_of_le hp (pc nnSteps).property.2
  congr 1
  rw [div_eq_iff (sub_pos.mpr ht).ne']
  linarith

theorem tau_lt (hp : p < pc nnSteps) : tau nnSteps p axis0 < 1 := by
  let F := univ.image fun i : Dir => s((0:Point),next i 0)
  have ht : (p:ℝ) < 1 := lt_of_lt_of_le hp (pc nnSteps).property.2
  have h : 0 < (law p).real {w | ∀ e ∈ F, e ∉ w} :=
    (pow_pos (sub_pos.mpr ht) F.card).trans_le
      (le_bondPercolation_real_forall_notMem (graph nnSteps) p F)
  have hm : (law p).real {w | ∀ e ∈ F, e ∉ w} ≤ (law p).real (connection 0 axis0)ᶜ := by
    simp only [measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_edges p] with w hw
    intro hF
    change ¬Conn w 0 axis0
    intro a
    have hz : axis0 = 0 := by
      refine follow (P:=fun i => i = 0) a rfl ?_
      rintro _ j rfl e
      obtain ⟨i,rfl⟩ := choose_dir (hw e)
      exact (hF _ (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩) e).elim
    have hz0 := congrFun hz 0
    simp [axis0] at hz0
  rw [measureReal_compl (measurableSet_connection _ _),probReal_univ] at hm
  exact sub_pos.mp (h.trans_le hm)

theorem mu_positive (hp : p < pc nnSteps) (h : 0 < (p:ℝ)) : 0 < mu p := by
  rw [mu_formula]
  exact mul_pos h (div_pos (sub_pos.mpr (tau_lt hp))
    (sub_pos.mpr (lt_of_lt_of_le hp (pc nnSteps).property.2)))

end Cut

end C710.NoBLE.Directed.Spatial
