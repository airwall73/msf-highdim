module

public import Insertion.CutGate

@[expose] public section


/-! M14 (1556). Factor at the component of zero after deleting
the specified vertex. No independence is assumed for random sets. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

namespace Gate

def arrive (a : Point) (C : Cluster) : Event :=
  {w | near w a = C ∧ Conn (drop w 0 a ∩ touch C) 0 a}

def leave (a y : Point) (C : Cluster) : Event :=
  {w | Early (off w C) {a} a y}

variable (a y : Point) (C : Cluster)

theorem arrive_local : DeterminedBy (arrive a C) (touch C) := by
  have h (w : Config) : near w a = C ↔ near (w ∩ touch C) a = C := by
    rw [near,near,show off (w ∩ touch C) {a} = off w {a} ∩ touch C by
      ext; simp [off,and_right_comm]]
    exact ⟨fun h => (local_cluster h.subset).trans h,
      fun h => (local_cluster (closed_of_trace h.subset)).symm.trans h⟩
  have he (w : Config) : drop w 0 a ∩ touch C = drop (w ∩ touch C) 0 a := by
    ext; simp [drop,and_right_comm]
  rw [determinedBy_iff]
  intro w r hr
  unfold arrive
  simp only [Set.mem_ofPred_eq,h w,h r,he,hr]

theorem leave_local : DeterminedBy (leave a y C) (touch C)ᶜ := by
  rw [determinedBy_iff]
  intro w r h
  have he : off w C = off r C := h
  change Early (off w C) _ _ _ ↔ Early (off r C) _ _ _
  rw [he]

theorem arrive_meas : MeasurableSet (arrive a C) := by
  have h : Measurable (fun w => near w a) := measurable_set_iff.mpr fun i =>
    (conn_meas 0 i).comp (mask_meas (touch {a}))
  have he (w : Config) : drop w 0 a ∩ touch C = drop w 0 a \ (touch C)ᶜ := by
    ext; simp
  simp only [arrive,he]
  exact ((h.eq_const (C : Vert)).and ((conn_meas 0 a).comp
    ((mask_meas _).comp (mask_meas _)))).setOf

theorem leave_meas : MeasurableSet (leave a y C) :=
  ((early_meas {a} a y).comp (mask_meas (touch C))).setOf

theorem arrive_disjoint : Pairwise (fun C D => Disjoint (arrive a C) (arrive a D)) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ b c => h (Finset.coe_injective (b.1.symm.trans c.1))

theorem gate_law (hp : p < pc nnSteps) (ha : a ≠ 0) :
    (law p).real (stop {s(0,a)} {a} 0 y) ≤
      (law p).real (noBond a a) * (law p).real {w | Early w {a} a y} := by
  let f (C : Cluster) := arrive a C ∩ leave a y C
  let g : Event := {w | Early w {a} a y}
  have h₁ := disjoint_sum p (arrive_meas a) (arrive_disjoint a)
  have hd : Pairwise (fun C D => Disjoint (f C) (f D)) := fun _ _ h =>
    (arrive_disjoint a h).mono Set.inter_subset_left Set.inter_subset_left
  have h₂ := disjoint_sum p (f:=f) (fun C => (arrive_meas a C).inter (leave_meas a y C)) hd
  have he (C : Cluster) : (law p).real (f C) ≤ (law p).real (arrive a C) * (law p).real g := by
    have eq : (law p).real (f C) = (law p).real (arrive a C) * (law p).real (leave a y C) := by
      unfold law bondLaw f
      rw [bondPercolation_real_inter_of_disjoint _ _ disjoint_compl_right
        (arrive_local a C) (leave_local a y C) (arrive_meas a C) (leave_meas a y C)]
    rw [eq]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (fun w h => monotone h Set.sdiff_subset))
      measureReal_nonneg
  have hb : (⋃ C, arrive a C) ⊆ noBond a a :=
    Set.iUnion_subset fun _ _ h => extend Set.inter_subset_left h.2
  apply le_trans _ (mul_le_mul_of_nonneg_right (measureReal_mono hb) measureReal_nonneg)
  apply le_trans _ (hasSum_le he h₂ (h₁.mul_right ((law p).real g)))
  simp only [measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_finite hp 0] with w hw
  intro h
  have hc : (near w a).Finite := hw.subset fun _ b => extend Set.sdiff_subset b
  obtain ⟨hl,hr⟩ := separate ha h
  apply Set.mem_iUnion.mpr
  exact ⟨hc.toFinset,⟨hc.coe_toFinset.symm,by rw [hc.coe_toFinset]; exact hl⟩,
    by change Early (off w ↑hc.toFinset) _ _ _; rw [hc.coe_toFinset]; exact hr⟩

end Gate

end C710.NoBLE.Directed.Spatial.Cut
