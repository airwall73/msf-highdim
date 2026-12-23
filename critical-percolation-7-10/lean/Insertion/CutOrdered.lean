module

public import Insertion.CutHalf

@[expose] public section


/-! M13 and C21 (1159–1173, 1556). Assign the first bond of a
simple connection to its direction. The whole remaining path stays
off the source. Retain repulsion between the two arms. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness
open ProbabilityTheory

def arm (x : Point) (i : Dir) : Family :=
  {a | s(0,next i 0) ∈ a ∧ Conn (off ↑a {0}) (next i 0) x}

def ordered (x : Point) (i : Dir) := occurs (join (arm x i) (⋃ j, arm x j))

theorem choose {x : Point} (hx : x ≠ 0) {a : Finset Bond}
    (ha : (a : Config) ⊆ (graph nnSteps).edgeSet) (h : Conn ↑a 0 x) :
    a ∈ ⋃ i, arm x i := by
  have hh : ∀ y, Conn ↑a 0 y → y = 0 ∨ a ∈ ⋃ i, arm y i := by
    intro y hy
    refine follow (P:=fun z => z = 0 ∨ a ∈ ⋃ i, arm z i) hy (.inl rfl) ?_
    intro u v hu e
    by_cases hv : v = 0
    · exact .inl hv
    right
    by_cases h₀ : u = 0
    · subst u
      obtain ⟨i,hi⟩ := choose_dir (ha e)
      exact Set.mem_iUnion.mpr ⟨i,by unfold arm; rw [hi]; exact ⟨e,.rfl⟩⟩
    obtain ⟨i,he,hc⟩ := Set.mem_iUnion.mp (hu.resolve_left h₀)
    exact Set.mem_iUnion.mpr ⟨i,he,hc.trans (link
      ⟨e,by simp [touch_one,Sym2.mem_iff,Ne.symm h₀,Ne.symm hv]⟩)⟩
  exact (hh _ h).resolve_left hx

theorem halve (p : unitInterval) {x : Point} (hx : x ≠ 0) :
    2*(law p).real (doubleEvent x) ≤ ∑ i, (law p).real (ordered x i) := by
  have hd : (law p).real (doubleEvent x) ≤
      (law p).real (occurs (join (⋃ i,arm x i) (⋃ i,arm x i))) := by
    simp only [measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have hs : ∀ᵐ w ∂law p, w ⊆ (graph nnSteps).edgeSet := setBernoulli_ae_subset
    filter_upwards [hs] with w hw
    rintro ⟨a,b,h,ha,hb,hu,hv⟩
    exact joined_mem.mpr ⟨a,choose hx (ha.trans hw) hu,b,choose hx (hb.trans hw) hv,h,ha,hb⟩
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans
    (twice _ (fun i => s(0,next i 0)) (arm x) (fun _ _ h => h.1))

theorem weighted (p : unitInterval) {S : Finset Point} (h : 0 ∉ S)
    (f : Point → ℝ) (hf : ∀ x, 0 ≤ f x) :
    2*(∑ x ∈ S, (law p).real (doubleEvent x)*f x) ≤
      ∑ i, ∑ x ∈ S, (law p).real (ordered x i)*f x := by
  rw [mul_sum,sum_comm (s:=univ)]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (halve p (fun he => h (he ▸ hx))) (hf _)

end Witness

end C710.NoBLE.Directed.Spatial.Cut
