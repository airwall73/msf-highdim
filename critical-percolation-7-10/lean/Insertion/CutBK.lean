module

public import Insertion.CutWitnessLaw

@[expose] public section


/-! C01–C04 and M13–M17 (1159–1172, 1556–1575). BK for arbitrary
families of finite witnesses at the parameters used by the six boxes.
This also covers deleted bonds and disjoint products of more than
two connections by iteration. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}


namespace Witness

theorem step {a b c d r : ℝ} (ha : a ≤ c) (hb : b ≤ d) :
    (1-2*r)*(a*b) + r*(c*b+a*d) ≤
      ((1-r)*a+r*c)*((1-r)*b+r*d) := by
  linarith only [mul_nonneg (sq_nonneg r) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]

theorem finite_bk (hp : (p:ℝ) ≤ 1/2) (S : Finset Bond) (F G : Family) :
    (law p).real (seen S (join F G)) ≤ (law p).real (seen S F) * (law p).real (seen S G) := by
  induction S using Finset.induction_on generalizing F G with
  | empty =>
    by_cases h : ∅ ∈ F ∧ ∅ ∈ G
    · have hx (f : Family) (hf : ∅ ∈ f) : seen ↑(∅ : Finset Bond) f = Set.univ :=
        Set.eq_univ_of_forall fun _ => ⟨∅,hf,by simp⟩
      rw [hx F h.1,hx G h.2,probReal_univ,one_mul]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hz : seen ↑(∅ : Finset Bond) (join F G) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro w ⟨s,⟨a,ha,b,hb,hd,rfl⟩,hc⟩
      have he : a ∪ b = ∅ := by simpa using hc
      simp only [union_eq_empty] at he
      exact h ⟨he.1 ▸ ha,he.2 ▸ hb⟩
    rw [hz,measureReal_empty]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg
  | @insert e S h ih =>
    have hr : 0 ≤ 1-2*prob p e := by linarith [prob_le p e]
    have hr' : 0 ≤ prob p e := measureReal_nonneg
    apply (joined p h F G).trans
    rw [recurrence _ h,recurrence _ h]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih F G) hr)
      (mul_le_mul_of_nonneg_left (add_le_add (ih (use e F) G) (ih F (use e G))) hr')).trans
        (step (measureReal_mono (mono _ (old _ _))) (measureReal_mono (mono _ (old _ _))))

def occurs (F : Family) := seen Set.univ F

theorem exhaust (F : Family) :
    occurs F = ⋃ S : Finset Bond, seen S F := by
  ext w
  rw [Set.mem_iUnion]
  exact ⟨fun ⟨a,ha,hb⟩ => ⟨a,a,ha,fun t ht => ⟨(hb ht).1,ht⟩⟩,
    fun ⟨_,a,ha,hb⟩ => ⟨a,ha,fun t ht => ⟨(hb ht).1,Set.mem_univ _⟩⟩⟩

theorem measurable (F : Family) : MeasurableSet (occurs F) := by
  rw [exhaust]
  exact MeasurableSet.iUnion fun S => (local_seen S _).measurableSet_of_finset

theorem bk (hp : (p:ℝ) ≤ 1/2) (F G : Family) :
    (law p).real (occurs (join F G)) ≤ (law p).real (occurs F) * (law p).real (occurs G) := by
  have hm : Monotone (fun S : Finset Bond => seen S (join F G)) := by
    rintro S T h w ⟨a,ha,hb⟩
    exact ⟨a,ha,fun t ht => ⟨(hb ht).1,h (hb ht).2⟩⟩
  have hs (S : Finset Bond) (f : Family) : seen S f ⊆ occurs f := by
    rw [exhaust]
    exact Set.subset_iUnion (fun T : Finset Bond => seen T f) S
  rw [measureReal_def,← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg measureReal_nonneg measureReal_nonneg),ENNReal.ofReal_toReal (measure_ne_top _ _),
    exhaust (join F G),hm.measure_iUnion]
  refine iSup_le fun S => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (law p) (seen S (join F G)))]
  apply ENNReal.ofReal_le_ofReal
  exact (finite_bk hp S F G).trans (mul_le_mul (measureReal_mono (hs S F))
    (measureReal_mono (hs S G)) measureReal_nonneg measureReal_nonneg)

end Witness

end C710.NoBLE.Directed.Spatial.Cut
