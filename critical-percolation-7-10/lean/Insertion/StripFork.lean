module

public import Insertion.StripCrossing

@[expose] public section


/-! M14–M17, 1159–1173 and 1558–1575. A four-connection upper
bound for each mark. The infinite sum is over the split vertex. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical ENNReal

def restricted (p : unitInterval) (B : Config) (x y : Point) :=
  (law p).real {w | Conn (w \ B) x y}

theorem res_nn (p : unitInterval) (B : Config) (x y : Point) : 0 ≤ restricted p B x y :=
  measureReal_nonneg

theorem res_tau (p : unitInterval) (B : Config) (x y : Point) :
    restricted p B x y ≤ (law p).real (connection x y) :=
  measureReal_mono fun _ h => extend Set.sdiff_subset h

theorem res_unit (p : unitInterval) (B : Config) (x y : Point) : restricted p B x y ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem reach_le (p : unitInterval) (B : Config) (x y : Point) :
    hit p (reach B x y) ≤ restricted p B x y := by
  refine measureReal_mono ?_
  rintro w ⟨F,⟨hf,hh⟩,ht⟩
  exact extend (fun _ h => ⟨(ht h).1,hf h⟩) hh

def forkTerm (p : unitInterval) (q : Node) (y a v : Point) :=
  let r := restricted p q.block
  if y ∉ q.via ∧ v ∉ q.via ∧ v ≠ y then
    r q.origin v * (r v a * r a y * r v y)
  else 0

theorem fork_le (hb : (p:ℝ) ≤ 1/2) (q : Node) (y a v : Point) :
    (law p).real (markedEvent q y a v) ≤ forkTerm p q y a v := by
  simp only [markedEvent,forkTerm]
  split
  · have hh := reach_le p q.block
    apply (bk hb _ _).trans
    refine mul_le_mul (hh _ _) ?_ measureReal_nonneg (res_nn _ _ _ _)
    apply (bk hb _ _).trans
    exact mul_le_mul ((bk hb _ _).trans
      (mul_le_mul (hh _ _) (hh _ _) measureReal_nonneg (res_nn _ _ _ _)))
      (hh _ _) measureReal_nonneg (mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _))
  exact measureReal_empty.le

theorem fork_nn (p : unitInterval) (q : Node) (y a v : Point) :
    0 ≤ forkTerm p q y a v := by
  simp only [forkTerm]
  split
  · exact mul_nonneg (res_nn _ _ _ _)
      (mul_nonneg (mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _)) (res_nn _ _ _ _))
  exact le_rfl

theorem fork_sum (hp : p < pc nnSteps) (q : Node) (y a : Point) :
    Summable (forkTerm p q y a) := by
  apply (tau_shift hp q.origin).1.of_nonneg_of_le (fork_nn _ _ _ _)
  intro v
  simp only [forkTerm]
  split
  · apply le_trans _ (res_tau p q.block q.origin v)
    apply mul_le_of_le_one_right (res_nn _ _ _ _)
    apply (mul_le_of_le_one_right (mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _))
      (res_unit _ _ _ _)).trans
    exact (mul_le_of_le_one_right (res_nn _ _ _ _) (res_unit _ _ _ _)).trans (res_unit _ _ _ _)
  exact measureReal_nonneg

def forkSum (p : unitInterval) (q : Node) (y a : Point) := ∑' v, forkTerm p q y a v

theorem mark_le (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2) (q : Node) (y a : Point) :
    (law p).real (markedAt q y a) ≤ forkSum p q y a := by
  rw [forkSum,← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fork_nn p q y a)),
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_tsum_of_nonneg (fork_nn _ _ _ _) (fork_sum hp q y a)]
  apply (measure_iUnion_le _).trans
  refine ENNReal.tsum_le_tsum fun v => ?_
  have h := ENNReal.ofReal_le_ofReal (fork_le hb q y a v)
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
end C710.NoBLE.Directed.Spatial.Cut.Strip
