module

public import Insertion.StripMiss

@[expose] public section


/-! M15–M16, 1569. Close the weighted bubble at zero by taking
a first step on the unweighted line. Keep a common bound for every
displacement, including zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams Continuation
open scoped ENNReal

def openCap (j : Fin 6) : ℝ :=
  ![90518644,97015000,104010000,111614000,120173000,129853000] j / 10^9
def fullCap (j : Fin 6) := 1064/1000 * openCap j

theorem cap_nn (j : Fin 6) : 0 ≤ openCap j := by
  fin_cases j <;> norm_num [openCap]

theorem full_nn (j : Fin 6) : 0 ≤ fullCap j :=
  mul_nonneg (by norm_num) (cap_nn _)

theorem open_fold (hp : p < pc nnSteps) (hw : weights p 2 ≤ ENNReal.ofReal (openCap j))
    {x : Point} (hx : x ≠ 0) : folded p x ≤ openCap j := by
  have hh : W p 1 0 x ≤ ENNReal.ofReal (openCap j) :=
    (le_iSup₂ (f:=fun t (_ : t ≠ 0) => W p 1 0 t) x hx).trans hw
  rw [← ENNReal.ofReal_le_ofReal_iff (cap_nn _)]
  simpa [walk] using (walk_weight hp 0 x).le.trans
    (mul_le_mul_right hh (ENNReal.ofReal ((20:ℝ)^0)))

theorem closed_fold (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hw : weights p 2 ≤ ENNReal.ofReal (openCap j)) (s : Finset Point) :
    ∑ x ∈ s, weight (T p) x * T p x ≤ fullCap j := by
  have hd : (p:ℝ) ≤ 532/10000 := by
    apply hu.trans
    fin_cases j <;> norm_num [Numeric.endpoint,pTwo,width]
  let A := nn.finite.toFinset
  have hh (x) : puncture p x ≤ (p:ℝ) * ∑ y ∈ A, T p (x-y) := by
    have ht := puncture_step p x
    rw [smear_sum nn.finite] at ht
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg p.property.1
      (sum_nonneg fun _ _ => T_nn _ _))).mp ht
  calc
    _ ≤ (p:ℝ) * ∑ x ∈ s, ∑ y ∈ A, weight (T p) x * T p (x-y) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x = 0
      · simp [weight,hx,R_zero]
      rw [← mul_sum,mul_left_comm,show T p x = puncture p x by simp [puncture,hx]]
      exact mul_le_mul_of_nonneg_left (hh x) (wt_nn _ _)
    _ ≤ (p:ℝ) * ∑ _ ∈ A, openCap j := by
      rw [sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y hy => ?_) p.property.1
      have hn : y ≠ 0 := by
        obtain ⟨i,rfl⟩ := Motion.edge_range (nn.finite.mem_toFinset.mp hy)
        exact Plaquette.ne_zero _
      simpa only [sub_eq_add_neg] using (fold_weight hp s (-y)).trans
        (open_fold hp hw (neg_ne_zero.mpr hn))
    _ ≤ _ := by
      have ha : A.card = 20 := by
        change nn.finite.toFinset.card = _
        rw [← Set.ncard_eq_toFinset_card _ nn.finite,← show degree nnSteps = nnSteps.ncard from rfl,nnSteps,degree_eq_count,radius_one_count]
      rw [sum_const,ha,nsmul_eq_mul,fullCap]
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (cap_nn j)]

theorem weighted_pair (hp : p < pc nnSteps) (hu : (p:ℝ) ≤ Numeric.endpoint j)
    (hw : weights p 2 ≤ ENNReal.ofReal (openCap j)) (s : Finset Point) (c : Point) :
    (∑ x ∈ s, R x * T p x * T p (c-x)) ≤ fullCap j := by
  by_cases hc : c = 0
  · simp only [hc,zero_sub,even_T]
    exact closed_fold hp hu hw s
  have he := (fold_weight hp s (-c)).trans (open_fold hp hw (neg_ne_zero.mpr hc))
  apply le_trans _ (he.trans (show openCap j ≤ fullCap j by
    unfold fullCap; linarith only [cap_nn j]))
  exact le_of_eq (sum_congr rfl fun x _ => by
    rw [← neg_sub x c,even_T,sub_eq_add_neg]; rfl)

end C710.NoBLE.Directed.Spatial.Cut.Strip
