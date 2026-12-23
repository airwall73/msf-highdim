module

public import Insertion.ChainPair

@[expose] public section


/-! M17–M19 (1571–1575). Exact initialisation of both
unweighted arrival tests for the terminal mass row. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

theorem legPair_any (h : Zone p j) (hw : pinned p j) {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (A : Finset Point) (B : Config) (u z : Point) :
    (p:ℝ) * ∑ i, arrive p A (legPair p m t) B u z i ≤ max (samePair j m t) (offPair j m t) := by
  by_cases he : z = u
  · subst z
    rw [mul_sum]
    have hh := sum_le_sum (s:=univ) fun i _ => legPair_same h hw hm ht A B u i
    rw [sum_const,nsmul_eq_mul,dir_count] at hh
    exact hh.trans ((show ((20:ℕ):ℝ)*(samePair j m t/20) = samePair j m t by ring).le.trans
      (le_max_left _ _))
  have hn (i : Dir) : 0 ≤ arrive p A (legPair p m t) B u z i := by
    refine sum_nonneg fun b _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (res_nn _ _ _ _) (legPair_nn p hm ht _ _ _)
  have ha := sum_le_sum (s:=univ) fun i _ => legPair_off h hm ht A B u z i
  simp only [sum_add_distrib,← sum_mul,
    show ∀ i, next i u-z=u-z-edge i from fun i => by rw [next]; abel] at ha
  have hb := mul_le_mul_of_nonneg_right (pair_average h (sub_ne_zero.mpr (Ne.symm he))) hm
  have hc := mul_le_mul_of_nonneg_right (openF_avg h (sub_ne_zero.mpr (Ne.symm he))) ht
  apply (mul_le_mul h.rate (ha.trans (add_le_add hb hc)) (sum_nonneg fun i _ => hn i)
    (by norm_num)).trans
  apply le_trans _ (le_max_right _ _)
  unfold offPair pAverage
  exact le_of_eq (by ring)

theorem arrive_scale (p : unitInterval) (A : Finset Point) (B : Config) (u z : Point) (i : Dir)
    (r : ℝ) (H : Feed) :
    arrive p A (fun i u b => r * H i u b) B u z i = r * arrive p A H B u z i := by
  unfold arrive
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by split <;> ring

def scaled (r : ℝ) (H : Feed) : Feed := fun i u b => r * H i u b

theorem stripCharge_scale (p : unitInterval) (A : Finset Point) (i : Dir) (r : ℝ) (H : Feed) :
    stripCharge p A (scaled r H) i = r * stripCharge p A H i := by
  unfold stripCharge scaled
  rw [arrive_scale,mul_left_comm]

set_option maxHeartbeats 3500000 in
theorem seed_inequalities (j : Fin 6) :
    (rho j:ℝ)*samePair j (mD j) (15/1000) ≤ 84/100*(Finite.Floor.base j:ℝ) ∧
    (rho j:ℝ)*offPair j (mD j) (15/1000) ≤ 138/100*(Finite.Floor.base j:ℝ) := by
  fin_cases j <;> norm_num [samePair,offPair,rho,Finite.Floor.base,mD,coreMass,neighborPair,
    nearPrice,pAverage,fAverage,farPrice,pairRise,tripleRise,L,alpha,d,Numeric.endpoint,pTwo,width,
    Finite.lowZero,Finite.diagramBudget,Finite.values,Finite.units,Finite.scale]

theorem seed_caps (h : Zone p j) (hw : pinned p j) (A : Finset Point) :
    MassCaps p A (scaled (rho j) (massEnd p j)) (Finite.Floor.base j) := by
  obtain ⟨hs,ho⟩ := seed_inequalities j
  have hm := mD_nn j
  have ht : (0:ℝ) ≤ 15/1000 := by norm_num
  have hr := NNReal.coe_nonneg (rho j)
  refine ⟨fun i u b => mul_nonneg hr (legPair_nn p hm ht _ _ _),NNReal.coe_nonneg _,?_,?_⟩
  · intro i
    rw [stripCharge_scale]
    apply (mul_le_mul_of_nonneg_left (legPair_same h hw hm ht A ∅ 0 i) hr).trans
    linarith only [hs]
  intro B u z
  unfold scaled
  simp only [arrive_scale,← mul_sum]
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (legPair_any h hw hm ht A B u z) hr).trans
  rcases le_total (samePair j (mD j) (15/1000)) (offPair j (mD j) (15/1000)) with he|he
  · rwa [max_eq_right he]
  rw [max_eq_left he]
  linarith only [hs,NNReal.coe_nonneg (Finite.Floor.base j)]

end C710.NoBLE.Directed.Spatial.Cut.Strip
