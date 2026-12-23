module

public import Insertion.StripMoment

@[expose] public section


/-! M14–M16, 1558–1569. An open bubble with both endpoints
excluded. At unit displacement subtract both single-bond terms.
Use the off-origin orbit price for the integrated increment. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams
open scoped ENNReal

def puncture (p : unitInterval) (x : Point) := if x = 0 then 0 else T p x

theorem puncture_nn (p : unitInterval) : 0 ≤ puncture p := by
  intro x
  unfold puncture
  split
  · exact le_rfl
  exact T_nn _ _

theorem puncture_le (p : unitInterval) : puncture p ≤ T p := by
  intro x
  unfold puncture
  split
  · exact T_nn _ _
  exact le_rfl

theorem puncture_neg (p : unitInterval) (x : Point) : puncture p (-x) = puncture p x := by
  simp [puncture,even_T]

theorem direct_bond (p : unitInterval) (i : Dir) : (p:ℝ) ≤ T p (edge i) := by
  have h : s(0,edge i) ∈ (graph nnSteps).edgeSet := by
    simpa [next] using neighbor (rev i) 0
  have he : (law p).real {w | s(0,edge i) ∈ w} = (p:ℝ) :=
    bondPercolation_cylinder _ _ h
  exact he.symm.le.trans (measureReal_mono (fun _ h => Cut.link h))

theorem off_growth (hp : p < pc nnSteps)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    {x : Point} (hx : x ≠ 0) : 2*rise p*V p 3 1 x ≤ 41/10000 := by
  rcases hf with rfl|hf
  · norm_num [rise,StartingPoint.start]
  have hc : Orbit.cost 3 1 x ≤ 156504/10^6 :=
    (c311 hx).trans (by norm_num [Finite.val])
  have he := (Continuation.v_price hp hf (by decide : 2*3 < 10) 1 x).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hc (pow_nonneg L_nn _)))
  rw [v_eq hp] at he
  have hn := L_nn
  have hv : V p 3 1 x ≤ L^3 * (156504/10^6) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ L^3 * (156504/10^6))).mp he
  have hd : rise p ≤ 787/10^5 := by
    have hh : (p:ℝ) ≤ pTwo + width/20 := by
      apply hu.trans
      fin_cases j <;> norm_num [Numeric.endpoint,pTwo,width]
    unfold rise
    unfold width at hh
    linarith
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2)) hv
    (v_nn _ _ _ _) (by norm_num)).trans (by norm_num [L,alpha])

theorem pair_off (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) {x : Point} (hx : x ≠ 0) :
    pair p x ≤ 3/100 + 2*T p x := by
  have ht := pair_line hp h (local_bk hb) x
  rw [Pi.add_apply] at ht
  have hg := off_growth hp hu hf hx
  have hn : l1 x ≠ 0 := mt l1_eq_zero.mp hx
  by_cases he : l1 x = 1
  · have hs := mul_le_mul_of_nonneg_left (Orbit.shell_loss
      (by decide : 1 ≤ 2) (by decide) (by decide : 1 ≤ 10) he.ge) (sq_nonneg alpha)
    obtain ⟨i,hx'⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
    have hv : pTwo ≤ T p x := by rw [← hx']; exact le_trans h (direct_bond p i)
    norm_num [shellCap,Shell.bound,Shell.row,alpha,pTwo] at hv hs ht
    linarith only [hv,hs,ht,hg]
  have hs := mul_le_mul_of_nonneg_left (Orbit.shell_loss
    (by decide : 1 ≤ 2) (by decide) (by decide : 2 ≤ 10) (show 2 ≤ l1 x by omega))
      (sq_nonneg alpha)
  norm_num [shellCap,Shell.bound,Shell.row,alpha] at hs ht
  linarith only [hs,ht,hg,show 0 ≤ T p x from T_nn p x]

theorem bubble (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) {x : Point} (hx : x ≠ 0) (s : Finset Point) :
    (∑ y ∈ s, puncture p y * puncture p (y+x)) ≤ 3/100 := by
  let B := (s.erase 0).erase (-x)
  have hz : 0 ∉ B := fun h => notMem_erase _ _ (mem_erase.mp h).2
  have ht := (fold_pair hp (insert 0 (insert (-x) B)) x).trans (pair_off hp h hu hf hb hx)
  have h₀ : T p 0 = 1 := by
    change (law p).real (connection 0 0) = 1
    rw [show connection 0 0 = Set.univ from Set.eq_univ_of_forall (fun _ => Reachable.rfl),
      probReal_univ]
  rw [sum_insert (by simp [hz,hx] : 0 ∉ insert (-x) B),
    sum_insert (show -x ∉ B from notMem_erase _ _),zero_add,neg_add_cancel,even_T,h₀] at ht
  have he : (∑ y ∈ s, puncture p y * puncture p (y+x)) =
      ∑ y ∈ B, T p y * T p (y+x) := by
    refine (sum_subset (show B ⊆ s from (erase_subset _ _).trans (erase_subset _ _)) ?_).symm.trans
      (sum_congr rfl ?_)
    swap
    · intro y hy
      have hy' := (mem_erase.mp hy)
      simp [puncture,hy'.1,(mem_erase.mp hy'.2).1,add_eq_zero_iff_eq_neg]
    intro y hy hn
    by_cases h₁ : y = 0
    · simp [puncture,h₁]
    have he : y = -x := by
      by_contra hh
      exact hn (mem_erase.mpr ⟨hh,mem_erase.mpr ⟨h₁,hy⟩⟩)
    simp [he,puncture]
  rw [he]
  linarith only [ht]

end C710.NoBLE.Directed.Spatial.Cut.Strip
