module

public import Insertion.SecondLeg
public import Insertion.SecondRows

@[expose] public section


/-! M17–M19 (1529–1533 and 1571–1575). Use the actual
Fourier bound and the right endpoint of each segment when
pricing the fourth convolution. At the starting point separate
the neighbour from the outer sites. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

def rowFourier (j : Fin 6) : ℝ := ![1,Continuation.outer 0,Continuation.outer 1,Continuation.outer 2,
    Continuation.outer 3,Continuation.outer 4] j

def Strong (p : unitInterval) (j : Fin 6) : Prop :=
  (j = 0 ∧ p = StartingPoint.start) ∨ (j ≠ 0 ∧ F2 p ≤ rowFourier j)

theorem strong_start : Strong StartingPoint.start 0 := .inl ⟨rfl,rfl⟩

theorem strong_row {i : Fin 5} (h : Continuation.OnRow i p) (s : Continuation.Segment i p) :
    Strong p i.succ := .inr ⟨Fin.succ_ne_zero _,by
      have he : rowFourier i.succ = Continuation.outer i := by fin_cases i <;> rfl
      rw [he]; exact (s p ⟨h.1,le_rfl⟩).1⟩

def shortFour (j : Fin 6) : ℝ := ![100000,252945,266333,282288,303539,330102] j /10^6
def wideFour (j : Fin 6) : ℝ := if j = 0 then 25/100 else shortFour j

theorem four_num (j : Fin 6) (hj : j ≠ 0) :
    (20 * Numeric.endpoint j)^4 * ((alpha*rowFourier j)^4 * (144875/10^6)) ≤ shortFour j := by
  fin_cases j
  · exact False.elim (hj rfl)
  all_goals norm_num [rowFourier,Continuation.outer,shortFour,alpha,Numeric.endpoint,pTwo,width]

theorem four_segment (h : Zone p j) (hj : j ≠ 0) (hf : F2 p ≤ rowFourier j)
    {x : Point} (hx : x ≠ 0) : reduced p 4 x ≤ shortFour j := by
  have hb : 0 ≤ shortFour j := by fin_cases j <;> norm_num [shortFour]
  have hz : z nnSteps p ≤ 20*Numeric.endpoint j := by
    have hd : degree nnSteps = 20 := by rw [nnSteps,degree_eq_count,radius_one_count]
    simp only [z,hd,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left h.hi (by norm_num)
  rw [← ENNReal.ofReal_le_ofReal_iff hb,
    ← show convPow (U p) 4 x = ENNReal.ofReal (reduced p 4 x) from congrFun (reduced_eq h.sub _) _]
  have hv := Continuation.v_price h.sub hf (by decide : 2*4 < 10) 4 x
  have hh := pow_mono (puncture_step p) 4 x
  unfold smeared at hh
  rw [pow_scale,powers_mix,← ENNReal.ofReal_pow z_pos] at hh
  apply hh.trans
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ z_pos hz 4)) hv).trans
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (four_num j hj)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((c441 hx).trans (by norm_num [Finite.val])) (by positivity)) (by positivity)

theorem four_short (h : Zone p j) (hs : Strong p j) (i : Dir) :
    reduced p 4 (edge i) ≤ shortFour j := by
  rcases hs with ⟨rfl,rfl⟩|⟨hj,hf⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num [shortFour] : 0 ≤ shortFour 0),
      ← show convPow (U StartingPoint.start) 4 (edge i) = ENNReal.ofReal (reduced StartingPoint.start 4 (edge i)) from congrFun (reduced_eq h.sub _) _]
    apply (powers_initial (by decide : 4 ≤ 4) _).trans
    rw [edge_green (by decide) _ (edge_mem i)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (interval 4 5 (by decide) (by decide)).2 (pow_nonneg alpha_nn _)).trans
      (by norm_num [high,alpha,shortFour]))
  exact four_segment h hj hf (Plaquette.ne_zero i)

theorem four_wide (h : Zone p j) (hs : Strong p j) {x : Point} (hx : x ≠ 0) :
    lineN p 4 x ≤ wideFour j := by
  rw [lineN,ite_eq_right hx,wideFour]
  rcases hs with ⟨hj,hp⟩|⟨hj,hf⟩
  · by_cases he : l1 x = 1
    · obtain ⟨i,rfl⟩ := Motion.edge_range (z:=x) ⟨by omega,by omega⟩
      exact (four_short h (.inl ⟨hj,hp⟩) i).trans (by norm_num [hj,shortFour])
    subst p
    have hn := mt l1_eq_zero.mp hx
    rw [ite_eq_left hj,← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 25/100),
      ← show convPow (U StartingPoint.start) 4 x = ENNReal.ofReal (reduced StartingPoint.start 4 x) from congrFun (reduced_eq h.sub _) _]
    apply (powers_initial (by decide : 4 ≤ 4) _).trans
    apply ENNReal.ofReal_le_ofReal
    have ht : coeff 4 4 x ≤ shellCap 4 2 := by
      have hm (l : ℕ) : coeff 4 (l+1) x ≤ coeff 4 l x := by
        rw [Orbit.recursion (by decide : 3+1 ≤ 4)]
        exact sub_le_self _ (ReturnCertificate.green_pos (by decide) _ _)
      exact (hm 3).trans ((hm 2).trans ((hm 1).trans ((hm 0).trans
        (shell_loss (by decide) (by decide) (by decide) (by omega)))))
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg alpha_nn _)).trans
      (by norm_num [alpha,shellCap,Shell.bound,Shell.row])
  rw [ite_eq_right hj]
  exact four_segment h hj hf hx

end C710.NoBLE.Directed.Spatial.Cut.Strip
