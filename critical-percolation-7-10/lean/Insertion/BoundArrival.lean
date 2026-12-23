module

public import Insertion.BoundLast

@[expose] public section


/-! M14 (1558–1569). For one visit sum the outgoing mark over
the new cluster. Separate the cases where the visit coincides
with the source or with the opposite end of the outgoing bond. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical

def arrive (p : unitInterval) (A : Finset Point) (H : Dir → Point → Point → ℝ)
    (B : Config) (u z : Point) (i : Dir) :=
  ∑ b ∈ A, if b = next i u then 0 else restricted p (B ∪ touch {next i u}) z b * H i u b

def ends (p : unitInterval) (s : Finset Point) (i : Dir) (u b : Point) :=
  ∑ y ∈ s, lastCost p (endNode i u b) y b

theorem ends_nn (p : unitInterval) (s : Finset Point) (i : Dir) (u b : Point) :
    0 ≤ ends p s i u b := sum_nonneg fun _ _ => last_nonneg _ _ _ _

theorem two_flip (p : unitInterval) (x : Point) : reduced p 2 (-x) = reduced p 2 x := by
  have hi := Prefixes.invariant_power (AddEquiv.neg Point) (F:=U p)
    (fun y => by simp [U,puncture_neg]) 2 x
  exact congrArg ENNReal.toReal hi

theorem last_flip (p : unitInterval) (j : Fin 6) (x y : Point) :
    lastPrice p j (x-y) = lastPrice p j (y-x) := by
  rw [← neg_sub,lastPrice,lastPrice,two_flip,puncture_neg]

theorem last_nn (p : unitInterval) (j : Fin 6) (x : Point) : 0 ≤ lastPrice p j x :=
  add_nonneg (mul_nonneg (puncture_nn _ _) (add_nonneg zero_le_one (mass_nn _)))
    (mul_nonneg (add_nonneg (puncture_nn _ _) (reduced_nn _ _ _)) (by norm_num))

theorem arrive_le (h : Zone p j) (A s : Finset Point) (B : Config)
    (u z : Point) (i : Dir) (f : Test) (hf : 0 ≤ f)
    (hd : ∀ b, b ≠ u → restricted p (B ∪ touch {next i u}) z b ≤ f (b-z)) :
    arrive p A (ends p s) B u z i ≤
      ∑ b ∈ A, f (b-z) * lastPrice p j (next i u-b) := by
  refine sum_le_sum fun b _ => ?_
  have hn := mul_nonneg (hf (b-z)) (last_nn p j (next i u-b))
  split
  · exact hn
  rename_i hb
  by_cases he : b = u
  · subst b
    simpa [ends,at_source] using hn
  apply mul_le_mul (hd b he) _ (ends_nn _ _ _ _ _) (hf _)
  rw [last_flip]
  exact last_price h (incoming i u) s (b:=b) (Ne.symm hb)

theorem scale_last (p : unitInterval) (j : Fin 6) (x : Point) (t : ℝ) :
    t * lastPrice p j x =
      t * puncture p x * (1 + Finite.lowZero j 0) +
      (t * puncture p x + t * reduced p 2 x) * (15/1000) := by
  unfold lastPrice
  ring

theorem arrive_same (h : Zone p j) (A s : Finset Point) (B : Config) (u : Point) (i : Dir) :
    arrive p A (ends p s) B u u i ≤
      neighborPair j * (1+Finite.lowZero j 0) + (neighborPair j+nearPrice j)*(15/1000) := by
  apply (arrive_le h A s B u u i _ (puncture_nn p)
    (fun _ he => restrict_open p _ he.symm)).trans
  have he : next i u-u = edge (rev i) := by rw [next,opposite]; abel
  have ht := open_two h.sub A u (next i u)
  have hu := fold_open h.sub 2 A u (next i u)
  rw [he] at ht hu
  have hp₂ := ht.trans (paired_neighbor h _)
  have hp₃ := hu.trans (cube_edge h (edge_mem _))
  simp only [scale_last,sum_add_distrib,← sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hp₂ (add_nonneg zero_le_one (mass_nn _)))
    (mul_le_mul_of_nonneg_right (add_le_add hp₂ hp₃) (by norm_num : (0:ℝ) ≤ 15/1000))

theorem arrive_other (h : Zone p j) (A s : Finset Point) (B : Config) (u z : Point) (i : Dir) :
    arrive p A (ends p s) B u z i ≤
      pathPair p (next i u-z) * (1+Finite.lowZero j 0) +
      (2*pathPair p (next i u-z)+farPrice j)*(15/1000) := by
  by_cases hx : next i u = z
  · subst z
    have ht : arrive p A (ends p s) B u (next i u) i = 0 := by
      refine sum_eq_zero fun b _ => ?_
      split
      · rfl
      rename_i hb
      rw [contact_zero p B (Ne.symm hb),zero_mul]
    simp only [ht,pathPair,sub_self,ite_true,zero_mul,zero_add,mul_zero]
    apply mul_nonneg _ (by norm_num)
    exact add_nonneg (by norm_num [alpha]) (mul_nonneg (by norm_num)
      (mul_nonneg (d_nn _) (by norm_num [L,alpha])))
  apply (arrive_le h A s B u z i _ (T_nn p)
    (fun _ _ => (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _))).trans
  have ht := fold_full h.sub 1 A z (next i u)
  rw [reduce_one] at ht
  have hu := fold_full h.sub 2 A z (next i u)
  have hv := cube_far h (sub_ne_zero.mpr hx)
  rw [pathPair,ite_eq_right (sub_ne_zero.mpr hx)]
  simp only [scale_last,sum_add_distrib,← sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right ht (add_nonneg zero_le_one (mass_nn _)))
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  linarith only [ht,hu,hv,show 0 ≤ puncture p (next i u-z) from puncture_nn _ _]

end C710.NoBLE.Directed.Spatial.Cut.Strip
