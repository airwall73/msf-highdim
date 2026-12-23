module

public import Insertion.StripTriple
public import Insertion.StripTransfer
public import Insertion.StripDebit

@[expose] public section


/-! M14 (1558–1569). At a zero cut the two missed visits give
an open triangle followed by a bubble. The configuration before
the cut supplies the first leg. The trivial first step after the
cut is allowed and gives a second bubble. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open scoped Classical

def channel (p : unitInterval) (i : Dir) (a v : Point) :=
  puncture p a * puncture p (v-a) * T p (edge i-v)

theorem channel_nn (p : unitInterval) (i : Dir) (a v : Point) :
    0 ≤ channel p i a v :=
  mul_nonneg (mul_nonneg (puncture_nn _ _) (puncture_nn _ _)) (T_nn _ _)

theorem channels (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) (i : Dir) (A B : Finset Point) :
    (∑ a ∈ A, ∑ v ∈ B, channel p i a v) ≤ 117/1000 := by
  have hu₀ := triple hp hu hf i A (B.erase (edge i))
  have he := bubble hp h hu hf hb (neg_ne_zero.mpr (Plaquette.ne_zero i)) A
  have ht (a) : (∑ v ∈ B, channel p i a v) ≤
      (∑ v ∈ B.erase (edge i), puncture p a * puncture p (v-a) * puncture p (edge i-v)) +
        puncture p a * puncture p (a + -edge i) := by
    have hz : ∑ v ∈ B.erase (edge i), channel p i a v =
        ∑ v ∈ B.erase (edge i), puncture p a * puncture p (v-a) * puncture p (edge i-v) := by
      refine sum_congr rfl fun v hv => ?_
      have hv' := sub_ne_zero.mpr (mem_erase.mp hv).1.symm
      simp only [channel,show puncture p (edge i-v) = T p (edge i-v) by simp [puncture,hv']]
    rw [← hz]
    by_cases hv : edge i ∈ B
    · rw [← sum_erase_add _ _ hv]
      apply add_le_add le_rfl
      unfold channel
      rw [sub_self,← neg_sub a (edge i),puncture_neg,sub_eq_add_neg]
      exact mul_le_of_le_one_right (mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    rw [erase_eq_of_notMem hv]
    exact le_add_of_nonneg_right (mul_nonneg (puncture_nn _ _) (puncture_nn _ _))
  have hh := sum_le_sum (s:=A) (fun a _ => ht a)
  rw [sum_add_distrib] at hh
  exact hh.trans ((add_le_add hu₀ he).trans (by norm_num))

def exitNode (i : Dir) (a : Point) := tagged (incoming (rev i) 0) a

theorem restrict_open (p : unitInterval) (B : Config) {x y : Point} (h : x ≠ y) :
    restricted p B x y ≤ puncture p (y-x) := by
  rw [puncture,ite_eq_right (sub_ne_zero.mpr h.symm)]
  exact (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)

theorem restrict_zero (p : unitInterval) {v : Point} (hv : v ≠ 0) :
    restricted p (touch {0}) v 0 = 0 := by
  have he : removed v 0 0 = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    stays h (by simpa using hv) (Set.mem_singleton _)
  change (law p).real (removed v 0 0) = 0
  rw [he,measureReal_empty]

theorem piece_le (p : unitInterval) (i : Dir) (a v y : Point) :
    left p i a * forkTerm p (exitNode i a) y a v ≤
      channel p i a v * (puncture p (y-a) * puncture p (y-v)) := by
  have hn := puncture_nn p
  have hz := mul_nonneg (channel_nn p i a v) (mul_nonneg (hn (y-a)) (hn (y-v)))
  have ho : (exitNode i a).origin = edge i := by simp [exitNode,tagged,incoming,after,next]
  have he : (exitNode i a).block = touch {0} := rfl
  have ht : (exitNode i a).via = {a} := rfl
  simp only [forkTerm,ho,he,ht,Set.mem_singleton_iff]
  split
  · rename_i h
    by_cases ha : a = 0
    · rw [ha,restrict_zero p (ha ▸ h.2.1),zero_mul,zero_mul,mul_zero,mul_zero]
      exact ha ▸ hz
    have hl : left p i a ≤ puncture p a := by
      simpa only [sub_zero] using! restrict_open p (touch {edge i}) (Ne.symm ha)
    have hv : restricted p (touch {0}) (edge i) v ≤ T p (edge i-v) := by
      rw [← neg_sub,even_T]
      exact (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)
    apply (mul_le_mul hl (mul_le_mul hv
      (mul_le_mul (mul_le_mul (restrict_open _ _ h.2.1) (restrict_open _ _ (Ne.symm h.1))
        measureReal_nonneg (hn _)) (restrict_open _ _ h.2.2) measureReal_nonneg
          (mul_nonneg (hn _) (hn _))) (mul_nonneg (mul_nonneg measureReal_nonneg
            measureReal_nonneg) measureReal_nonneg) (T_nn _ _))
          (mul_nonneg measureReal_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg
            measureReal_nonneg) measureReal_nonneg)) (hn _)).trans_eq
    unfold channel
    rw [← neg_sub v a,puncture_neg]
    ring
  rw [mul_zero]
  exact hz

theorem endpoint_sum (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hb : (p:ℝ) ≤ 1/2) (i : Dir) (a v : Point) (s : Finset Point) :
    (∑ y ∈ s, left p i a * forkTerm p (exitNode i a) y a v) ≤ channel p i a v * (3/100) := by
  apply (sum_le_sum fun y _ => piece_le p i a v y).trans
  rw [← mul_sum]
  by_cases he : a = v
  · simp [channel,he,puncture]
  refine mul_le_mul_of_nonneg_left ?_ (channel_nn _ _ _ _)
  have ht := bubble hp h hu hf hb (sub_ne_zero.mpr he) (s.map (Equiv.subRight a).toEmbedding)
  rw [sum_map] at ht
  simpa only [Equiv.coe_toEmbedding,Equiv.subRight_apply,
    show ∀ y : Point, y-a+(a-v) = y-v from fun _ => by abel] using ht

end C710.NoBLE.Directed.Spatial.Cut.Strip
