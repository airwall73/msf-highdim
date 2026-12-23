module

public import Insertion.CostInner

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Sum in the translation variable before pricing the marked edges. -/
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

variable {A : Finset Point} {H : Feed} {k l : ℝ} (q : SpreadCost p A H k l)

def stay (p : unitInterval) (k : ℝ) (w x g a b c : Point) :=
  (k*T p b*T p c*T p (c-b))*costAt p w x g a b c c

def passMark (w x g a b c v : Point) :=
  (T p b*T p c*T p (c-b)*T p (v-b)*q.slope (c-v))*costAt p w x g a v c v +
  (k*T p v*T p (v-b)*T p c*T p (c-b))*costAt p w x g a b c v +
  (T p b*T p v*T p (c-v)*T p (c-b)*q.slope (c-v))*costAt p w x g a b c v +
  (T p b*T p c*T p (v-b)*T p (c-v)*q.slope (c-v))*costAt p w x g a b c v

def fullCostRow (w x g a b c : Point) (V : Finset Point) :=
  stay p k w x g a b c + ∑ v ∈ V, passMark q w x g a b c v

theorem stay_nn (hk : 0 ≤ k) (p : unitInterval) (w x g a b c : Point) :
    0 ≤ stay p k w x g a b c :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk (T_nn _ _)) (T_nn _ _))
    (T_nn _ _)) (costAt_nn _ _ _ _ _ _ _ _)

theorem passMark_nn (w x g a b c v : Point) : 0 ≤ passMark q w x g a b c v := by
  have hk := q.k0
  have hs : 0 ≤ q.slope (c-v) := q.pos _
  have hb : 0 ≤ T p b := T_nn _ _
  have hc : 0 ≤ T p c := T_nn _ _
  have hv : 0 ≤ T p v := T_nn _ _
  have hd : 0 ≤ T p (c-b) := T_nn _ _
  have ht : 0 ≤ T p (v-b) := T_nn _ _
  have hu : 0 ≤ T p (c-v) := T_nn _ _
  have he := costAt_nn p w x g a b c v
  have hf := costAt_nn p w x g a v c v
  unfold passMark
  positivity

theorem fullCostRow_nn (w x g a b c : Point) (V : Finset Point) : 0 ≤ fullCostRow q w x g a b c V :=
  add_nonneg (stay_nn q.k0 _ _ _ _ _ _ _) (sum_nonneg fun _ _ => passMark_nn _ _ _ _ _ _ _ _)

variable {w x g : Point}

theorem stay_total (h : Zone p j) (hk : 0 ≤ k) (hg : g = w ∨ R (x-g) ≤ 1)
    (D : Finset Point) (b c : Point) :
    ∑ a ∈ D, stay p k w x g a b c ≤ k * (T p b*bandCell p (x-w) b c 0 0) := by
  rw [show (∑ a ∈ D, stay p k w x g a b c) =
    (k*T p b*T p c*T p (c-b))*∑ a ∈ D, costAt p w x g a b c c by rw [mul_sum]; rfl]
  refine (mul_le_mul_of_nonneg_left (costAt_sum h D hg b c c (.inl rfl) (.inl rfl))
    (mul_nonneg (mul_nonneg (mul_nonneg hk (T_nn _ _)) (T_nn _ _)) (T_nn _ _))).trans_eq ?_
  simp only [bandCell,sub_zero,add_zero]
  ring

theorem pass_total (h : Zone p j) (hg : g = w ∨ R (x-g) ≤ 1) (D : Finset Point) (b c v : Point) :
    ∑ a ∈ D, passMark q w x g a b c v ≤
      axial p (x-w) b c v * q.slope (c-v) + central p k (x-w) b c v +
      joinArm q (x-w) b c v id (fun _ => 0) + joinArm q (x-w) b c v (fun _ => 0) id := by
  simp only [passMark,sum_add_distrib,← mul_sum]
  have hk := q.k0
  have hs : 0 ≤ q.slope (c-v) := q.pos _
  have hb : 0 ≤ T p b := T_nn _ _
  have hc : 0 ≤ T p c := T_nn _ _
  have hv : 0 ≤ T p v := T_nn _ _
  have hd : 0 ≤ T p (c-b) := T_nn _ _
  have ht : 0 ≤ T p (v-b) := T_nn _ _
  have hu : 0 ≤ T p (c-v) := T_nn _ _
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (costAt_sum h D hg v c v (.inl rfl) (.inr rfl))
      (by positivity)).trans_eq ?_
    unfold axial
    ring
  · refine (mul_le_mul_of_nonneg_left (costAt_sum h D hg b c v (.inl rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [central,bandCell,sub_zero,add_zero]
    ring
  · refine (mul_le_mul_of_nonneg_left (costAt_sum h D hg b c v (.inr rfl) (.inl rfl))
      (by positivity)).trans_eq ?_
    simp only [joinArm,id,bandCell,sub_zero,add_zero,sub_sub_cancel]
    ring
  refine (mul_le_mul_of_nonneg_left (costAt_sum h D hg b c v (.inl rfl) (.inr rfl))
    (by positivity)).trans_eq ?_
  simp only [joinArm,id,bandCell,sub_zero,sub_sub_cancel,show c-(b+(c-v))=v-b by abel]
  ring

end C710.NoBLE.Directed.Spatial.Cut.Strip
