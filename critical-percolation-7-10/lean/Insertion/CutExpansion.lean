module

public import Insertion.CutOrders
public import Insertion.CutTensor

@[expose] public section


/-! N29, lines 543, 749–750. The actual finite FH expansion, before any numerical smallness estimates. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

variable {p : unitInterval}

theorem units (n : ℕ) (x : Point) :
    (∑ m ∈ range (n+1), (-1:ℝ)^m * (unitAt m).fn x) = (K.delta 1).fn x := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp [unitAt]
  intro i _ hi
  simp [unitAt,hi,K.delta,atom]

theorem add_atom (hp : p < pc nnSteps) (n : ℕ) (x : Point) :
    (K.delta 1).fn x + (stage (actual hp) (n+1)).xi.fn x =
      ∑ m ∈ range (n+1), (-1:ℝ)^m * (tree hp none m).stopAt x := by
  change _ + ∑ m ∈ range (n+1), (-1:ℝ)^m * ((tree hp none m).stopAt x - (unitAt m).fn x) = _
  simp_rw [mul_sub]
  rw [sum_sub_distrib,units]
  ring

theorem lead_exp (hp : p < pc nnSteps) (h : 0 < mu p) (n : ℕ) (i : Dir) (x : Point) :
    (lead p (stage (actual hp) (n+1)) i).fn x =
      ∑ m ∈ range (n+1), (-1:ℝ)^m * ((tree hp none m).outputAt hp i).fn x := by
  change mu p * ((K.delta 1).fn x + ∑ m ∈ range (n+1),
    (-1:ℝ)^m / mu p * ((tree hp none m).exitAt i x - mu p * (unitAt m).fn x)) = _
  rw [← units n x,mul_add,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  change _ = (-1:ℝ)^m * (tree hp none m).exitAt i x
  field_simp
  ring

theorem root_error (hp : p < pc nnSteps) (h : 0 < mu p) {n : ℕ} (hn : 1 ≤ n) (y : Point) :
    |(rootError hp (actual hp) n).fn y| ≤
      mu p * (majorant hp (actual hp n).psi).fn y := by
  have he := tensor_series (lead p (stage (actual hp) (n+1))) (shifted hp)
    (fun m => (tree hp none m).outputAt hp) (n+1) y (lead_exp hp h n)
  have hm : (tensor ((tree hp none n).outputAt hp) (shifted hp)).fn y =
      mu p * (majorant hp (actual hp n).psi).fn y := by
    apply tensor_line
    intro i x
    change (tree hp none n).exitAt i x = mu p * |((actual hp n).psi i).fn x|
    rw [abs_psi hp h]
    simp [unitAt,show n ≠ 0 by omega,K.delta,atom]
  change |tau nnSteps p y - ((K.delta 1).fn y + (stage (actual hp) (n+1)).xi.fn y +
    (tensor (lead p (stage (actual hp) (n+1))) (shifted hp)).fn y)| ≤ _
  rw [add_atom,he,← hm]
  have ht := bound_last hp none hn y
  simp only [term,mul_add,sum_add_distrib,offset,Option.elim_none,zero_add] at ht
  exact ht

theorem branch_error (hp : p < pc nnSteps) {n : ℕ} (hn : 1 ≤ n) (i : Dir) (y : Point) :
    |(branchError hp (actual hp) n i).fn y| ≤
      (majorant hp ((actual hp n).pi i)).fn y := by
  have he := tensor_series ((stage (actual hp) (n+1)).pi i) (shifted hp)
    (fun m => (tree hp (some i) m).outputAt hp) (n+1) y (fun _ _ => rfl)
  have hm : (tensor ((tree hp (some i) n).outputAt hp) (shifted hp)).fn y =
      (majorant hp ((actual hp n).pi i)).fn y := by
    unfold majorant
    simp only [tensor,K.collect,K.prod,convolution,absolute,abs_pi,Batch.outputAt]
  change |tau nnSteps p y - ((freeTerm hp i).fn y +
    (tensor ((stage (actual hp) (n+1)).pi i) (shifted hp)).fn y +
    ∑ m ∈ range (n+1), (-1:ℝ)^m * (tree hp (some i) m).stopAt y)| ≤ _
  rw [he,← hm,add_assoc,add_comm (∑ _ ∈ _, _)]
  have ht := bound_last hp (some i) hn y
  simp only [term,mul_add,sum_add_distrib] at ht
  exact ht

theorem finite (hp : p < pc nnSteps) (h : 0 < (p:ℝ)) :
    FiniteExpansion hp (actual hp) :=
  ⟨psi_sign hp,pi_sign hp,fun _ => root_error hp (mu_positive hp h),fun _ => branch_error hp⟩

end Cut

end C710.NoBLE.Directed.Spatial
