module

public import Insertion.FloorOrders

@[expose] public section


/-! M17–M19, lines 1529–1533 and 1571–1575. Retain the faster growth of
the moment matrix and every positive injection into its row. -/
noncomputable section
namespace C710.NoBLE.Finite.Floor
open Finset Extra
open scoped NNReal
variable {m : Inputs} {j : Fin 6}

def traceRow (j : Fin 6) (i : Fin 3) : ℝ≥0 :=
  ![![4527217,4228845,10942637],
    ![4518674,4103320,10804975],
    ![4496971,4062099,10974104],
    ![4473661,4017224,11139493],
    ![4448184,3965910,11299951],
    ![4420223,3908168,11448686]] j i * 113 / 10^11

def speed : ℝ≥0 := 207/200

set_option maxHeartbeats 8500000 in
theorem trace_gains (j : Fin 6) :
    traceRow j ≤ insertRow j ∧
    multiple (rho j*speed) (traceRow j) ≤ vm (traceRow j) (inputs j).D ∧
    56/10000 ≤ dot (traceRow j) (vector (inputs j).E) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    apply NNReal.coe_le_coe.mp
    fin_cases j <;> fin_cases i <;> norm_num [traceRow,insertRow]
  · intro i
    apply NNReal.coe_le_coe.mp
    fin_cases j <;> fin_cases i <;>
      norm_num [traceRow,multiple,rho,speed,inputs,m0,m1,m2,m3,m4,m5,vm,mv,dot,vector,
        units,scale,Fin.sum_univ_three,tr,Vec.atFin,Mat.atFin]
  apply NNReal.coe_le_coe.mp
  fin_cases j <;> norm_num [traceRow,inputs,m0,m1,m2,m3,m4,m5,dot,vector,units,scale,
    Fin.sum_univ_three,Vec.atFin]

def gain : ℕ → ℝ≥0
  | 0 => 1
  | n+1 => gain n * speed + 1

theorem gain_eq (n : ℕ) : (gain n:ℝ) * (7/200) + 1 = (207/200:ℝ)^(n+1) := by
  induction n with
  | zero => norm_num [gain]
  | succ n ih =>
    rw [gain,pow_succ,← ih]
    norm_num [speed]
    ring

theorem gain_tail {n : ℕ} (hn : 310 ≤ n) : (7000:ℝ) ≤ gain n * (56/10000:ℝ) := by
  have ht : (43751:ℝ) ≤ (207/200:ℝ)^(310+1) := by
    rw [show (310+1:ℕ) = 160+151 by decide,pow_add]
    norm_num
  have hu := ht.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 207/200) (Nat.succ_le_succ hn))
  rw [← gain_eq] at hu
  linarith only [hu]

theorem accelerated (h : lowerRows m j) (h₀ : traceRow j ≤ insertRow j)
    (hd : multiple (rho j*speed) (traceRow j) ≤ vm (traceRow j) m.D) (n : ℕ) :
    multiple (gain n * rho j ^ n) (traceRow j) ≤ (exactState m (n+1)).w := by
  induction n with
  | zero =>
    intro i
    simpa [gain,multiple] using (h₀.trans h.2.1) i
  | succ n ih =>
    let C := if (n+1)%2 = 0 then m.C1 else m.C2
    have hc : multiple (rho j) (insertRow j) ≤ vm (major j) C := by
      unfold C
      split
      · exact h.2.2.2.2.1
      exact h.2.2.2.2.2
    have ht := add_le_add (vm_mono ih m.D) (vm_mono (rows h n).1 C)
    rw [vm_scale,vm_scale] at ht
    apply le_trans _ ht
    intro i
    have hh : rho j * traceRow j i ≤ vm (major j) C i :=
      (mul_le_mul' le_rfl (h₀ i)).trans (hc i)
    apply le_trans _ (add_le_add (mul_le_mul' (le_refl (gain n * rho j ^ n)) (hd i))
      (mul_le_mul' (le_refl (rho j ^ n)) hh))
    simp only [multiple,gain,pow_succ]
    exact le_of_eq (by ring)

end C710.NoBLE.Finite.Floor
