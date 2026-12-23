module

public import Insertion.MatrixCaps

@[expose] public section


/-! M17–M19 (1571–1575). Compare the unweighted and weighted
root rows with the directed rows after their first update. -/
noncomputable section
namespace C710.NoBLE.Finite.Extra
open Finset
open scoped NNReal
variable {m : Inputs} {n : ℕ}

def multiple (c : ℝ≥0) (v : V) : V := fun i => c * v i

theorem vm_mono {u v : V} (h : u ≤ v) (A : Mat) : vm u A ≤ vm v A :=
  fun _ => sum_le_sum fun i _ => mul_le_mul' le_rfl (h i)

theorem dot_mono {u v : V} (h : u ≤ v) (w : V) : dot u w ≤ dot v w :=
  sum_le_sum fun i _ => mul_le_mul' (h i) le_rfl

theorem dot_scale (c : ℝ≥0) (u w : V) : dot (multiple c u) w = c * dot u w := by
  simp only [multiple,dot,mul_sum,mul_assoc]

theorem vm_scale (c : ℝ≥0) (u : V) (A : Mat) : vm (multiple c u) A = multiple c (vm u A) := by
  funext i
  simp only [vm,mv,dot,multiple,mul_sum,mul_left_comm c]

theorem vm_add (u v : V) (A : Mat) : vm (u+v) A = vm u A + vm v A := by
  funext i
  simp only [vm,mv,dot,Pi.add_apply,mul_add,sum_add_distrib]

def ratio (v : Exact) : Prop :=
  multiple 37 v.p ≤ multiple 500 v.i ∧ multiple 37 v.w ≤ multiple 500 v.e

theorem ratio_next (h : ratio (exactState m (n+1))) : ratio (exactState m (n+2)) := by
  let C := if (n+1)%2 = 0 then m.C1 else m.C2
  have hp := vm_mono h.1 m.B
  have hw := add_le_add (vm_mono h.2 m.D) (vm_mono h.1 C)
  simp only [vm_scale] at hp hw
  rw [exactState]
  refine ⟨hp,?_⟩
  simp only [step,Nat.succ_ne_zero,ite_false]
  intro i
  simpa only [multiple,Pi.add_apply,mul_add,C] using hw i

theorem ratio_all (h : ratio (exactState m 1)) (n : ℕ) : ratio (exactState m (n+1)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ratio_next ih

def W (m : Inputs) (H : Mat) := mv H (vector m.E) + mv m.A (vector m.hE)
def Y (m : Inputs) := mv m.Ab (vector m.E)

theorem compare (h : ratio (exactState m (n+1))) :
    37 * (atOrder m n 0:ℝ) ≤ 500 * (atOrder m n 1:ℝ) ∧
    37 * ((n:ℝ)+3) * (atOrder m n 2:ℝ) ≤ 500 * ((n:ℝ)+4) * (atOrder m n 3:ℝ) := by
  let H := if (n+2)%2 = 0 then m.H3 else m.H2
  let v := exactState m (n+1)
  have ha := dot_mono h.1 (Y m)
  have hb := add_le_add (dot_mono h.2 (vector m.E)) (dot_mono h.1 (W m H))
  simp only [dot_scale] at ha hb
  constructor
  · change 37 * (dot v.p (Y m):ℝ) ≤ 500 * (dot v.i (Y m):ℝ)
    exact_mod_cast ha
  rw [← mul_add,← mul_add] at hb
  have ht : 37 * ((dot v.w (vector m.E):ℝ) + dot v.p (W m H)) ≤
      500 * ((dot v.e (vector m.E):ℝ)+dot v.i (W m H)) := by exact_mod_cast hb
  change 37 * ((n:ℝ)+3) * ((((n+2+2:ℕ):ℝ≥0) * (dot v.w (vector m.E)+dot v.p (W m H)):ℝ≥0):ℝ) ≤
    500 * ((n:ℝ)+4) * ((((n+2+1:ℕ):ℝ≥0)*(dot v.e (vector m.E)+dot v.i (W m H)):ℝ≥0):ℝ)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ((n:ℝ)+3)*(n+4))]
end C710.NoBLE.Finite.Extra
