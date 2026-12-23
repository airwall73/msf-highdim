module

public import Insertion.FloorData

@[expose] public section


/-! M17–M19 (1571–1575). Exact geometric allowances for the
masses and quadratic times geometric allowances for the two moments. -/
noncomputable section
namespace C710.NoBLE.Finite.Floor
open Finset Extra
open scoped NNReal
variable {m : Inputs} {j : Fin 6}

theorem rows (h : lowerRows m j) (n : ℕ) :
    multiple (rho j ^ n) (major j) ≤ (exactState m (n+1)).p ∧
    multiple (((n:ℝ≥0)+1) * rho j ^ n) (insertRow j) ≤ (exactState m (n+1)).w := by
  induction n with
  | zero =>
    obtain ⟨hp,hw,_⟩ := h
    exact ⟨fun i => by simpa [multiple] using hp i,fun i => by simpa [multiple] using hw i⟩
  | succ n ih =>
    obtain ⟨_,_,hb,hd,h₁,h₂⟩ := h
    let C := if (n+1)%2 = 0 then m.C1 else m.C2
    have hc : multiple (rho j) (insertRow j) ≤ vm (major j) C := by
      unfold C
      split
      · exact h₁
      exact h₂
    have hp := vm_mono ih.1 m.B
    have hw := add_le_add (vm_mono ih.2 m.D) (vm_mono ih.1 C)
    rw [vm_scale] at hp
    rw [vm_scale,vm_scale] at hw
    refine ⟨le_trans ?_ hp,le_trans ?_ hw⟩
    · intro i
      simpa only [multiple,pow_succ,mul_assoc] using mul_le_mul' (le_refl (rho j ^ n)) (hb i)
    intro i
    have ht := add_le_add
      (mul_le_mul' (le_refl (((n:ℝ≥0)+1) * rho j ^ n)) (hd i))
      (mul_le_mul' (le_refl (rho j ^ n)) (hc i))
    apply le_trans _ ht
    simp only [multiple,Nat.cast_succ,pow_succ]
    exact le_of_eq (by ring)

theorem root_columns (h : lowerRows m j) (ht : rightEnd m j) (n : ℕ) :
    base j * rho j ^ n ≤ atOrder m n 0 ∧
    ((n:ℝ≥0)+4)*(n+2)*mark j * rho j ^ n ≤ atOrder m n 2 := by
  let H := if (n+2)%2 = 0 then m.H3 else m.H2
  obtain ⟨hp,hw⟩ := rows h n
  obtain ⟨he,hf,h₂,h₃⟩ := ht
  have hh : mark j ≤ dot (major j) (Extra.W m H) := by
    unfold H
    split
    · exact h₃
    exact h₂
  have ha := dot_mono hp (Y m)
  have hb := add_le_add (dot_mono hw (vector m.E)) (dot_mono hp (Extra.W m H))
  rw [dot_scale] at ha
  rw [dot_scale,dot_scale] at hb
  constructor
  · exact (mul_comm _ _).le.trans ((mul_le_mul' le_rfl he).trans ha)
  let v := exactState m (n+1)
  change _ ≤ ((n+2+2:ℕ):ℝ≥0) * (dot v.w (vector m.E)+dot v.p (Extra.W m H))
  apply le_trans _ (mul_le_mul' le_rfl ((add_le_add
    (mul_le_mul' (le_refl (((n:ℝ≥0)+1)*rho j^n)) hf)
    (mul_le_mul' (le_refl (rho j ^ n)) hh)).trans hb))
  push_cast
  exact le_of_eq (by ring)

def decay (j : Fin 6) (n : ℕ) := (rho j : ℝ)^n
def massFloor (j : Fin 6) (n : ℕ) := (base j:ℝ) * decay j n
def traceFloor (j : Fin 6) (n : ℕ) := ((n:ℝ)+2)*(mark j:ℝ)*decay j n

theorem allowance (j : Fin 6) (n : ℕ) :
    massFloor j n ≤ (atOrder (inputs j) n 0:ℝ) ∧
    37/500 * massFloor j n ≤ (atOrder (inputs j) n 1:ℝ) ∧
    ((n:ℝ)+4)*traceFloor j n ≤ (atOrder (inputs j) n 2:ℝ) ∧
    37/500 * ((n:ℝ)+3)*traceFloor j n ≤ (atOrder (inputs j) n 3:ℝ) := by
  obtain ⟨a,b⟩ := root_columns (lower j) (right j) n
  have ha := NNReal.coe_le_coe.mpr a
  have hb := NNReal.coe_le_coe.mpr b
  push_cast at ha hb
  obtain ⟨hc,hd⟩ := costs j n
  have ht : ((n:ℝ)+4)*traceFloor j n ≤ (atOrder (inputs j) n 2:ℝ) := by
    unfold traceFloor decay
    linarith only [hb]
  change massFloor j n ≤ _ at ha
  refine ⟨ha,by linarith only [ha,hc],ht,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+4)
  linarith only [hd,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)+3)]

end C710.NoBLE.Finite.Floor
