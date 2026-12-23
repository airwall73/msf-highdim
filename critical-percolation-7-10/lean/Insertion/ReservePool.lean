module

public import Insertion.ReserveData

@[expose] public section


/-! M17–M19, lines 1529–1533, 1571–1575. Induct on both parities at once and retain the contribution from the right boundary. -/
noncomputable section
namespace C710.NoBLE.Finite.Floor.Reserve
open Finset Extra
open scoped NNReal
variable {m : Inputs} {j : Fin 6}

def current (j : Fin 6) (n : ℕ) := if n%2 = 0 then insertRow j else oddRow j

def deposit (j : Fin 6) : ℕ → ℝ≥0
  | 0 => 0
  | n+1 => growth j * deposit j n + influx j

def pool (j : Fin 6) (n : ℕ) : V := current j n + multiple (deposit j n) (carryRow j)

theorem roll (h : lowerRows m j) (ht : tests m j) (n : ℕ) :
    multiple (rho j) (current j (n+1)) + multiple (rho j * influx j) (carryRow j) ≤
      vm (current j n) m.D + vm (major j) (if (n+1)%2 = 0 then m.C1 else m.C2) := by
  by_cases hn : n%2 = 0
  · simpa only [current,ite_eq_left hn,ite_eq_right (show ¬ (n+1)%2 = 0 by omega)] using ht.2.1
  simp only [current,ite_eq_right hn,ite_eq_left (show (n+1)%2 = 0 by omega)]
  exact (add_le_add h.2.2.2.2.1 ht.2.2.1).trans_eq (add_comm _ _)

theorem accumulate (h : lowerRows m j) (ht : tests m j) (n : ℕ) :
    multiple (rho j ^ n) (pool j n) ≤ (exactState m (n+1)).w := by
  induction n with
  | zero =>
    intro i
    simpa [pool,current,multiple,deposit] using h.2.1 i
  | succ n ih =>
    let C := if (n+1)%2 = 0 then m.C1 else m.C2
    have he := add_le_add (vm_mono ih m.D) (vm_mono (rows h n).1 C)
    have hsum : vm (pool j n) m.D =
        vm (current j n) m.D + multiple (deposit j n) (vm (carryRow j) m.D) := by
      rw [pool,vm_add,vm_scale]
    rw [vm_scale,vm_scale,hsum] at he
    apply le_trans _ he
    intro i
    have ha := add_le_add (roll h ht n i)
      (mul_le_mul' (le_refl (deposit j n)) (ht.1 i))
    apply le_trans _ (le_trans (mul_le_mul' (le_refl (rho j ^ n)) ha) ?_)
    · simp only [multiple,pool,Pi.add_apply,deposit,pow_succ]
      exact le_of_eq (by ring)
    simp only [multiple,Pi.add_apply,C]
    exact le_of_eq (by ring)

theorem floor (h : lowerRows m j) (ht : tests m j) (he : rightEnd m j) (n : ℕ) :
    ((n:ℝ≥0)+4)*(2*mark j + deposit j n)*rho j ^ n ≤ atOrder m n 2 := by
  let H := if (n+2)%2 = 0 then m.H3 else m.H2
  let v := exactState m (n+1)
  have hh : mark j ≤ dot (major j) (Extra.W m H) := by
    unfold H
    split
    · exact he.2.2.2
    exact he.2.2.1
  have hq : mark j ≤ dot (current j n) (vector m.E) := by
    unfold current
    split
    · exact he.2.1
    exact ht.2.2.2.2
  have hb := add_le_add (dot_mono (accumulate h ht n) (vector m.E))
    (dot_mono (rows h n).1 (Extra.W m H))
  rw [dot_scale,dot_scale,pool,dot_add,dot_scale] at hb
  change _ ≤ ((n+2+2:ℕ):ℝ≥0) * (dot v.w (vector m.E)+dot v.p (Extra.W m H))
  apply le_trans _ (mul_le_mul' le_rfl ((add_le_add
    (mul_le_mul' le_rfl (add_le_add hq (mul_le_mul' (le_refl (deposit j n)) ht.2.2.2.1)))
    (mul_le_mul' le_rfl hh)).trans hb))
  push_cast
  exact le_of_eq (by ring)

end C710.NoBLE.Finite.Floor.Reserve
