module

public import Insertion.Limits13

@[expose] public section


/-! M17–M19, lines 1571–1575. Integer dot products dominate exact matrix multiplication. -/
namespace C710.NoBLE.Finite

noncomputable section
open scoped NNReal
open Finset

abbrev V := Fin 3 → ℝ≥0
def units (n : ℕ) : ℝ≥0 := n / (scale : ℝ≥0)
def vector (v : Vec) : V := fun i => units (v.atFin i)
def dot (v w : V) := ∑ i, v i * w i
def mv (A : Mat) (v : V) : V := fun i => dot (vector (A.atFin i)) v
def vm (v : V) (A : Mat) : V := mv (tr A) v

theorem units_add (n m : ℕ) : units (n+m) = units n + units m := by
  simp [units,add_div]

theorem vec_add (v w : Vec) : vector (plus v w) = vector v + vector w := by
  funext i
  fin_cases i <;> simp [vector,Vec.atFin,plus,units_add]

theorem ceil_nat (a k : ℕ) (hk : 0 < k) :
    a ≤ ((a+k-1)/k)*k := by
  have hl := Nat.mod_lt (a+k-1) hk
  have he := Nat.mod_add_div (a+k-1) k
  rw [Nat.mul_comm ((a+k-1)/k)]
  omega

theorem ceiling (u v : Vec) : dot (vector u) (vector v) ≤ units (dots u v) := by
  let a := u.x*v.x+u.y*v.y+u.z*v.z
  have ht : a ≤ dots u v * scale := ceil_nat a scale (by decide)
  have hu : (a:ℝ≥0) ≤ (dots u v:ℝ≥0) * scale := by exact_mod_cast ht
  have hs : 0 < (scale:ℝ≥0) := by norm_num [scale]
  simp only [dot,Fin.sum_univ_three,vector,Vec.atFin,units]
  change (u.x:ℝ≥0)/scale * ((v.x:ℝ≥0)/scale) + (u.y:ℝ≥0)/scale * ((v.y:ℝ≥0)/scale) +
    (u.z:ℝ≥0)/scale * ((v.z:ℝ≥0)/scale) ≤ (dots u v:ℝ≥0)/scale
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,← add_div,← add_div]
  apply (div_le_div_iff₀ (mul_pos hs hs) hs).mpr
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [a] using hu) hs.le

theorem dot_le {x y : V} {u v : Vec} (hx : x ≤ vector u) (hy : y ≤ vector v) :
    dot x y ≤ units (dots u v) :=
  (sum_le_sum (fun i _ => mul_le_mul' (hx i) (hy i))).trans (ceiling u v)

theorem mv_le {x : V} {u : Vec} (A : Mat) (h : x ≤ vector u) :
    mv A x ≤ vector (col A u) := by
  intro i
  have he (f : Vec → ℕ) : Vec.atFin ⟨f A.x,f A.y,f A.z⟩ i = f (A.atFin i) := by
    fin_cases i <;> rfl
  have hu : (col A u).atFin i = dots (A.atFin i) u := he (fun z => dots z u)
  unfold vector
  rw [hu]
  exact dot_le (le_refl (vector (A.atFin i))) h

theorem vm_le {x : V} {u : Vec} (A : Mat) (h : x ≤ vector u) :
    vm x A ≤ vector (row u A) := mv_le (tr A) h

theorem plus_le {x y : V} {u v : Vec} (hx : x ≤ vector u) (hy : y ≤ vector v) :
    x+y ≤ vector (plus u v) := (add_le_add hx hy).trans_eq (vec_add _ _).symm

theorem units_cast (n : ℕ) : (units n : ℝ) = val n := by norm_num [units,val,scale]

theorem mv_entry (A : Mat) (v : V) (i : Fin 3) :
    (mv A v i : ℝ) = ∑ j, realMat A i j * (v j : ℝ) := by
  simp [mv,dot,vector,realMat,units]

theorem vm_entry (A : Mat) (v : V) (j : Fin 3) :
    (vm v A j : ℝ) = ∑ i, realMat A i j * (v i : ℝ) := by
  rw [vm,mv_entry]
  apply sum_congr rfl
  intro i _
  fin_cases i <;> fin_cases j <;> rfl

end
end C710.NoBLE.Finite
