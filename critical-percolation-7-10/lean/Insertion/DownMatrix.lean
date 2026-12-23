module

public import Insertion.CostLower

@[expose] public section


/-! M17–M19 (1529–1533 and 1571–1575). Compute a lower certificate for individual orders by rounding every positive dot product down. -/
namespace C710.NoBLE.Finite.Down
open Finset
open scoped NNReal

def prod (u v : Vec) := (u.x*v.x+u.y*v.y+u.z*v.z)/scale
def left (A : Mat) (v : Vec) : Vec := ⟨prod A.x v, prod A.y v, prod A.z v⟩
def right (v : Vec) (A : Mat) := left (tr A) v

def initial (m : Inputs) : State := ⟨m.P,m.I,left m.A m.hS,m.hI,m.hI⟩

def go (m : Inputs) (n : ℕ) (v : State) : State :=
  let C := if n%2 = 0 then m.C1 else m.C2
  ⟨right v.p m.B,right v.i m.B,plus (right v.w m.D) (right v.p C),
    if n = 0 then right v.e m.D else plus (right v.e m.D) (right v.i C),v.o⟩

def run (m : Inputs) : ℕ → State
  | 0 => initial m
  | n+1 => go m n (run m n)

def amount (m : Inputs) (n : ℕ) : ℕ × ℕ :=
  let v := run m (n+1)
  let H := if (n+2)%2 = 0 then m.H3 else m.H2
  let W := plus (left H m.E) (left m.A m.hE)
  ((n+4)*(prod v.w m.E + prod v.p W),(n+3)*(prod v.e m.E + prod v.i W))

noncomputable section

theorem prod_le (u v : Vec) : units (prod u v) ≤ dot (vector u) (vector v) := by
  let a := u.x*v.x+u.y*v.y+u.z*v.z
  have ht : prod u v * scale ≤ a := Nat.div_mul_le_self a scale
  have hu : (prod u v:ℝ≥0)*scale ≤ (a:ℝ≥0) := by exact_mod_cast ht
  have hs : 0 < (scale:ℝ≥0) := by norm_num [scale]
  simp only [dot,Fin.sum_univ_three,vector,Vec.atFin,units]
  change (prod u v:ℝ≥0)/scale ≤
    (u.x:ℝ≥0)/scale * ((v.x:ℝ≥0)/scale) + (u.y:ℝ≥0)/scale * ((v.y:ℝ≥0)/scale) +
    (u.z:ℝ≥0)/scale * ((v.z:ℝ≥0)/scale)
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,← add_div,← add_div]
  apply (div_le_div_iff₀ hs (mul_pos hs hs)).mpr
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [a] using hu) hs.le

theorem dot_le {x y : V} {u v : Vec} (hx : vector u ≤ x) (hy : vector v ≤ y) :
    units (prod u v) ≤ dot x y :=
  (prod_le u v).trans (sum_le_sum fun i _ => mul_le_mul' (hx i) (hy i))

theorem left_le {x : V} {u : Vec} (A : Mat) (h : vector u ≤ x) :
    vector (left A u) ≤ mv A x := by
  intro i
  have he : (left A u).atFin i = prod (A.atFin i) u := by fin_cases i <;> rfl
  unfold vector
  rw [he]
  exact dot_le (le_refl (vector (A.atFin i))) h

theorem right_le {x : V} {u : Vec} (A : Mat) (h : vector u ≤ x) :
    vector (right u A) ≤ vm x A := left_le (tr A) h

theorem plus_le {x y : V} {u v : Vec} (hx : vector u ≤ x) (hy : vector v ≤ y) :
    vector (plus u v) ≤ x+y := (vec_add u v).le.trans (add_le_add hx hy)

theorem lower (m : Inputs) (n : ℕ) :
    vector (run m n).p ≤ (exactState m n).p ∧ vector (run m n).i ≤ (exactState m n).i ∧
    vector (run m n).w ≤ (exactState m n).w ∧ vector (run m n).e ≤ (exactState m n).e := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,left_le _ le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    refine ⟨right_le _ a,right_le _ b,plus_le (right_le _ c) (right_le _ a),?_⟩
    simp only [run,go,exactState,step]
    split
    · exact right_le _ d
    exact plus_le (right_le _ d) (right_le _ b)

theorem mult (a b : ℕ) : units (a*b) = (a:ℝ≥0)*units b := by
  simp only [units,Nat.cast_mul,mul_div_assoc]

theorem bounds (m : Inputs) (n : ℕ) :
    units (amount m n).1 ≤ atOrder m n 2 ∧ units (amount m n).2 ≤ atOrder m n 3 := by
  obtain ⟨a,b,c,d⟩ := lower m (n+1)
  let H := if (n+2)%2 = 0 then m.H3 else m.H2
  have hw := plus_le (left_le H (le_refl (vector m.E))) (left_le m.A (le_refl (vector m.hE)))
  simp only [amount,mult,units_add]
  exact ⟨mul_le_mul' le_rfl (add_le_add (dot_le c le_rfl) (dot_le a hw)),
    mul_le_mul' le_rfl (add_le_add (dot_le d le_rfl) (dot_le b hw))⟩

end

end C710.NoBLE.Finite.Down
