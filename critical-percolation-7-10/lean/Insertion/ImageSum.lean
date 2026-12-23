module

public import Insertion.StackMass

@[expose] public section


/-! N08–N09. Sum the injected walks without discarding the empty choice. -/
noncomputable section
namespace C710.Squares

open Finset C710.Directed Numeric
open scoped ENNReal Classical

variable {D : Cuts} {x y w : V} {h l : List V} {c : Code}

/-- The q-weight assigned by a code to its genuine path l. -/
def pay (D : Cuts) (h : List V) (x y : V) (l : List V) (c : Code) :=
  if Valid D h x y c ∧ c.map Prod.snd = l then Q^(encode x c).length else 0

def credit (D : Cuts) (h : List V) (x y : V) (l : List V) :=
  ∑' c, pay D h x y l c

theorem put_length (x : V) (s : List Tile) (l : List V) :
    (put x s l).length = 4*s.length + l.length := by
  induction s with
  | nil => simp [put]
  | cons a s ih =>
    change (around x a (put x s l)).length = _
    simp only [around,List.length_cons,ih]
    omega

theorem credit_nil (D : Cuts) (h : List V) (x : V) : 1 ≤ credit D h x x [] := by
  apply le_trans _ (ENNReal.le_tsum (f := pay D h x x []) [])
  simp [pay,Valid,encode]

theorem credit_cons (hw : w ∈ near D x) (hn : w ∉ h) (l : List V) (y : V) :
    total D x w (Guard h x) * Q * credit D (x::h) w y l ≤ credit D h x y (w::l) := by
  let f : List Tile × Code → Code := fun p => (p.1,w) :: p.2
  have hi : Function.Injective f := by
    rintro ⟨a,c⟩ ⟨b,d⟩ he
    simpa [f] using he
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hi (pay D h x y (w::l)))
  rw [ENNReal.tsum_prod',total,credit,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases hs : Stack D x w s ∧ Guard h x s
  · by_cases hc : Valid D (x::h) w y c ∧ c.map Prod.snd = l
    · have hv : Valid D h x y (f (s,c)) ∧ (f (s,c)).map Prod.snd = w::l :=
        ⟨⟨hw,hn,hs.1,hs.2,hc.1⟩,by simp [f,hc.2]⟩
      rw [term,ite_eq_left hs,pay,ite_eq_left hc,pay,ite_eq_left hv]
      simp only [f,encode,put_length,List.length_cons,pow_add,pow_succ,pow_mul]
      exact le_of_eq (by ring)
    simp [pay,hc]
  simp [term,hs]

/-- Count the codomain by length. Lists already remember the final site. -/
abbrev Walks (D : Cuts) (x y : V) := Σ n : ℕ, ↥(routes D n none x y)

theorem route_sum (D : Cuts) (x y : V) :
    ∑' a : Walks D x y, Q^a.1 = mass D q x y := by
  rw [ENNReal.tsum_sigma (β := fun n => ↥(routes D n none x y)) (fun n _ => Q^n)]
  unfold mass
  refine tsum_congr fun n => ?_
  rw [tsum_fintype,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,mul_comm]

/-- N09, R10, lines 554 and 615. The same output cannot occur
even in the credits of two different simple paths. -/
theorem total_credit (D : Cuts) (x y : V) :
    ∑' l, credit D [] x y l ≤ mass D q x y := by
  let S : Set Code := {c | Valid D [] x y c}
  let f : S → Walks D x y := fun c => ⟨(encode x c).length,encode x c,admissible c.property⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact injective D x y a.property b.property
      (congrArg (fun r : Walks D x y => r.2.val) he)
  rw [← route_sum]
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hi (fun a : Walks D x y => Q^a.1))
  change (∑' l, ∑' c, pay D [] x y l c) ≤ ∑' c : S, Q^(encode x c).length
  rw [ENNReal.tsum_comm,tsum_subtype S (fun c => Q^(encode x c).length)]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [tsum_eq_single (c.map Prod.snd)]
  · simp [pay,S,Set.indicator]
  intro l hl
  simp [pay,Ne.symm hl]

end C710.Squares
