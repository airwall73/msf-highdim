module

public import Insertion.DirectedWalk
public import C710.Proofs.Squares

@[expose] public section


/-! Geometry of the genuine vertices in the square insertion, lines 553–554. -/
noncomputable section
namespace C710.Squares

open Finset
abbrev V := Site 10
abbrev Tile := Axis × Axis

variable {x y z u a b c d : V} {h : List V}

theorem vec_inj : Function.Injective vector :=
  fun _ _ e => axis_bijection.2.1 (Set.mem_univ _) (Set.mem_univ _) e

def dir := Function.invFun vector

@[simp] theorem dir_vec (a : Axis) : dir (vector a) = a :=
  Function.leftInverse_invFun vec_inj a

theorem vec_dir (hx : x ∈ nnSteps) : vector (dir x) = x :=
  Function.invFun_eq (by obtain ⟨a,_,rfl⟩ := axis_bijection.2.2 hx; exact ⟨a,rfl⟩)

theorem step (a : Axis) : vector a ∈ nnSteps := axis_bijection.1 (Set.mem_univ _)

def flip (a : Axis) : Axis := (a.1,!a.2)

@[simp] theorem flip_vec (a : Axis) : vector (flip a) = -vector a := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [flip,vector,← Pi.single_neg]

theorem distinct {r s : Axis} (he : s.1 ≠ r.1) :
    vector r ≠ vector s ∧ vector r ≠ -vector s := by
  rw [← flip_vec]
  exact ⟨vec_inj.ne (fun h => he (congrArg Prod.fst h.symm)),
    vec_inj.ne (fun h => he (show (flip s).1 = r.1 from congrArg Prod.fst h.symm))⟩

theorem separate {r s : Axis} (h : vector r ≠ vector s) (g : vector r ≠ -vector s) :
    r.1 ≠ s.1 := by
  rw [← flip_vec] at g
  rintro e
  apply Or.elim (show r = s ∨ r = flip s by
    rcases r with ⟨i,b⟩
    rcases s with ⟨j,c⟩
    change i = j at e
    subst j
    cases b <;> cases c <;> simp [flip])
    (fun he => h (congrArg vector he)) (fun he => g (congrArg vector he))

theorem test (r s : Axis) :
    (if r.2 then vector s r.1 else -vector s r.1) = (if s = r then 1 else if s = flip r then -1 else 0) := by
  rcases r with ⟨i,b⟩
  rcases s with ⟨j,c⟩
  by_cases he : i = j
  · subst j
    cases b <;> cases c <;> simp [vector,flip]
  cases b <;> cases c <;> simp [vector,flip,he,Ne.symm he]

/-- N06, line 553. A nonzero sum of two unit steps determines the
unordered pair, including the case of two equal steps. -/
theorem two_steps (ha : a ∈ nnSteps) (hb : b ∈ nnSteps)
    (hc : c ∈ nnSteps) (hd : d ∈ nnSteps) (hn : a ≠ -b) (he : a+b = c+d) :
    c = a ∨ c = b := by
  obtain ⟨r,_,rfl⟩ := axis_bijection.2.2 hc
  obtain ⟨i,_,rfl⟩ := axis_bijection.2.2 ha
  obtain ⟨j,_,rfl⟩ := axis_bijection.2.2 hb
  obtain ⟨s,_,rfl⟩ := axis_bijection.2.2 hd
  have hs : s ≠ flip r := by
    rintro rfl
    rw [flip_vec,add_neg_cancel] at he
    exact hn (eq_neg_of_add_eq_zero_left he)
  by_contra! h
  have h1 : i ≠ r := fun e => h.1 (congrArg vector e.symm)
  have h2 : j ≠ r := fun e => h.2 (congrArg vector e.symm)
  have ht := congrArg (fun v : V => if r.2 then v r.1 else -v r.1) he
  have add (v w : V) : (if r.2 then (v+w) r.1 else -(v+w) r.1) =
      (if r.2 then v r.1 else -v r.1) + (if r.2 then w r.1 else -w r.1) := by
    split <;> simp [add_comm]
  simp only [add,test,h1,h2,hs,↓reduceIte] at ht
  split_ifs at ht <;> omega

/-- The previous genuine sites, in reverse order. -/
structure Past (h : List V) (x : V) : Prop where
  fresh : (x :: h).Nodup
  chain : (x :: h).IsChain (fun a b => b-a ∈ nnSteps)

theorem empty (x : V) : Past [] x := ⟨by simp,by simp⟩

theorem Past.push (p : Past h x) (hy : y-x ∈ nnSteps) (hf : y ∉ h) :
    Past (x::h) y := by
  have hn : y ≠ x := sub_ne_zero.mp (fun he => Orbit.nn.nonzero (he ▸ hy))
  exact ⟨List.nodup_cons.mpr ⟨by simp [hn,hf],p.fresh⟩,
    List.isChain_cons_cons.mpr ⟨by rw [← neg_sub]; exact Orbit.nn.symmetric _ hy ,p.chain⟩⟩

theorem Past.first (p : Past (y::h) x) : y-x ∈ nnSteps :=
  (List.isChain_cons_cons.mp p.chain).1

theorem Past.tail (p : Past (y::h) x) : Past h y :=
  ⟨(List.nodup_cons.mp p.fresh).2,(List.isChain_cons_cons.mp p.chain).2⟩

theorem Past.new (p : Past h x) : x ∉ h := (List.nodup_cons.mp p.fresh).1

/-- N06, line 553. The second corner cannot equal the site two genuine
steps back unless the first or second direction points to the predecessor. -/
theorem Past.diagonal (p : Past (y::z::h) x) (ha : a ∈ nnSteps) (hb : b ∈ nnSteps)
    (he : x+a+b = z) : x+a = y ∨ x+b = y := by
  have hn : a ≠ -b := by
    intro e
    rw [e,neg_add_cancel_right] at he
    exact p.new (by simp [he])
  have hh := two_steps ha hb p.first p.tail.first hn (by rw [← he]; abel)
  rcases hh with e | e
  · left; rw [← e]; abel
  right; rw [← e]; abel

/-- Presence of B is adjacency to the third genuine predecessor. -/
def Bent (h : List V) (x : V) : Prop := ∃ u, h[2]? = some u ∧ u-x ∈ nnSteps

theorem Past.bend (p : Past (y::z::u::h) x) (hu : u-x ∈ nnSteps) :
    u-x = z-y ∧ z-u = y-x := by
  have hn : y-x ≠ -(z-y) := by
    intro he
    have : x = z := by linear_combination (norm := abel) -he
    exact p.new (by simp [this])
  have he := two_steps p.first p.tail.first hu
    (show z-u ∈ nnSteps by rw [← neg_sub]; exact Orbit.nn.symmetric _ p.tail.tail.first)
    hn (by abel)
  rcases he with e | e
  · exact False.elim (p.tail.new (by simp [show u = y by linear_combination (norm := abel) e]))
  exact ⟨e,by linear_combination (norm := abel) -e⟩

/-- N08, line 554. Two successive three-sided squares would close a
four-cycle on the genuine path. -/
theorem Past.isolated (p : Past (x::h) y) (hx : Bent h x) : ¬ Bent (x::h) y := by
  rcases h with _ | ⟨a,_ | ⟨b,_ | ⟨c,h⟩⟩⟩ <;> simp [Bent] at hx
  simp [Bent]
  intro hb
  have h₁ := (p.bend hb).2
  have h₂ := (p.tail.bend hx).1
  have : y = c := by linear_combination (norm := abel) h₁ - h₂
  exact p.new (by simp [this])

end C710.Squares
