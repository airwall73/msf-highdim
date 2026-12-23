module

public import Insertion.SpatialStart

@[expose] public section


/-! R08–R10. Identify the loss set of the square construction, line 610. -/
noncomputable section
namespace C710.Squares

open Finset C710.Directed Numeric

variable {x : V} {a b r s : Axis}

def baseTile (a b : Axis) (x : V) : Tile :=
  if x = 0 then (a,b) else if x = vector a then (flip a,b)
  else if x = vector b then (a,flip b) else (flip a,flip b)

def orient (a : Axis) (x : V) (p : Axis × Bool) : Tile :=
  if p.2 then (baseTile a p.1 x).swap else baseTile a p.1 x

theorem nonzero (a : Axis) : vector a ≠ 0 :=
  fun e => Orbit.nn.nonzero (e ▸ step a)

@[simp] theorem flip_flip (a : Axis) : flip (flip a) = a := by simp [flip]

theorem off {b : Axis} (hb : b.1 ≠ a.1) (c : Bool) :
    corner a (b,c) ≠ 0 ∧ corner a (b,c) ≠ vector a := by
  have he : corner a (b,c) ∈ otherBases a := mem_image.mpr
    ⟨(b,c),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,mem_univ _⟩,rfl⟩
  exact ⟨fun h => (other_bases a).2.1 (h ▸ he),fun h => (other_bases a).2.2 (h ▸ he)⟩

theorem aligned (a : Axis) (x : V) (r : Axis)
    (he : s(x,x+vector r) = s(0,vector a)) :
    x = 0 ∧ r = a ∨ x = vector a ∧ r = flip a := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact Or.inl ⟨rfl,vec_inj (by simpa using h)⟩
  right
  exact ⟨rfl,vec_inj (by rw [flip_vec]; exact eq_neg_of_add_eq_zero_right h)⟩

/-- The missing bond parallel to the first axis of an oriented square
is either incident to the base or opposite it. -/
theorem locate (hp : s.1 ≠ r.1)
    (he : s(x,x+vector r) = s(0,vector a) ∨
      s(x+vector s,x+vector s+vector r) = s(0,vector a)) :
    ∃ b, (b,false) ∈ throughEdge a x ∧ baseTile a b x = (r,s) := by
  rcases he with he | he
  · rcases aligned a x r he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨s,by simp [throughEdge,perpendicular,hp],by simp [baseTile]⟩
    change s.1 ≠ a.1 at hp
    exact ⟨s,by simp [throughEdge,perpendicular,hp],by simp [baseTile,nonzero]⟩
  rcases aligned a (x+vector s) r he with ⟨hx,hr⟩ | ⟨hx,hr⟩ <;> subst r
  · have h : x = vector (flip s) := by rw [flip_vec]; exact eq_neg_of_add_eq_zero_left hx
    subst x
    have ho : vector (flip s) ≠ 0 ∧ vector (flip s) ≠ vector a :=
      off (b := flip s) hp false
    exact ⟨flip s,by simp [throughEdge,perpendicular,corner,show (flip s).1 ≠ a.1 from hp],
      by rw [baseTile,ite_eq_right ho.1,ite_eq_right ho.2,ite_eq_left rfl,flip_flip]⟩
  change s.1 ≠ a.1 at hp
  have h : x = vector a + vector (flip s) := by rw [flip_vec,← hx]; abel
  subst x
  have ho : vector a + vector (flip s) ≠ 0 ∧ vector a + vector (flip s) ≠ vector a :=
    off (b := flip s) hp true
  exact ⟨flip s,by simp [throughEdge,perpendicular,corner,show (flip s).1 ≠ a.1 from hp],
    by rw [baseTile,ite_eq_right ho.1,ite_eq_right ho.2,ite_eq_right (by simp [nonzero]),flip_flip]⟩

theorem removed (a : Axis) (x : V) :
    Blocked {s(0,vector a)} x (throughEdge a x).card := by
  refine ⟨(throughEdge a x).image (orient a x),card_image_le,?_⟩
  rintro ⟨r,s⟩ hp hm
  change s.1 ≠ r.1 at hp
  have h₁ : ¬ (s(x,x+vector r) = s(0,vector a) ∨
      s(x+vector s,x+vector s+vector r) = s(0,vector a)) := by
    intro he
    obtain ⟨b,hb,h⟩ := locate hp he
    exact hm (mem_image.mpr ⟨(b,false),hb,by simp [orient,h]⟩)
  have h₂ : ¬ (s(x,x+vector s) = s(0,vector a) ∨
      s(x+vector r,x+vector r+vector s) = s(0,vector a)) := by
    intro he
    obtain ⟨b,hb,h⟩ := locate (Ne.symm hp) he
    have ht : (b,true) ∈ throughEdge a x :=
      mem_product.mpr ⟨(mem_product.mp hb).1,mem_univ _⟩
    exact hm (mem_image.mpr ⟨(b,true),ht,by simp [orient,h]⟩)
  simp only [Avoid,mem_singleton]
  refine ⟨fun e => h₁ (Or.inl e),fun e => h₂ (Or.inr e),?_,?_⟩
  · rw [Sym2.eq_swap,add_right_comm x]
    exact fun e => h₁ (Or.inr e)
  rw [Sym2.eq_swap]
  exact fun e => h₂ (Or.inl e)

def affected (a : Axis) := insert (0 : V) (insert (vector a) (otherBases a))

theorem loss_bill (a : Axis) :
    bill (fun x => (throughEdge a x).card) (affected a) = ENNReal.ofReal decorationLoss := by
  obtain ⟨hc,h0,h1⟩ := other_bases a
  have hp (x) (hx : x ∈ otherBases a) :
      ENNReal.ofReal (price (throughEdge a x).card) = ENNReal.ofReal (lossRatio 2) := by
    have hn : ¬(x = 0 ∨ x = vector a) := by
      rintro (rfl | rfl) <;> contradiction
    rw [loss_counts,ite_eq_right hn,ite_eq_left hx,lossRatio_others]
    norm_num [price]
  have he : price 36 = lossRatio 36 := by rw [lossRatio_endpoints]; norm_num [price]
  rw [bill,affected,prod_insert (by simp [h0,Ne.symm (nonzero a)]),prod_insert h1,
    prod_congr rfl hp,prod_const,hc,loss_counts,ite_eq_left (Or.inl rfl),
    loss_counts,ite_eq_left (Or.inr rfl),he,decorationLoss,
    ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by norm_num [lossRatio_endpoints]),
    ENNReal.ofReal_pow (by norm_num [lossRatio_others]),sq,mul_assoc]

end C710.Squares
