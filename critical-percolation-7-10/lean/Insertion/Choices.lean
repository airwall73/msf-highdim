module

public import Insertion.Greedy

@[expose] public section


/-! Count first and subsequent squares for the actual histories of §4.1. -/
noncomputable section
namespace C710.Squares

open Finset C710.Directed
open scoped Classical

variable {h : List V} {x w : V} {D : Cuts} {n : ℕ}

def initialCount (h : List V) (x : V) : ℕ := if Bent h x then 290 else 306

def Blocked (D : Cuts) (x : V) (n : ℕ) : Prop :=
  ∃ f : Finset Tile, f.card ≤ n ∧ ∀ t, t.2.1 ≠ t.1.1 → t ∉ f → Avoid D x t

/-- N07, lines 553–554. At a bend the two forbidden directions
are perpendicular, since B is the middle step of the three sides. -/
theorem Past.perp (p : Past h x) (hb : Bent h x) :
    ∃ a b : Axis, a.1 ≠ b.1 ∧ h[0]? = some (x+vector a) ∧ h[2]? = some (x+vector b) := by
  rcases h with _ | ⟨y,_ | ⟨z,_ | ⟨u,h⟩⟩⟩ <;> simp [Bent] at hb
  refine ⟨dir (y-x),dir (u-x),?_,?_,?_⟩
  · apply separate <;> rw [vec_dir p.first,vec_dir hb]
    · intro he
      have : y = u := by linear_combination (norm := abel) he
      exact p.tail.new (by simp [this])
    rw [(p.bend hb).1]
    intro he
    have : x = z := by linear_combination (norm := abel) -he
    exact p.new (by simp [this])
  · simp [vec_dir p.first]
  simp [vec_dir hb]

theorem neq_site {a : Axis} (hn : a ≠ dir (w-x)) : x + vector a ≠ w := by
  rintro rfl
  exact hn (by simp)

def Selection (G : List Tile → Prop) (D : Cuts) (x w : V) (k : ℕ) : Prop :=
  ∀ s, Stack D x w s → ∃ F : Finset Tile, k ≤ F.card ∧
    ∀ t ∈ F, Stack D x w (t::s) ∧ G (t::s)

/-- Remove the globally forbidden squares after the local tests. -/
theorem remove_blocked {G : List Tile → Prop} {k : ℕ} (hb : Blocked D x n)
    (hs : Selection G ∅ x w k) : Selection G D x w (k-n) := by
  obtain ⟨bad,hc,ha⟩ := hb
  intro s h
  have h0 : Stack ∅ x w s := by
    induction s with
    | nil => trivial
    | cons t s ih => exact ⟨h.1,h.2.1,by simp [Avoid],ih h.2.2.2⟩
  obtain ⟨F,hF,hg⟩ := hs s h0
  refine ⟨F \ bad,?_,?_⟩
  · exact (tsub_le_tsub hF hc).trans (le_card_sdiff _ _)
  intro t ht
  obtain ⟨hm,hn⟩ := mem_sdiff.mp ht
  obtain ⟨⟨hp,he,_,_⟩,hg⟩ := hg t hm
  exact ⟨⟨hp,he,ha _ hp hn,h⟩,hg⟩

/-- N07, line 554. The first square is chosen last, with its exit
fixed even when followed by another square. -/
theorem first_selection (p : Past h x) (hb : Blocked D x n) (w : V) :
    Selection (Guard h x) D x w (initialCount h x - n) := by
  apply remove_blocked hb
  intro s hs
  let r := dir (nextSite x w s - x)
  unfold initialCount
  split
  · rename_i he
    obtain ⟨a,b,hp,ha,hb⟩ := p.perp he
    refine ⟨choices ((univ.erase a).erase b) a r,first_two a b r hp,?_⟩
    intro t ht
    obtain ⟨ht,hp,h1,h2⟩ := (choices_iff _ _ _ _).mp ht
    simp only [mem_erase] at ht
    obtain ⟨hn,hk,_⟩ := ht
    refine ⟨⟨hp,neq_site h2,by simp [Avoid],hs⟩,?_⟩
    simp [Guard,ha,hb,vec_inj.eq_iff,Ne.symm hk,Ne.symm hn,Ne.symm h1]
  rename_i he
  obtain ⟨a,ha⟩ : ∃ a : Axis, h[0]? = none ∨ h[0]? = some (x+vector a) := by
    cases h with
    | nil => exact ⟨(0,true),Or.inl rfl⟩
    | cons y h => exact ⟨dir (y-x),Or.inr (by simp [vec_dir p.first])⟩
  refine ⟨choices (univ.erase a) a r,first_one a r,?_⟩
  intro t ht
  obtain ⟨ht,hp,h1,h2⟩ := (choices_iff _ _ _ _).mp ht
  have hk := (mem_erase.mp ht).1
  refine ⟨⟨hp,neq_site h2,by simp [Avoid],hs⟩,?_,?_,?_⟩
  · rcases ha with ha | ha <;> simp [ha,vec_inj.eq_iff,Ne.symm hk]
  · rcases ha with ha | ha <;> simp [ha,vec_inj.eq_iff,Ne.symm h1]
  intro hu
  exact he ⟨_,hu,by simp [step]⟩

theorem later_selection (hb : Blocked D x n) (w : V) :
    Selection (fun _ => True) D x w (342-n) := by
  apply remove_blocked hb
  intro s hs
  let r := dir (nextSite x w s - x)
  refine ⟨(pool (univ.erase r)).image Prod.swap,?_,?_⟩
  · rw [card_image_of_injective _ Prod.swap_injective,later]
  intro t ht
  obtain ⟨⟨b,a⟩,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  exact ⟨⟨Ne.symm h2,neq_site (mem_erase.mp (mem_product.mp h1).1).1,
    by simp [Avoid],hs⟩,trivial⟩

end C710.Squares
