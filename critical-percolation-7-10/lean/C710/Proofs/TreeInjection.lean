module

public import C710.Proofs.PiecePacking
public import Mathlib.Analysis.MeanInequalities

@[expose] public section


/-! The rooted tree sum with edge-dependent translates in (8). -/

noncomputable section
namespace C710.Packing

open Finset

variable {V E G : Type} [AddCommGroup G] {r : V} {u v : E → V} {t : Finset E}

/-- TREE, lines 228–237. Fix the root at the origin. Translating every
site gives this convention for any choice of the root location. -/
abbrev Rooted (G : Type) [Zero G] (r : V) := {x : V → G // x r = 0}

/-- TREE, lines 228–231. Edge coordinates include arbitrary fixed offsets. -/
def delta (u v : E → V) (c : E → G) (x : Rooted G r) (e : E) :=
  x.val (u e) - x.val (v e) + c e

variable [Fintype V]

/-- TREE, lines 238–242. Agreement on the translated differences
of a tree propagates from the root across every nontrivial cut. -/
theorem tree_injective (ht : Tree u v t) (c : E → G) :
    Function.Injective (fun x : Rooted G r => fun e : ↥t => delta u v c x e.val) := by
  classical
  intro x y he
  apply Subtype.ext
  funext w
  by_contra hw
  let a := fun i => decide (x.val i = y.val i)
  have hs : Function.Surjective a := by
    rintro (_|_)
    · exact ⟨w,by simp [a,hw]⟩
    exact ⟨r,by simp [a,x.property,y.property]⟩
  obtain ⟨e,he',hne⟩ := ht.2 a hs
  have hd : x.val (u e) - x.val (v e) = y.val (u e) - y.val (v e) :=
    add_right_cancel (congrFun he ⟨e,he'⟩)
  have hi : x.val (u e) = y.val (u e) ↔ x.val (v e) = y.val (v e) := by
    constructor
    · intro h
      rw [h] at hd
      simpa using hd
    intro h
    rw [h] at hd
    simpa using hd
  exact hne (by simp [a,hi])

omit [AddCommGroup G] in
/-- TREE, lines 238–242. A finite set of assignments injects into
the product of its edge projections. Summing over that product costs
at most one when each edge weight has total mass at most one. -/
theorem product_sum {I A : Type} [Fintype I] (X : A → I → G)
    (hinj : Function.Injective X) (w : I → G → ℝ)
    (hn : ∀ i y, 0 ≤ w i y)
    (hm : ∀ i (s : Finset G), ∑ y ∈ s, w i y ≤ 1) (s : Finset A) :
    ∑ x ∈ s, ∏ i, w i (X x i) ≤ 1 := by
  classical
  let f := fun i => s.image fun x => X x i
  have hsub : s.image X ⊆ Fintype.piFinset f := by
    rintro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
  let g := fun y : I → G => ∏ i, w i (y i)
  calc
    _ = ∑ y ∈ s.image X, g y := (sum_image hinj.injOn).symm
    _ ≤ ∑ y ∈ Fintype.piFinset f, g y :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => prod_nonneg fun _ _ => hn _ _
    _ = ∏ i, ∑ y ∈ f i, w i y := (prod_univ_sum f w).symm
    _ ≤ 1 := prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => hn _ _) fun _ _ => hm _ _

/-- TREE, lines 238–242. The single-tree estimate needs no choice of
a leaf or inverse parametrization. Injectivity suffices for an upper bound. -/
theorem tree_sum (ht : Tree u v t) (c : E → G) (w : E → G → ℝ)
    (hn : ∀ e y, 0 ≤ w e y) (hm : ∀ e (s : Finset G), ∑ y ∈ s, w e y ≤ 1)
    (s : Finset (Rooted G r)) :
    ∑ x ∈ s, ∏ e ∈ t, w e (delta u v c x e) ≤ 1 := by
  have h := product_sum _ (tree_injective ht c) (fun e => w e.val)
    (fun _ => hn _) (fun _ => hm _) s
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro x _
  exact (prod_attach t (fun e => w e (delta u v c x e))).symm

end C710.Packing
