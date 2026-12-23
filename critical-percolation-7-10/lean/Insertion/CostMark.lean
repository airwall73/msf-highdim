module

public import Insertion.CostPair

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). A single four-leg upper bound, with the common case obtained by setting the split point equal to the mark. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

open Witness

theorem reach_T (p : unitInterval) (B : Config) (x y : Point) :
    restricted p B x y ≤ T p (y-x) :=
  (res_tau _ _ _ _).trans_eq (Lace.translate nn p _ _)

theorem twin_T (h : Zone p j) (a u : Point) :
    X p root (u-a) ≤ T p (u-a)*T p (u-a) := by
  rw [← Gate.recenter]
  have he := (reach_le p ∅ a u).trans (reach_T p ∅ a u)
  apply le_trans _ ((bk h.half (reach ∅ a u) (reach ∅ a u)).trans
    (mul_le_mul he he (hit_nn _ _) (T_nn _ _)))
  refine measureReal_mono ?_
  intro w hw
  obtain ⟨A,B,hd,hA,hB,h₁,h₂⟩ := Flow.pair (show Early w {a} a u from hw)
  exact joined_mem.mpr ⟨A,⟨by simp,h₁⟩,B,⟨by simp,h₂⟩,hd,hA,hB⟩

structure PriceCap (e : MarkPrice) (m : ℝ) (f : Test) : Prop where
  pn : 0 ≤ e.plain
  mn : ∀ z, 0 ≤ e.marked z
  pl : e.plain ≤ m
  ml : ∀ z, e.marked z ≤ f z

variable {e e' : MarkPrice} {m m' : ℝ} {f f' : Test}

theorem PriceCap.join (he : PriceCap e m f) (hf : PriceCap e' m' f') :
    PriceCap (combine e e') (m*m') (fun z => f z*m'+m*f' z) := by
  have hp := mul_nonneg he.pn hf.pn
  refine ⟨hp,fun z => le_min hp (add_nonneg (mul_nonneg (he.mn z) hf.pn)
    (mul_nonneg he.pn (hf.mn z))),mul_le_mul he.pl hf.pl hf.pn (he.pn.trans he.pl),?_⟩
  intro z
  exact (min_le_right _ _).trans (add_le_add (mul_le_mul (he.ml z) hf.pl hf.pn
    ((he.mn z).trans (he.ml z))) (mul_le_mul he.pl (hf.ml z) (hf.mn z) (he.pn.trans he.pl)))

theorem PriceCap.single (p : unitInterval) (B : Config) (x y : Point) :
    PriceCap (singleLine p B x y) (T p (y-x)) (fun z => T p (z-x)*T p (y-z)) :=
  ⟨res_nn _ _ _ _,fun _ => mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _),
    reach_T _ _ _ _,fun _ => mul_le_mul (reach_T _ _ _ _) (reach_T _ _ _ _)
      (res_nn _ _ _ _) (T_nn _ _)⟩

theorem PriceCap.twin (h : Zone p j) (a u : Point) :
    PriceCap (twinLine p a u) (T p (u-a)*T p (u-a))
      (fun z => T p (z-a)*T p (u-z)*T p (u-a)) :=
  ⟨measureReal_nonneg,fun _ => le_min measureReal_nonneg (mul_nonneg
    (mul_nonneg (res_nn _ _ _ _) (res_nn _ _ _ _)) (res_nn _ _ _ _)),twin_T h _ _,
    fun _ => (min_le_right _ _).trans (mul_le_mul (mul_le_mul (reach_T _ _ _ _) (reach_T _ _ _ _)
      (res_nn _ _ _ _) (T_nn _ _)) (reach_T _ _ _ _) (res_nn _ _ _ _)
      (mul_nonneg (T_nn _ _) (T_nn _ _)))⟩

theorem PriceCap.point (he : PriceCap e m f) (x z : Point) (hx : m ≤ f x) :
    pointPrice e x z ≤ f z := by
  apply (min_le_right _ _).trans
  split
  · subst z
    exact he.pl.trans hx
  exact he.ml _

end C710.NoBLE.Directed.Spatial.Cut.Strip
