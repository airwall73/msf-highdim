module

public import Insertion.LocalCharge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Return to the actual feed. The diagonal estimate uses the same full average after enlarging both observation sets. -/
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

namespace Local
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable {n : ℕ} {s d : ℝ}

theorem visits (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hv : ∀ D E, Nonempty (SpreadCost p D (massAtEnd p D E n) k l))
    (hs : diag j k l ≤ s) (hd : away j k l ≤ d) (A S : Finset Point) :
    Charges p A (massAtEnd p A S n) s d d := by
  have ht (D E K Z B r w g) (hg : g = r ∨ g = w) :
      visit p D (impulse p D (massAtEnd p D E n) g K Z) B r w ≤ if w = r then s else d := by
    obtain ⟨q⟩ := hv D E
    apply (estimate q h hr ha hg (massAtEnd_nn h D E n) K Z B).trans
    rw [bound_eq]
    split
    · exact hs
    exact hd
  have ho (K Z B r w g) (hw : w ≠ r) (hg : g = r ∨ g = w) :
      visit p A (impulse p A (massAtEnd p A S n) g K Z) B r w ≤ d :=
    (ht A S K Z B r w g hg).trans_eq (ite_eq_right hw)
  refine ⟨?_,ho,?_⟩
  · intro K Z B u i
    let D := A ∪ (K ∪ Z)
    have hA : A ⊆ D := subset_union_left
    have hk : K ⊆ D := Subset.trans subset_union_left subset_union_right
    have hz : Z ⊆ D := Subset.trans subset_union_right subset_union_right
    have hm := massAtEnd_nn h A S n
    have he := (erase_extra (impulse_nonneg h hm A u K Z) p A B u u i).trans
      (box_arrival h hm hA hk hz u u u i)
    have hf : massAtEnd p A S n ≤ scaled 1 (massAtEnd p D S n) :=
      fun k r a => by simpa only [scaled,one_mul] using Pivot.grow h hA (Subset.refl S) n k r a
    have hh : arrive p D (impulse p D (massAtEnd p A S n) u D D) ∅ u u i ≤
        Pivot.inbound p D S n u i := by
      unfold Pivot.inbound
      rw [leg_unfold,leg_unfold]
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (res_nn _ _ _ _)
      simpa only [scaled,one_mul] using impulse_le_scaled (A:=D) h hf u D D i u a
    obtain ⟨F,G,hu⟩ := Pivot.average h n D S u i
    have hc := (mul_le_mul_of_nonneg_left hu p.property.1).trans
      ((ht F G F F ∅ u u u (.inl rfl)).trans_eq (ite_eq_left rfl))
    apply (mul_le_mul_of_nonneg_left (he.trans hh) p.property.1).trans
    linarith only [hc]
  intro K Z u z g hg
  have hn := impulse_nonneg h (massAtEnd_nn h A S n) A g K Z
  by_cases he : z = u
  · subst z
    have hz : 0 ≤ d := (visit_nn (impulse_nonneg h (massAtEnd_nn h A S n) A 0 K Z) p A ∅
      0 east).trans (ho K Z ∅ 0 east 0 (Plaquette.ne_zero _) (.inl rfl))
    have he (i b) : (if b = u ∧ b ≠ next i u then impulse p A (massAtEnd p A S n) g K Z i u b
      else 0) = 0 := by
        split
        next hh => simp [impulse,hh.1]
        exact rfl
    simp only [previous,he,sum_const_zero,mul_zero]
    exact hz
  exact (previous_le hn p A u z).trans (ho K Z ∅ u z g he hg)

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
