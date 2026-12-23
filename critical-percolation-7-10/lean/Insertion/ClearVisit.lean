module

public import Insertion.ClearCharge
public import Insertion.RapidSpread

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Uniform charges for the physical feed. Rotation at the pivot also gives the directional factor. -/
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

namespace Clear
open Toll
variable {A S : Finset Point} {H : Feed} {k l : ℝ} {r w g : Point}

variable {n : ℕ} {s d : ℝ}

theorem visits (h : Zone p j) (hr : Strong p j) (ha : avgBound p j)
    (hv : ∀ D E, Nonempty (SpreadCost p D (massAtEnd p D E n) k l))
    (hs : Arc.diag j k l ≤ s) (hd : bothSides j k l ≤ d) (A S : Finset Point) :
    Charges p A (massAtEnd p A S n) s d d := by
  have ht (D E K Z B r w g) (hg : g = r ∨ g = w) :
      visit p D (impulse p D (massAtEnd p D E n) g K Z) B r w ≤ if w = r then s else d := by
    obtain ⟨q⟩ := hv D E
    apply (estimate q h hr ha hg (massAtEnd_nn h D E n) K Z B).trans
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


open Rapid (kTop lTop)
theorem scaling (j : Fin 6) (k l t : ℝ) (ht : 0 ≤ t) :
    bothSides j (t*k) (t*l) = t*bothSides j k l := by
  have h1 : homeBill j 0 east (t*k) (t*l) = t*homeBill j 0 east k l := by
    unfold homeBill Arc.loadRate homeOld homeSplit
    ring
  have h2 : remoteBill j 0 east (t*k) (t*l) = t*remoteBill j 0 east k l := by
    unfold remoteBill remotePath remoteLoad Arc.previousBill Arc.carried Arc.branch
    split <;> ring
  rw [bothSides,bothSides,h1,h2]
  rcases le_total (homeBill j 0 east k l) (remoteBill j 0 east k l) with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h ht)]
  rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h ht)]

theorem by_mass (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (A S : Finset Point) (n : ℕ) :
    Charges p A (massAtEnd p A S (n+1)) (rhythm j n * Arc.diag j (kTop j) (lTop j))
      (rhythm j n * bothSides j (kTop j) (lTop j)) (rhythm j n * bothSides j (kTop j) (lTop j)) := by
  exact visits h hr ha (fun D E => Rapid.ready h hw hr D E n)
    (Arc.by_scale _ _ _ _ _ _).le (scaling _ _ _ _ (rhythm_nn j n)).le A S

end Clear

end C710.NoBLE.Directed.Spatial.Cut.Strip
