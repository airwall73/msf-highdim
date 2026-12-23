module

public import Insertion.QuotaInduction
public import Insertion.QuotaPrice

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Any failure has a finite witness on one of two fixed mass profiles. The test at a previous mark follows from the empty-block tests. -/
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

theorem trace_failure (h : Zone p j) (hw : pinned p j) (hr : Strong p j) (ha : avgBound p j)
    (n : ℕ) (hn : ¬TraceAt h.sub j n) :
    n < threshold j ∧ ∃ A : Finset Point, 0 ∈ A ∧
      (¬ Charges p A (massEnd p j) (3/1000) (3/1000) (3/1000) ∨
       ¬ Charges p A (steady p j) (recurring j) (recurring j) (recurring j)) := by
  refine ⟨lt_of_not_ge (fun ht => hn (fine_order h hw hr ha ht)),?_⟩
  by_contra hbad
  apply hn
  apply trace_from_finite h hw hr n
  intro A S hz
  have h₀ : Charges p A (massEnd p j) (3/1000) (3/1000) (3/1000) :=
    Classical.byContradiction fun he => hbad ⟨A,hz,.inl he⟩
  have h₁ : Charges p A (steady p j) (recurring j) (recurring j) (recurring j) :=
    Classical.byContradiction fun he => hbad ⟨A,hz,.inr he⟩
  obtain ⟨ht,hp⟩ := quota_output h hw hr ha S n h₀ h₁
  obtain ⟨hf⟩ := spread_mass h hw hr A S (n+1)
  exact ⟨_,_,_,_,_,ht,hp,hf.surface,priced_front j n⟩

variable {A : Finset Point} {H : Feed} {b : ℝ}

theorem erase_extra (hn : 0 ≤ H) (p : unitInterval) (A : Finset Point) (B : Config)
    (u z : Point) (i : Dir) : arrive p A H B u z i ≤ arrive p A H ∅ u z i := by
  refine sum_le_sum fun r _ => ?_
  split
  · exact le_rfl
  apply mul_le_mul_of_nonneg_right _ (hn _ _ _)
  refine measureReal_mono ?_
  intro w hw
  refine extend ?_ hw
  exact fun a ha => ⟨ha.1,fun hx => ha.2 (.inr (hx.elim (fun ht => False.elim ht) id))⟩

def excess (p : unitInterval) (A : Finset Point) (H : Feed) (b : ℝ) :=
  ∃ K Z u, (∃ i, b/20 < (p:ℝ)*arrive p A (impulse p A H u K Z) ∅ u u i) ∨
    ∃ z g, z ≠ u ∧ (g = u ∨ g = z) ∧ b < visit p A (impulse p A H g K Z) ∅ u z

theorem charge_excess (h : Zone p j) (hn : 0 ≤ H) :
    ¬ Charges p A H b b b ↔ excess p A H b := by
  constructor
  · intro ht
    by_contra he
    apply ht
    have hh (K Z u z g) (hg : g = u ∨ g = z) :
        visit p A (impulse p A H g K Z) ∅ u z ≤ b := by
      by_cases hz : z = u
      · subst z
        rw [hg.elim id id,visit,mul_sum]
        have hd (i) : (p:ℝ)*arrive p A (impulse p A H u K Z) ∅ u u i ≤ b/20 :=
          le_of_not_gt fun hx => he ⟨K,Z,u,.inl ⟨i,hx⟩⟩
        have ha := sum_le_sum (s:=univ) fun i _ => hd i
        rw [sum_const,nsmul_eq_mul,dir_count] at ha
        exact ha.trans_eq (by ring)
      exact le_of_not_gt fun hx => he ⟨K,Z,u,.inr ⟨z,g,hz,hg,hx⟩⟩
    refine ⟨?_,?_,fun K Z u z g hg =>
      (previous_le (impulse_nonneg h hn A g K Z) p A u z).trans (hh _ _ _ _ _ hg)⟩
    · intro K Z B u i
      apply (mul_le_mul_of_nonneg_left (erase_extra (impulse_nonneg h hn A u K Z) p A B u u i)
        p.property.1).trans
      exact le_of_not_gt fun hx => he ⟨K,Z,u,.inl ⟨i,hx⟩⟩
    intro K Z B u z g _ hg
    apply le_trans _ (hh K Z u z g hg)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      erase_extra (impulse_nonneg h hn A g K Z) p A B u z i) p.property.1
  rintro ⟨K,Z,u,⟨i,hi⟩|⟨z,g,hz,hg,hx⟩⟩ hc
  · exact hi.not_ge (hc.same K Z ∅ u i)
  exact hx.not_ge (hc.apart K Z ∅ u z g hz hg)

end C710.NoBLE.Directed.Spatial.Cut.Strip
