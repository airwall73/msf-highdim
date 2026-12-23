module

public import Insertion.TrackStep

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The weighted one-step inequalities at all three types of arrival and at a specified direction. -/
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

open Filter Topology
variable {A S : Finset Point} {n : ℕ} {s d c : ℝ}
open Factors

structure Charges (p : unitInterval) (A : Finset Point) (H : Feed) (a b e : ℝ) : Prop where
  same : ∀ K Z B u i, (p:ℝ)*arrive p A (impulse p A H u K Z) B u u i ≤ a/20
  apart : ∀ K Z B u z g, z ≠ u → g = u ∨ g = z →
    visit p A (impulse p A H g K Z) B u z ≤ b
  past : ∀ K Z u z g, g = u ∨ g = z →
    previous p A (impulse p A H g K Z) u z ≤ e

def atPivot (p : unitInterval) (A S : Finset Point) (n : ℕ) (s : ℝ) :=
  ∀ B u i, (p:ℝ)*arrive p A (energy p A S n u) B u u i ≤ s/20

theorem Travel.good (ht : Travel p A S n s d c) (h : Zone p j) :
    (fromPrices j s d c).Good := by
  have hs := ht.sp
  have hd := ht.dp
  have hc := ht.cp
  have ha := mD_nn j
  have hb := mass_nn j
  have hx := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  have hl := (reduced_nn _ _ _).trans (cube_origin h)
  unfold Good
  simp only [fromPrices,commonBase,splitBase]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

def initial (j : Fin 6) : Factors := (last j).advance j

theorem Travel.push (ht : Travel p A S n s d c) (h : Zone p j) (hw : pinned p j)
    (hr : Strong p j) {a b e s' d' c' : ℝ} (hi : Charges p A (massAtEnd p A S n) a b e)
    (hs : (fromPrices j s d c).meet j + a ≤ s')
    (hd : (fromPrices j s d c).apart j + b ≤ d')
    (hc : (fromPrices j s d c).pastPrice j + e ≤ c') :
    Travel p A S (n+1) s' d' c' ∧ atPivot p A S (n+1) s' := by
  have h₁ := pair_costs h hw hr A (ht.good h)
  have h₂ := visit_costs h hw hr A (ht.good h)
  rw [prices_value] at h₁ h₂
  have ha : atPivot p A S (n+1) s' := by
    intro B u i
    apply ((below_arrive (w:=impulse p A (massAtEnd p A S n) u)
      (ht.step h u) p A B u u i).mul p.property.1).upper
    intro K Z
    rw [mul_add]
    linarith only [h₁.same B u i,hi.same K Z B u i,hs]
  have hh (B : Config) (u z g : Point) (hg : g = u ∨ g = z) :
      visit p A (energy p A S (n+1) g) B u z ≤ perVisit s' d' u z := by
    rw [perVisit]
    split
    · subst z
      rw [hg.elim id id,visit,mul_sum]
      have hh := sum_le_sum (s:=univ) fun i _ => ha B u i
      rw [sum_const,nsmul_eq_mul,dir_count] at hh
      exact hh.trans_eq (by ring)
    rename_i hz
    apply (below_visit (w:=impulse p A (massAtEnd p A S n) g) (ht.step h g) p A B u z).upper
    exact fun K Z => (add_le_add (h₁.off B u z hz) (hi.apart K Z B u z g hz hg)).trans hd
  have ho (u z g : Point) (hg : g = u ∨ g = z) :
      previous p A (energy p A S (n+1) g) u z ≤ c' := by
    apply (below_previous (w:=impulse p A (massAtEnd p A S n) g) (ht.step h g) p A u z).upper
    exact fun K Z => (add_le_add (h₂.old u z) (hi.past K Z u z g hg)).trans hc
  refine ⟨⟨?_,?_,?_,hh,ho⟩,ha⟩
  · simpa [perVisit] using (visit_nn (energy_nn h A S (n+1) 0) p A ∅ 0 0).trans
      (hh ∅ 0 0 0 (.inl rfl))
  · have hn := Plaquette.ne_zero firstDir
    simpa only [perVisit,ite_eq_right hn] using (visit_nn (energy_nn h A S (n+1) 0)
      p A ∅ 0 (edge firstDir)).trans (hh ∅ 0 _ 0 (.inl rfl))
  apply le_trans _ (ho 0 0 0 (.inl rfl))
  exact mul_nonneg p.property.1 (sum_nonneg fun i _ => sum_nonneg fun a _ =>
    ite_nonneg (energy_nn h A S (n+1) 0 i 0 a) le_rfl)

end C710.NoBLE.Directed.Spatial.Cut.Strip
