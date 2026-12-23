module

public import Insertion.QuotaLift

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). The two fixed charge tests imply the required normalized energy bounds independently of the order. -/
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

theorem fits.propagate {x y : ℝ} (hf : fits j x y) (n : ℕ) :
    quota j n*x + decay j n*recurring j ≤ quota j (n+1)*y := by
  have hi : 0 ≤ increment j := by unfold increment; positivity
  have hu := mul_le_mul_of_nonneg_left hf.1 (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hi)
  have hh : (principal j+(n:ℝ)*increment j)*x + recurring j ≤
      (principal j+((n:ℝ)+1)*increment j)*(rho j:ℝ)*y := by linarith only [hu,hf.2]
  unfold quota
  rw [Nat.cast_succ,show decay j (n+1) = decay j n*(rho j:ℝ) from pow_succ _ _]
  linarith only [mul_le_mul_of_nonneg_left hh (decay_nn j n)]

theorem quota_output (h : Zone p j) (hw : pinned p j) (hr : Strong p j)
    (ha : avgBound p j) (S : Finset Point) (n : ℕ) :
    Charges p A (massEnd p j) (3/1000) (3/1000) (3/1000) →
    Charges p A (steady p j) (recurring j) (recurring j) (recurring j) →
    Travel p A S (n+1) (quota j n) (quota j n*(106/100)) (quota j n*(58/100)) ∧
      atPivot p A S (n+1) (quota j n) := by
  intro h₀ h₁
  induction n with
  | zero =>
    have hh : massAtEnd p A S 0 ≤ scaled 1 (massEnd p j) := by
      intro i u b
      simpa only [scaled,one_mul] using end_dom h A S i u b
    have hi := h₀.reduce h zero_le_one hh
    simp only [one_mul] at hi
    obtain ⟨a,b,c⟩ := entry_fits j
    rw [show quota j 0 = principal j by simp [quota,decay]]
    exact (terminal_visit h hw ha A S).1.fine_push h hw hr hi a b c
  | succ n ih =>
    have hi := h₁.reduce h (decay_nn j n) (steady_output h hw hr A n S)
    have he := fine_scale j (quota j n) 1 (106/100) (58/100)
    simp only [mul_one] at he
    obtain ⟨a,b,c⟩ := unit_fits j
    have hq := a.propagate n
    rw [mul_one] at hq
    apply ih.1.fine_push h hw hr hi
    · rw [he.1]
      exact hq
    · rw [he.2.1]
      exact b.propagate n
    rw [he.2.2]
    exact c.propagate n

end C710.NoBLE.Directed.Spatial.Cut.Strip
