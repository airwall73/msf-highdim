module

public import Insertion.LocalExit
public import Insertion.LocalShell

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Keep the fourth convolution inside the direction average for the exterior translations. -/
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

theorem from_block {f : Test} (D : Finset Point) (n : ℕ) (r w : Point)
    (hb : ∀ x, ∑ a ∈ D, f a * kernel p r w (x-a) ≤ block p r w n x) :
    ∑ a ∈ D, f a * shell p r w a ≤ adj (block p r w n) (r-w)/20 := by
  have hh := sum_le_sum (s:=univ) fun i _ => hb (r-w-edge i)
  rw [sum_comm] at hh
  change (∑ a ∈ D, f a * ((∑ i, kernel p r w (r-w-a-edge i))/20)) ≤ _
  simp only [← mul_div_assoc,mul_sum,← sum_div,sub_right_comm (r-w) _ (edge _)]
  exact div_le_div_of_nonneg_right hh (by norm_num)

def firstSum (j : Fin 6) (r w : Point) :=
  if r = w then bigQ j + bigC j else costU j + 2*bigQ j + bigC j

def secondSum (j : Fin 6) (r w : Point) :=
  if r = w then bigC j + bigF j else bigQ j + 2*bigC j + bigF j

theorem shell_one (h : Zone p j) (hr : Strong p j) (D : Finset Point) (r w : Point) :
    ∑ a ∈ D, puncture p a * shell p r w a ≤ firstSum j r w := by
  apply (from_block D 1 r w (one h D r w)).trans
  obtain ⟨ha,hb,_⟩ := big_means h hr (r-w)
  by_cases hd : r = w
  · simp only [adj,block,firstSum,ite_eq_left hd,Nat.reduceAdd,sum_add_distrib] at ha hb ⊢
    linarith only [ha,hb]
  have hc := (adj_cost h hr (sub_ne_zero.mpr hd)).1
  have he : lineN p 1 = reduced p 1 := by
    funext x
    by_cases hx : x = 0 <;> simp [lineN,hx,reduce_one,puncture]
  rw [he] at hc
  simp only [adj,block,firstSum,ite_eq_right hd,Nat.reduceAdd,sum_add_distrib,← mul_sum] at ha hb hc ⊢
  linarith only [ha,hb,hc]

theorem shell_two (h : Zone p j) (hr : Strong p j) (D : Finset Point) (r w : Point) :
    ∑ a ∈ D, reduced p 2 a * shell p r w a ≤ secondSum j r w := by
  apply (from_block D 2 r w (two h D r w)).trans
  obtain ⟨ha,hb,hc⟩ := big_means h hr (r-w)
  by_cases hd : r = w
  · simp only [adj,block,secondSum,ite_eq_left hd,Nat.reduceAdd,sum_add_distrib] at hb hc ⊢
    linarith only [hb,hc]
  simp only [adj,block,secondSum,ite_eq_right hd,Nat.reduceAdd,sum_add_distrib,← mul_sum] at ha hb hc ⊢
  linarith only [ha,hb,hc]

end Local

end C710.NoBLE.Directed.Spatial.Cut.Strip
