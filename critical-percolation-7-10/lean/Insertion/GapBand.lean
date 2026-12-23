module

public import Insertion.GapMeans
public import Insertion.GapLayers

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Bound an average at both depths after summing a finite set of translates. -/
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

def Band (f : ℕ → Test) (b : ℝ) :=
  ∀ x, adj (f 1) x + adj (f 2) x ≤ 20*b

variable {f g : ℕ → Test} {a b c : ℝ}

theorem Band.add (hf : Band f a) (hg : Band g b) :
    Band (fun n x => f n x + g n x) (a+b) := by
  intro x
  have h := add_le_add (hf x) (hg x)
  simp only [adj,sum_add_distrib] at h ⊢
  linarith only [h]

theorem Band.scale (hf : Band f a) (hb : 0 ≤ b) :
    Band (fun n x => b*f n x) (b*a) := by
  intro x
  have h := mul_le_mul_of_nonneg_left (hf x) hb
  simp only [adj,← mul_sum] at h ⊢
  linarith only [h]

theorem Band.shifts (hf : Band f a) (ha : 0 ≤ a) (D : Finset Point) {w : Test}
    (hw : 0 ≤ w) (hb : ∑ y ∈ D, w y ≤ b) :
    Band (fun n x => ∑ y ∈ D, w y * f n (x-y)) (b*a) := by
  intro x
  have he (m : ℕ) :
      adj (fun x => ∑ y ∈ D, w y * f m (x-y)) x = ∑ y ∈ D, w y * adj (f m) (x-y) := by
    rw [adj,sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [adj,mul_sum]
    exact sum_congr rfl fun i _ => by rw [sub_right_comm]
  change adj (fun x => ∑ y ∈ D, w y * f 1 (x-y)) x +
    adj (fun x => ∑ y ∈ D, w y * f 2 (x-y)) x ≤ _
  rw [he,he,← sum_add_distrib]
  apply (sum_le_sum (s:=D) fun y _ => show w y*adj (f 1) (x-y)+w y*adj (f 2) (x-y) ≤
    w y*(20*a) by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hf _) (hw y)).trans
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) ha)).trans_eq (by ring)

def bandOne (j : Fin 6) := bigQ j + bigC j
def bandTwo (j : Fin 6) := bigC j + bigF j
def bandPlus (j : Fin 6) := 7/100 + 2*bigQ j + bigC j

theorem bands (h : Zone p j) (hr : Strong p j) :
    Band (pile p 1) (bandOne j) ∧ Band (pile p 2) (bandTwo j) ∧ Band (plusPile p) (bandPlus j) := by
  have ht (x : Point) : adj (puncture p) x ≤ 20*(7/100) := by
    have he (y) : puncture p y ≤ 7/100 := by
      by_cases hy : y = 0
      · norm_num [puncture,hy]
      rw [puncture,ite_eq_right hy]
      exact h.win.small 0 _ (Ne.symm hy)
    apply (sum_le_sum (s:=univ) fun i _ => he (x-edge i)).trans
    norm_num [sum_const,nsmul_eq_mul,dir_count]
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [bandOne,mul_add]
    exact add_le_add (big_means h hr x).1 (big_means h hr x).2.1
  · rw [bandTwo,mul_add]
    exact add_le_add (big_means h hr x).2.1 (big_means h hr x).2.2
  obtain ⟨ha,hb,_⟩ := big_means h hr x
  have hc := ht x
  simp only [plusPile,Nat.add_zero,Nat.reduceAdd,reduce_one,bandPlus,adj,sum_add_distrib] at ha hb hc ⊢
  linarith only [ha,hb,hc]

end C710.NoBLE.Directed.Spatial.Cut.Strip
