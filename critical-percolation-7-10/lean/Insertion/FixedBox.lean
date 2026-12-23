module

public import Insertion.ClearCharge

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Use the previous-site bound at each possible target in a finite set, retaining the number of nonzero displacements. -/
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

namespace Fixed
variable {A : Finset Point} {H : Feed} {s d c : ℝ} {n : ℕ}

def trim (A : Finset Point) (H : Feed) : Feed :=
  fun i u b => if u ∈ A then H i u b else 0

def peak (n : ℕ) (c : ℝ) := c * (93/100 + 7/100*n)
def band (n : ℕ) (c : ℝ) := c * ((n+1:ℝ)*(n* (91/1000)))

theorem row (q : Response p A H s d c) (hz : ∀ i u, H i u u = 0)
    (B : Config) (u z : Point) :
    visit p A H B u z ≤ c * ∑ b ∈ A.erase u, T p (b-z) := by
  have he (b) (hb : b ∈ A) :
      (p:ℝ) * ∑ i, (if b = next i u then 0 else H i u b) ≤ c := by
    apply le_trans _ (q.old u b)
    unfold previous
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) p.property.1
    rw [sum_eq_single_of_mem b hb fun a _ ha => by simp [ha]]
    by_cases h : b = next i u <;> simp [h]
  unfold visit arrive
  rw [sum_comm]
  rw [← sum_subset (f:=fun b => ∑ i, if b = next i u then 0 else
    restricted p (B ∪ touch {next i u}) z b * H i u b) (erase_subset u A) (by
    intro b hb ht
    have heq : b = u := by by_contra hx; exact ht (mem_erase.mpr ⟨hx,hb⟩)
    simp [heq,hz])]
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun b hb => ?_
  rw [mul_comm c]
  apply le_trans _ (mul_le_mul_of_nonneg_left (he b (mem_erase.mp hb).2) (T_nn _ _))
  rw [mul_left_comm (T _ _)]
  refine mul_le_mul_of_nonneg_left ?_ p.property.1
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · simp
  exact mul_le_mul_of_nonneg_right (reach_T _ _ _ _) (q.nn i u b)

theorem mass (h : Zone p j) (D : Finset Point) (hd : D.card ≤ n) (z : Point) :
    ∑ b ∈ D, T p (b-z) ≤ 93/100 + 7/100*n := by
  have he (b : Point) : T p (b-z) ≤ 93/100*atom (b-z)+7/100 := by
    rw [K_delta]
    by_cases hb : b = z
    · norm_num [hb,atom,puncture]
    simp only [atom,ite_eq_right (sub_ne_zero.mpr hb),mul_zero,zero_add]
    exact (Toll.small h _).1
  have ht : ∑ b ∈ D, atom (b-z) ≤ (1:ℝ) := by
    simpa using Toll.trace_atom (f:=fun _ => 1) (fun _ => zero_le_one) D z
  apply (sum_le_sum fun b _ => he b).trans
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [ht,show (D.card:ℝ) ≤ n by exact_mod_cast hd]

theorem band_single (h : Zone p j) (D : Finset Point) (x : Point) :
    ∑ y ∈ D, puncture p y*T p (x-y) ≤ 91/1000 := by
  apply (open_full h.sub D x).trans
  by_cases he : x = 0
  · subst x
    rw [show puncture p 0 = 0 by simp [puncture]]
    linarith only [bubble_zero h]
  linarith only [(Toll.small h x).1,price_two_out h he]

theorem spread (h : Zone p j) (q : Response p A H s d c) (hz : ∀ i u, H i u u = 0)
    (hn : A.card ≤ n+1) : Nonempty (SpreadCost p A (trim A H) (peak n c) (band n c)) := by
  let f := fun x u => ∑ b ∈ A.erase u, T p (x-(u-b))
  have hf (x u) : 0 ≤ f x u := sum_nonneg fun _ _ => T_nn _ _
  have hc := q.cp
  have ht : 0 ≤ peak n c := by unfold peak; positivity
  have hu (u) (ha : u ∈ A) : (A.erase u).card ≤ n := by rw [card_erase_of_mem ha]; omega
  refine ⟨⟨fun x => min (peak n c) (c*∑ u ∈ A, f x u), fun x =>
    le_min ht (mul_nonneg hc (sum_nonneg fun _ _ => hf _ _)),fun _ => min_le_left _ _,?_,?_⟩⟩
  · intro D x
    apply (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_right _ _)
      (puncture_nn p y)).trans
    simp only [mul_left_comm (puncture p _) c,← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc
    simp only [f,mul_sum]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ (n:ℝ)+1 by
      exact_mod_cast hn) (by positivity : (0:ℝ) ≤ (n:ℝ)*(91/1000)))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun u ha => ?_
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show ((A.erase u).card:ℝ) ≤ n by
      exact_mod_cast hu u ha) (by norm_num : (0:ℝ) ≤ 91/1000))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun b _ => ?_
    simp only [sub_right_comm x _ (u-b)]
    exact band_single h D _
  intro B u z
  by_cases ha : u ∈ A
  · have hh : visit p A (trim A H) B u z = visit p A H B u z := by simp [visit,arrive,trim,ha]
    rw [hh]
    apply (row q hz B u z).trans
    refine le_min (mul_le_mul_of_nonneg_left (mass h _ (hu u ha) z) hc) ?_
    apply mul_le_mul_of_nonneg_left _ hc
    apply le_trans _ (single_le_sum (s:=A) (f:=f (u-z)) (fun _ _ => hf _ _) ha)
    simp only [f,show ∀ b, u-z-(u-b)=b-z from fun _ => by abel,le_refl]
  have hh : visit p A (trim A H) B u z = 0 := by simp [visit,arrive,trim,ha]
  rw [hh]
  exact le_min ht (mul_nonneg hc (sum_nonneg fun _ _ => hf _ _))

end Fixed

end C710.NoBLE.Directed.Spatial.Cut.Strip
