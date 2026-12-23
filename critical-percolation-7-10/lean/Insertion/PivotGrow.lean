module

public import Insertion.PivotTransport

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Enlarge the domain and the observation set of the actual feed. Its largest directional diagonal is controlled by one full visit. -/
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

namespace Pivot

variable {A S D E : Finset Point}

theorem grow (h : Zone p j) (hd : A ⊆ D) (he : S ⊆ E) (n : ℕ) :
    massAtEnd p A S n ≤ massAtEnd p D E n := by
  induction n with
  | zero =>
    intro i r a
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun y => output p D 0 y i r a * 1)
      he fun y _ _ => mul_nonneg (output_nn h _ _ _ _ _ _) zero_le_one)
    exact le_rfl
  | succ n ih =>
    rw [massAtEnd_succ,massAtEnd_succ]
    apply (next_le h A ih).trans
    intro i r a
    let f := fun k u b => body p i r a k u b * massAtEnd p D E n k u b
    have hf (k u b) : 0 ≤ f k u b := mul_nonneg (weights_nn h _ _ _ _ _)
      (massAtEnd_nn h D E n k u b)
    change (∑ k, ∑ u ∈ A, ∑ b ∈ A, f k u b) ≤ ∑ k, ∑ u ∈ D, ∑ b ∈ D, f k u b
    refine sum_le_sum fun k _ => ?_
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun u => ∑ b ∈ D, f k u b)
      hd fun u _ _ => sum_nonneg fun b _ => hf k u b)
    exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg hd fun b _ _ => hf k u b

def inbound (p : unitInterval) (A S : Finset Point) (n : ℕ) (u : Point) (i : Dir) :=
  arrive p A (impulse p A (massAtEnd p A S n) u A A) ∅ u u i

theorem grows (h : Zone p j) (hd : A ⊆ D) (he : S ⊆ E) (n : ℕ) (u : Point) (i : Dir) :
    inbound p A S n u i ≤ inbound p D E n u i := by
  apply (box_arrival h (massAtEnd_nn h A S n) hd hd hd u u u i).trans
  have hf : massAtEnd p A S n ≤ scaled 1 (massAtEnd p D E n) :=
    fun k r a => by simpa only [scaled,one_mul] using grow h hd he n k r a
  unfold inbound
  rw [leg_unfold,leg_unfold]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (res_nn _ _ _ _)
  simpa only [scaled,one_mul] using impulse_le_scaled (A:=D) h hf u D D i u a

theorem average (h : Zone p j) (n : ℕ) (A S : Finset Point) (u : Point) (i : Dir) :
    ∃ D E, 20*inbound p A S n u i ≤ ∑ k, inbound p D E n u k := by
  let F := fun B : Finset Point => B.map (act i u).symm.toEmbedding
  have hf (B) : carry i u (F B) = B := by ext a; simp [carry,F]
  let U := fun B => univ.biUnion fun k => carry k u (F B)
  have hk (B) (k : Dir) : carry k u (F B) ⊆ U B :=
    fun _ hv => mem_biUnion.mpr ⟨k,mem_univ _,hv⟩
  have hb (k) : inbound p (carry k u (F A)) (carry k u (F S)) n u k =
      inbound p (F A) (F S) n u firstDir := (travels p k u (F A) (F S) n).diagonal p (F A)
  have hi := hb i
  rw [hf,hf] at hi
  refine ⟨U A,U S,?_⟩
  have ht := sum_le_sum (s:=univ) fun k _ =>
    le_trans (le_of_eq (hi.trans (hb k).symm)) (grows h (hk A k) (hk S k) n u k)
  rwa [sum_const,nsmul_eq_mul,dir_count] at ht

end Pivot

end C710.NoBLE.Directed.Spatial.Cut.Strip
