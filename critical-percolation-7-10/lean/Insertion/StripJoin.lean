module

public import Insertion.StripLinear

@[expose] public section


/-! C09–C15, M13 (1091–1128, 1556). Join the two exposed prefixes
across their different first bonds. Move the join one step at a time,
so that the resulting single walk never reverses at the join. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def cross (n m : ℕ) (f g : Test) (x : Point) :=
  ∑ i, col n i f x * run (m+1) (rev i) g x

theorem cross_swap (n m : ℕ) (f g : Test) : cross n m f g = cross m n g f := by
  ext x
  simp only [cross,run,twice,mul_sum]
  have he (i : Dir) (a : Dir → ℝ) : (∑ j ∈ univ.erase i, a j) = ∑ j, if i ≠ j then a j else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp [ne_comm]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [col,ne_comm,mul_comm]

theorem gather {a b : Dir → Test} (s : Finset Point)
    (h : ∀ i x, a i x = b i (x-edge i)) (hn : ∀ i, 0 ≤ b i) :
    ∃ t : Finset Point, ∑ x ∈ s, ∑ i, a i x ≤ ∑ x ∈ t, ∑ i, b i x := by
  let d (i : Dir) := s.map (Equiv.subRight (edge i)).toEmbedding
  refine ⟨univ.biUnion d,?_⟩
  rw [sum_comm,sum_comm (s:=univ.biUnion d)]
  refine sum_le_sum fun i _ => ?_
  have he : (∑ x ∈ s, a i x) = ∑ x ∈ d i, b i x := by simp [d,sum_map,h]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem d (mem_univ i))
    (fun x _ _ => hn i x)

variable {f g F : Test}

theorem joined (hf : 0 ≤ f) (hg : 0 ≤ g) (h : ∀ s : Finset Point, ∀ y,
    ∑ x ∈ s, f x * g (x+y) ≤ F y) (s : Finset Point) (n m : ℕ) :
    ∑ x ∈ s, cross n m f g x ≤ nb (n+m+2) F 0 := by
  induction n generalizing m s with
  | zero =>
    obtain ⟨t,ht⟩ := gather (a:=fun i x => col 0 i f x * run (m+1) (rev i) g x)
      (b:=fun i x => f x * col (m+1) (rev i) g x) s
      (fun i x => by simp [col,run]) (fun i x => mul_nonneg (hf _) (run_nn hg _ _ _))
    apply ht.trans
    have he (x : Point) : (∑ i, f x * col (m+1) (rev i) g x) = f x * nb (m+2) g x := by
      rw [← mul_sum,nb_succ]
      exact congrArg (f x * ·) (Equiv.sum_comp flip (fun i => col (m+1) i g x))
    simpa only [he,zero_add,add_zero] using (show (∑ x ∈ t, f x * nb (m+2) g (x+0)) ≤
        nb (m+2) F 0 from nb_pair (h t) _ _)
  | succ n ih =>
    obtain ⟨t,ht⟩ := gather (a:=fun i x => col (n+1) i f x * run (m+1) (rev i) g x)
      (b:=fun i x => col (m+1) (rev i) g x * run (n+1) i f x) s
      (fun i x => by simp [col,mul_comm])
      (fun i x => mul_nonneg (run_nn hg _ _ _) (run_nn hf _ _ _))
    apply ht.trans
    have he (x : Point) : (∑ i, col (m+1) (rev i) g x * run (n+1) i f x) = cross (m+1) n g f x := by
      simpa only [cross,show ∀ i, flip i = rev i from fun _ => rfl,twice] using
        (Equiv.sum_comp flip (fun i => col (m+1) i g x * run (n+1) (rev i) f x))
    simp only [he,cross_swap (m+1) n,show n+1+m+2 = n+(m+1)+2 by omega]
    exact ih _ _

end C710.NoBLE.Directed.Spatial.Cut.Strip
