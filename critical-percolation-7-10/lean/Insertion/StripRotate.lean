module

public import Insertion.StripInside
public import Insertion.StripSix

@[expose] public section


/-! M14–M16 (1558–1569). Exchange the two deleted-vertex factors
to move the weight. Average over directions only after this exchange. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

theorem rotate (p : unitInterval) (g : Motion) (i : Dir) (x : Point) :
    bridge p (g.dir i) (g.a x) = bridge p i x := by
  have hr (a b : Point) : (law p).real (removed (g.a a) (g.a b) (g.a x)) =
      (law p).real (removed a b x) :=
    g.prob p _ _ fun w => ((g.rel w).diff (g.one b).incident).conn a x
  have hh := hr (edge i) 0
  have hk := hr 0 (edge i)
  rw [map_zero] at hh hk
  rw [bridge,right,left,g.aligned,hh,hk]
  rfl

theorem averaged (s : Finset Point) (f : Dir → Test) (h : ∀ i, 0 ≤ f i)
    (ht : ∀ i x, f i ((align i).a x) = f firstDir x) :
    ∃ t : Finset Point, 20*∑ x ∈ s, f firstDir x ≤ ∑ x ∈ t, ∑ i, f i x := by
  let D := fun i => s.map (align i).a.toEquiv.toEmbedding
  let t := univ.biUnion D
  refine ⟨t,?_⟩
  rw [sum_comm (s:=t)]
  have he : 20 * ∑ x ∈ s, f firstDir x = ∑ _ : Dir, ∑ x ∈ s, f firstDir x := by
    norm_num [Dir]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  have hi : D i ⊆ t := subset_biUnion_of_mem D (mem_univ _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi fun x _ _ => h i x)
  rw [show D i = s.map (align i).a.toEquiv.toEmbedding from rfl,sum_map]
  exact le_of_eq (sum_congr rfl fun x _ => (ht i x).symm)

theorem turn (p : unitInterval) (s : Finset Point) :
    ∃ t : Finset Point, 20*∑ x ∈ s, bridge p firstDir x * displaced firstDir x ≤
      ∑ x ∈ t, (∑ i, bridge p i x)*R x := by
  obtain ⟨r,hr⟩ := averaged s (fun i x => bridge p i x * displaced i x)
    (fun i x => mul_nonneg (bridge_nn _ _ _) (sq_nonneg _)) (by
      intro i x
      have h := rotate p (align i) firstDir x
      rw [maps_first] at h
      rw [h,displaced,displaced,show edge i = (align i).a (edge firstDir) by
        rw [← Motion.aligned,maps_first],← map_sub,rotation_length])
  obtain ⟨t,ht⟩ := gather (a:=fun i x => bridge p i x * displaced i x)
    (b:=fun i x => bridge p (rev i) x * R x) r
    (fun i x => by rw [at_reverse]; rfl)
    (fun i x => mul_nonneg (bridge_nn _ _ _) (sq_nonneg _))
  refine ⟨t,(hr.trans ht).trans_eq (sum_congr rfl fun x _ => ?_)⟩
  rw [← sum_mul]
  exact congrArg (· * R x) (Equiv.sum_comp flip (fun i => bridge p i x))
end C710.NoBLE.Directed.Spatial.Cut.Strip
