module

public import Insertion.CutDiagrams

@[expose] public section


/-! M14–M19, lines 1558–1577. One directed set of diagram comparisons suffices. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial
open Orbit Numeric Finset MeasureTheory Lace

namespace Cut
open Percolation SimpleGraph

open Continuation.Derivative

abbrev firstDir : Dir := (false,0)

def align (i : Dir) : Motion := Motion.signed (Equiv.swap i.2 0) (fun _ => i.1)

theorem maps_first (i : Dir) : (align i).dir firstDir = i := by
  apply edge_inj
  rw [Motion.aligned]
  let σ := Equiv.swap i.2 0
  change signedPerm σ (fun _ => i.1) axis0 = edge i
  ext j
  have he : σ j = 0 ↔ j = i.2 := by
    rw [← σ.injective.eq_iff (a:=j) (b:=i.2),show σ i.2 = 0 from Equiv.swap_apply_left _ _]
  cases b : i.1 <;> simp [signedPerm,axis0,he,b,edge,Pi.single_apply]
  split <;> simp

theorem rotation_length (i : Dir) (x : Point) : euclidean ((align i).a x) = euclidean x := by
  let σ := Equiv.swap i.2 0
  change euclidean (signedPerm σ (fun _ => i.1) x) = _
  unfold euclidean
  congr 1
  refine (sum_congr rfl (g := fun j => (x (σ j):ℝ)^2) ?_).trans
    (Equiv.sum_comp σ (fun j => (x j:ℝ)^2))
  intro j _
  cases i.1 <;> simp [signedPerm]

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6} {d : Figures}

theorem Sample.rotate {k : Fin 5} {a : ℝ} {w v : Point → ℝ} (i : Dir)
    (h : Sample j k (fun n => (actual hp n).directed firstDir) w a)
    (he : ∀ x, v ((align i).a x) = w x) :
    Sample j k (fun n => (actual hp n).directed i) v a := by
  let g := align i
  have ht (n : ℕ) (s : Finset Point) :
      (∑ x ∈ s, |((actual hp n).directed i).fn x| * v x) =
      ∑ x ∈ s.map g.a.symm.toEquiv.toEmbedding,
        |((actual hp n).directed firstDir).fn x| * w x := by
    rw [sum_map]
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨y,rfl⟩ := g.a.surjective x
    have h' := (g.rotates hp n).directed firstDir y
    rw [show g.dir firstDir = i from maps_first i] at h'
    change |((actual hp n).directed i).fn (g.a y)| * v (g.a y) =
      |((actual hp n).directed firstDir).fn (g.a.symm (g.a y))| * w (g.a.symm (g.a y))
    rw [g.a.symm_apply_apply,h',show v (g.a y) = w y from he y]
  obtain ⟨b,c,hb,hc,hs⟩ := h.first
  exact ⟨⟨b,c,fun s => (ht 0 s).trans_le (hb _),fun s => (ht 1 s).trans_le (hc _),hs⟩,
    fun n s => (ht (n+2) s).trans_le (h.later n _)⟩

/-- Open stopped-event comparisons, lines 1558–1577. Use the positive
first coordinate direction for all three directed columns. -/
structure AxisTests (hp : p < pc nnSteps) (j : Fin 6) (d : Figures) : Prop where
  root : Sample j 0 (fun n => (actual hp n).xi) (fun _ => 1) d.X
  branch : Sample j 1 (fun n => (actual hp n).directed firstDir) (fun _ => 1) d.I
  square : Sample j 2 (fun n => (actual hp n).xi) (fun x => euclidean x^2) d.X'
  edgeSquare : Sample j 3 (fun n => (actual hp n).directed firstDir) (displaced firstDir) d.Ie
  origin : Sample j 4 (fun n => (actual hp n).directed firstDir) (fun x => euclidean x^2) d.I₀
  rootCap : d.X ≤ 11/400 + Finite.matrixTotal (Finite.totals j) 0
  branchCap : d.I ≤ 29/5000 + Finite.matrixTotal (Finite.totals j) 1
  pos : 0 < d.I

theorem AxisTests.diagrams (h : AxisTests hp j d) : Diagrams hp j d := by
  refine ⟨h.root,fun i => h.branch.rotate i (fun _ => rfl),h.square,fun i =>
    h.edgeSquare.rotate i ?_,fun i => h.origin.rotate i (fun x => congrArg (· ^ 2)
      (rotation_length i x)),h.rootCap,h.branchCap,h.pos⟩
  intro x
  have he := (align i).aligned firstDir
  rw [maps_first] at he
  rw [displaced,displaced,he,← map_sub,rotation_length]

end Cut

end C710.NoBLE.Directed.Spatial
