module

public import Insertion.CutParity

@[expose] public section


/-! M19, M24. Spatial moments of each parity, with and without
the directed shift of the endpoint (lines 1571–1577, 1586–1592). -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative

variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def rootF (hp : p < pc nnSteps) (n : ℕ) := (actual hp n).xi
def branchF (hp : p < pc nnSteps) (i : Dir) (n : ℕ) := (actual hp n).directed i
def ev (hp : p < pc nnSteps) := component true (rootF hp)
def odd (hp : p < pc nnSteps) := component false (rootF hp)

def majorPart {a : ℝ} (f : ℕ → K) (h : Bound f a) (b : Bool) : K :=
  ⟨component b f, (positiveSum f h).sum.of_nonneg_of_le (component_nn _ _) fun x => by
    rw [← component_add]; cases b
    · exact le_add_of_nonneg_left (component_nn _ _ _)
    exact le_add_of_nonneg_right (component_nn _ _ _)⟩

def sideCost (j : Fin 6) (b : Bool) : Figures :=
  ⟨partialCap j 0 b,partialCap j 1 b,partialCap j 2 b,partialCap j 4 b,partialCap j 3 b⟩

theorem Column.rotate {k : Fin 5} {w v : Point → ℝ} (i : Dir)
    (h : Column j k (fun n => (actual hp n).directed firstDir) w)
    (he : ∀ x, v ((align i).a x) = w x) :
    Column j k (fun n => (actual hp n).directed i) v := by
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
  exact ⟨fun s => (ht 0 s).trans_le (h.zero _),fun s => (ht 1 s).trans_le (h.one _),
    fun n s => (ht (n+2) s).trans_le (h.later n _)⟩


variable {a : ℝ} {f : ℕ → K} {i : Fin 5} {w : Point → ℝ}

theorem component_size (h : Bound f a) (s : Column j i f (fun _ => 1)) (b : Bool) :
    (majorPart f h b).size ≤ partialCap j i b := by
  apply (majorPart f h b).sum.abs.tsum_le_of_sum_le
  intro t
  simpa only [majorPart,abs_of_nonneg (component_nn _ _ _),mul_one] using component_le s h b t

theorem component_weight (h : Bound f a) (s : Column j i f w) (b : Bool) (t : Finset Point) :
    ∑ x ∈ t, |(majorPart f h b).fn x| * w x ≤ partialCap j i b := by
  simpa only [majorPart,abs_of_nonneg (component_nn _ _ _)] using component_le s h b t

variable (t : FiveTests hp j)

def rootPart (t : FiveTests hp j) (b : Bool) := majorPart (rootF hp) t.root.sample.mass b
def dirPart (t : FiveTests hp j) (b : Bool) (i : Dir) :=
  majorPart (branchF hp i) (t.axis.diagrams.branch i).mass b

theorem root_charge (b : Bool) :
    Charge (rootPart t b) (sideCost j b).X (sideCost j b).X' :=
  ⟨component_size _ t.root _,component_weight _ t.square _⟩

theorem dir_charge (b : Bool) :
    Both (dirPart t b) (sideCost j b).I (sideCost j b).I₀ (sideCost j b).Ie := by
  have hm (i : Dir) : (dirPart t b i).size ≤ (sideCost j b).I :=
    component_size _ (t.branch.rotate i (v:=fun _ => 1) (fun _ => rfl)) _
  constructor
  · exact fun i => ⟨hm i,component_weight _ (t.origin.rotate i (v:=fun x => euclidean x^2)
      fun x => congrArg (· ^ 2) (rotation_length i x)) _⟩
  intro i
  refine ⟨by rw [K.size_push]; exact hm i,fun s => ?_⟩
  have he (x) : displaced i ((align i).a x) = displaced firstDir x := by
    have hu := (align i).aligned firstDir
    rw [maps_first] at hu
    rw [displaced,displaced,hu,← map_sub,rotation_length]
  have hc := component_weight (t.axis.diagrams.branch i).mass (t.edgeSquare.rotate i he) b
    (s.map (Equiv.subRight (edge (rev i))).toEmbedding)
  rw [sum_map] at hc
  apply le_trans _ hc
  exact le_of_eq (sum_congr rfl fun x _ => by
    change _ = |(dirPart t b i).fn (x-edge (rev i))| * euclidean (x-edge (rev i)-edge i)^2
    simp [K.push])


end C710.NoBLE.Directed.Spatial.Cut
