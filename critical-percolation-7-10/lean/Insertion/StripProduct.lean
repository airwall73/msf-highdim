module

public import Insertion.StripCore
public import Insertion.StripMarked

@[expose] public section


/-! M14–M16 (1558–1569). Convolve the independent arms with the
order-zero double event, including its unit atom. The inner kernel
is even, so the mixed term of the squared length sums to zero. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def B (hp : p < pc nnSteps) (i : Dir) : K := ⟨bridge p i,bridge_sum hp i⟩
def allB (hp : p < pc nnSteps) := K.collect univ (B hp)

theorem basic_eq (hp : p < pc nnSteps) (x : Point) : (Gate.basic hp).fn x = X p root x :=
  Batch.single_stop _ _ _

def payment (hp : p < pc nnSteps) (i : Dir) := ((B hp i).prod (Gate.basic hp)).fn

theorem pay_eq (hp : p < pc nnSteps) (i : Dir) (y : Point) :
    payment hp i y = ∑' a, bridge p i a * X p root (y-a) := by
  simp_rw [← basic_eq hp]
  rfl

theorem pay_nn (hp : p < pc nnSteps) (i : Dir) : 0 ≤ payment hp i := by
  intro y
  rw [pay_eq]
  exact tsum_nonneg fun _ => mul_nonneg (bridge_nn p i _) measureReal_nonneg

theorem pay_reverse (hp : p < pc nnSteps) (i : Dir) (y : Point) :
    payment hp (rev i) (y-edge i) = payment hp i y := by
  rw [pay_eq,pay_eq,← (Equiv.subRight (edge i)).tsum_eq
    (fun a => bridge p (rev i) a * X p root (y-edge i-a))]
  exact tsum_congr fun a => by simp [at_reverse]

theorem pay_rotate (hp : p < pc nnSteps) (i : Dir) (y : Point) :
    payment hp i ((align i).a y) = payment hp firstDir y := by
  let g := align i
  rw [pay_eq,pay_eq,← g.a.toEquiv.tsum_eq
    (fun a => bridge p i a * X p root (g.a y-a))]
  refine tsum_congr fun a => ?_
  have ht := rotate p g firstDir a
  rw [show g.dir firstDir = i from maps_first i] at ht
  change bridge p i (g.a a) * X p root (g.a y-g.a a) = _
  rw [ht,← map_sub,g.root_node.stopped]

theorem pay_sum (hp : p < pc nnSteps) (x : Point) :
    (∑ i, payment hp i x) = ((allB hp).prod (Gate.basic hp)).fn x := by
  have hs := hasSum_sum (s:=univ) fun i _ => (conv_sum (B hp i) (Gate.basic hp) x).hasSum
  change (∑ i, ∑' y, (B hp i).fn y * (Gate.basic hp).fn (x-y)) = _
  rw [← hs.tsum_eq]
  exact tsum_congr fun a => by rw [← sum_mul]; rfl

theorem pay_charge (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : Window p) (hd : u0 p ≤ Gate.detourPrice j)
    (hc : weights p 0 ≤ ENNReal.ofReal (weightCap j)) :
    Charge (allB hp) (coreMass j) (coreSquare j) := by
  have ht := bridge_bound hp h hu hf hw hd hc
  have hn (x) : 0 ≤ (allB hp).fn x := sum_nonneg (s:=univ) fun i _ => bridge_nn p i x
  constructor
  · apply (allB hp).sum.abs.tsum_le_of_sum_le
    intro s
    simp only [fun x => abs_of_nonneg (hn x)]
    exact (ht s).1.trans (fit_mass j)
  intro s
  simp only [fun x => abs_of_nonneg (hn x)]
  exact (ht s).2.trans (fit_square j)
end C710.NoBLE.Directed.Spatial.Cut.Strip
