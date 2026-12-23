module

public import Insertion.ChainEnd

@[expose] public section


/-! M17–M19 (1159–1205, 1571–1575). A single positive
transition on the finite truncation, with the squared length
of the change of marked site paid once. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

theorem bend (k : ℝ) (y b a : Point) :
    k * R (y-a) ≤ (k+1)*(R (y-b)+k*R (b-a)) := by
  simp only [R,euclidean,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Pi.sub_apply,Int.cast_sub,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (((y i:ℝ)-b i)-k*((b i:ℝ)-a i))]

def transfer (A : Finset Point) (w F : Feed) :=
  ∑ i, ∑ u ∈ A, ∑ b ∈ A, w i u b * F i u b

def raised (a : Point) (F : Feed) : Feed := fun i u b => R (b-a)*F i u b

def combineCost (a : Point) (F G : Feed) : Feed := fun i u b => G i u b + raised a F i u b

def output (p : unitInterval) (A : Finset Point) (n : ℕ) (y : Point) : Feed :=
  fun i u b => products p A n (incoming i u) b y

theorem weights_nn (h : Zone p j) (q : Node) (a : Point) : 0 ≤ upperLink p q a := by
  intro i u b
  exact (link_nn p q a i u b).trans (link_le h.sub h.half _ _ _ _ _)

theorem output_nn (h : Zone p j) (A : Finset Point) (n : ℕ) (y : Point) :
    0 ≤ output p A n y := by
  intro i u b
  exact (propagate_nn _ _ _ _ _ _).trans (products_le h.sub h.half _ _ _ _ _)

theorem transfer_mono {A : Finset Point} {F G w : Feed} (hw : 0 ≤ w)
    (ht : ∀ i, ∀ u ∈ A, ∀ b ∈ A, F i u b ≤ G i u b) :
    transfer A w F ≤ transfer A w G :=
  sum_le_sum fun i _ => sum_le_sum fun u hu => sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (ht i u hu b hb) (hw i u b)

theorem transfer_factor (A : Finset Point) (w F : Feed) (k : ℝ) :
    transfer A w (fun i u b => k * F i u b) = k * transfer A w F := by
  simp only [transfer,mul_sum,mul_left_comm k]

theorem transfer_add (A : Finset Point) (w F G : Feed) :
    transfer A w (fun i u b => F i u b + G i u b) = transfer A w F + transfer A w G := by
  simp only [transfer,mul_add,sum_add_distrib]

theorem transfer_sum (A s : Finset Point) (w : Feed) (F : Point → Feed) (r : Point → ℝ) :
    ∑ y ∈ s, transfer A w (F y) * r y =
      transfer A w (fun i u b => ∑ y ∈ s, F y i u b * r y) := by
  simp only [transfer,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_comm

def controlled (p : unitInterval) (A : Finset Point) (n : ℕ) (F G : Feed) :=
  ∀ s : Finset Point, ∀ i, ∀ u ∈ A, ∀ b ∈ A,
    (∑ y ∈ s, output p A n y i u b * 1) ≤ F i u b ∧
    (∑ y ∈ s, output p A n y i u b * R (y-b)) ≤ ((n:ℝ)+1)*G i u b

theorem end_control (h : Zone p j) (A : Finset Point) :
    controlled p A 0 (massEnd p j) (traceEnd p j) := by
  intro s i u _ b _
  simp only [Nat.cast_zero,zero_add,one_mul,mul_one]
  exact chain_end h s i u b

theorem push_control (h : Zone p j) {A : Finset Point} {n : ℕ} {F G w : Feed}
    (hc : controlled p A n F G) (hw : 0 ≤ w) (s : Finset Point) (a : Point) :
    (∑ y ∈ s, transfer A w (output p A n y) * 1) ≤ transfer A w F ∧
    (∑ y ∈ s, transfer A w (output p A n y) * R (y-a)) ≤
      ((n:ℝ)+2) * transfer A w (combineCost a F G) := by
  rw [transfer_sum,transfer_sum]
  refine ⟨transfer_mono hw (fun i u hu b hb => (hc s i u hu b hb).1),?_⟩
  rw [← transfer_factor]
  apply transfer_mono hw
  intro i u hu b hb
  let k : ℝ := (n:ℝ)+1
  let f := fun y => output p A n y i u b
  have hk : 0 < k := by unfold k; positivity
  have ht : k*(∑ y ∈ s, f y * R (y-a)) ≤
      (k+1)*((∑ y ∈ s, f y * R (y-b)) + k*R (b-a)*(∑ y ∈ s, f y * 1)) := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun y _ => by
      have hn : 0 ≤ f y := output_nn h _ _ _ i u b
      linarith only [mul_le_mul_of_nonneg_left (bend k y b a) hn]
  obtain ⟨hm,ht'⟩ := hc s i u hu b hb
  have hu' := mul_le_mul_of_nonneg_left (add_le_add ht'
    (mul_le_mul_of_nonneg_left hm (mul_nonneg hk.le (R_nn (b-a))))) (by positivity : 0 ≤ k+1)
  apply le_of_mul_le_mul_left _ hk
  apply (ht.trans hu').trans_eq
  unfold combineCost raised k
  ring

end C710.NoBLE.Directed.Spatial.Cut.Strip
