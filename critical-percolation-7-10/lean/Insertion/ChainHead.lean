module

public import Insertion.ChainIter

@[expose] public section


/-! M17–M19 (1571–1575). Include the extra directed history
with its actual displacement. The initial comparison has only
three scalar inequalities for each of the two initial rows. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor

def outgoing (p : unitInterval) : Feed := fun i u b =>
  if u = 0 then (p:ℝ)*restricted p (touch {next i 0}) 0 b else upperLink p root 0 i u b

theorem outgoing_cap (h : Zone p j) (i : Dir) (u b : Point) :
    link p root 0 i u b ≤ outgoing p i u b := by
  rw [outgoing]
  split
  · subst u
    rw [link]
    simp only [show root.old = ∅ from rfl,ite_true]
    apply mul_le_mul_of_nonneg_left _ p.property.1
    refine measureReal_mono ?_
    rintro w ⟨ha,_⟩
    have h₁ := side_avoids ha.2.2.1 (ha.2.2.2.resolve_right (show b ∉ root.old from id))
    exact extend (Set.sdiff_subset_sdiff Set.Subset.rfl Set.subset_union_right) h₁
  exact link_le h.sub h.half _ _ _ _ _

def directRow (p : unitInterval) : Feed := fun i u b =>
  upperLink p (start firstDir) east i u b +
    if i = rev firstDir ∧ u = 0 then outgoing p i u b else 0

theorem outgoing_nn (h : Zone p j) : 0 ≤ outgoing p := fun i u b =>
  (link_nn p root 0 i u b).trans (outgoing_cap h _ _ _)

theorem direct_nn_row (h : Zone p j) : 0 ≤ directRow p := by
  intro i u b
  unfold directRow
  apply add_nonneg (weights_nn h _ _ _ _ _)
  split
  · exact outgoing_nn h _ _ _
  exact le_rfl

theorem root_as_transfer (h : Zone p j) (A : Finset Point) (n : ℕ) (y : Point) :
    rootCost p A n y ≤ transfer A (outgoing p) (output p A n y) := by
  rw [rootCost,propagate]
  exact sum_le_sum fun i _ => sum_le_sum fun u _ => sum_le_sum fun b _ =>
    mul_le_mul (outgoing_cap h _ _ _) (products_le h.sub h.half _ _ _ _ _)
      (propagate_nn _ _ _ _ _ _) (outgoing_nn h _ _ _)

theorem direct_as_transfer (h : Zone p j) {A : Finset Point} (hz : 0 ∈ A) (n : ℕ) (y : Point) :
    directedCost p A n firstDir y ≤ transfer A (directRow p) (output p A n y) := by
  simp only [transfer,directRow,add_mul,sum_add_distrib]
  apply add_le_add (products_le h.sub h.half A (n+1) (start firstDir) east y)
  rw [sum_eq_single_of_mem (rev firstDir) (mem_univ _)
    (fun i _ hi => by simp [hi])]
  simp only [true_and,ite_mul,zero_mul]
  conv_rhs => rw [sum_eq_single_of_mem 0 hz (fun u _ hu => by simp [hu])]
  simp only [ite_true]
  exact sum_le_sum fun b _ =>
    mul_le_mul (outgoing_cap h _ _ _) (products_le h.sub h.half _ _ _ _ _)
      (propagate_nn _ _ _ _ _ _) (outgoing_nn h _ _ _)

def frontTest (j : Fin 6) (A : Finset Point) (f : Profiles) (k : ℝ) (w : Feed) (a : Point) :=
  transfer A w f.mass ≤ k * (Finite.Floor.base j:ℝ) ∧
  transfer A w (combineCost a f.mass f.init) ≤ k*2*(mark j:ℝ) ∧
  transfer A w f.slope ≤ k*(mark j:ℝ)

theorem front_bounds (h : Zone p j) {A : Finset Point} {f : Profiles}
    (ht : localTest p j A f) {w : Feed} (hw : 0 ≤ w) {k : ℝ} {a : Point}
    (hf : frontTest j A f k w a) (n : ℕ) (s : Finset Point) :
    (∑ y ∈ s, transfer A w (output p A (n+1) y) * 1) ≤ k * massFloor j n ∧
    (∑ y ∈ s, transfer A w (output p A (n+1) y) * R (y-a)) ≤
      k*((n:ℝ)+3)*traceFloor j n := by
  obtain ⟨hm,hg⟩ := push_control h (chain_induction h ht n) hw s a
  obtain ⟨ha,hb,hc⟩ := hf
  constructor
  · apply hm.trans
    unfold laterMass
    rw [transfer_factor,massFloor]
    exact (mul_le_mul_of_nonneg_left ha (decay_nn j n)).trans_eq (by ring)
  apply hg.trans
  rw [combine_later]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add hb (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n))) (decay_nn j n))
    (by positivity : 0 ≤ ((n+1:ℕ):ℝ)+2)).trans_eq
  unfold traceFloor
  push_cast
  ring

def comparison (p : unitInterval) (j : Fin 6) (A : Finset Point) :=
  ∃ f : Profiles, localTest p j A f ∧
    frontTest j A f 1 (outgoing p) 0 ∧ frontTest j A f (37/500) (directRow p) east

theorem four_costs (h : Zone p j) {A : Finset Point} (hz : 0 ∈ A)
    (hc : comparison p j A) (n : ℕ) (s : Finset Point) :
    (∑ y ∈ s, rootCost p A (n+1) y * 1) ≤ rate j n 0 ∧
    (∑ y ∈ s, directedCost p A (n+1) firstDir y * 1) ≤ rate j n 1 ∧
    (∑ y ∈ s, rootCost p A (n+1) y * R y) ≤ rate j n 2 ∧
    (∑ y ∈ s, directedCost p A (n+1) firstDir y * displaced firstDir y) ≤ rate j n 3 := by
  obtain ⟨f,ht,hr,hd⟩ := hc
  obtain ⟨u,v⟩ := front_bounds h ht (outgoing_nn h) hr n s
  obtain ⟨x,y⟩ := front_bounds h ht (direct_nn_row h) hd n s
  obtain ⟨ha,hb,hc,he⟩ := Finite.Floor.allowance j n
  simp only [one_mul,sub_zero] at u v
  have U (r : Point → ℝ) (hr : 0 ≤ r) :
      ∑ y ∈ s, rootCost p A (n+1) y * r y ≤
      ∑ y ∈ s, transfer A (outgoing p) (output p A (n+1) y) * r y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (root_as_transfer h _ _ _) (hr y)
  have V (r : Point → ℝ) (hr : 0 ≤ r) :
      ∑ y ∈ s, directedCost p A (n+1) firstDir y * r y ≤
      ∑ y ∈ s, transfer A (directRow p) (output p A (n+1) y) * r y :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (direct_as_transfer h hz _ _) (hr y)
  have hn : 0 ≤ traceFloor j n :=
    mul_nonneg (mul_nonneg (by positivity) (NNReal.coe_nonneg _)) (decay_nn _ _)
  refine ⟨(U (fun _ => 1) (fun _ => zero_le_one)).trans (u.trans ha),
    (V (fun _ => 1) (fun _ => zero_le_one)).trans (x.trans hb),
    (U R R_nn).trans ?_, (V (displaced firstDir) (fun _ => sq_nonneg _)).trans (y.trans he)⟩
  exact v.trans ((mul_le_mul_of_nonneg_right
    (by linarith : (n:ℝ)+3 ≤ (n:ℝ)+4) hn).trans hc)

end C710.NoBLE.Directed.Spatial.Cut.Strip
