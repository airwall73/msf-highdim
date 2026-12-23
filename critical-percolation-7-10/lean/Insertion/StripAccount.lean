module

public import Insertion.StripProduct

@[expose] public section


/-! M14–M16, lines 1558–1569. Four prices for the shared-visit
part of order one, with the additional directed history included. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}

def amount (j : Fin 6) := coreMass j * (1+Finite.lowZero j 0)
def spread (j : Fin 6) := coreSquare j * (1+Finite.lowZero j 0) +
  coreMass j * Finite.lowZero j 2

theorem allocation (hp : p < pc nnSteps) (h : StartingPoint.start ≤ p)
    (hu : (p:ℝ) ≤ Numeric.endpoint j) (hf : p = StartingPoint.start ∨ F2 p ≤ 5/4)
    (hw : Window p) (hd : u0 p ≤ Gate.detourPrice j)
    (hc : weights p 0 ≤ ENNReal.ofReal (weightCap j)) :
    Charge ((allB hp).prod (Gate.basic hp)) (amount j) (spread j) := by
  have hb : (p:ℝ) ≤ 1/2 := by linarith [hw.hi]
  have he := Witness.near hp hw hu (by
    rcases hf with rfl|hf
    · simpa [Witness.estimate,StartingPoint.start] using Detour.start_tau
    have hh : (p:ℝ) ≤ pTwo + width/20 := by
      apply hu.trans
      fin_cases j <;> norm_num [Numeric.endpoint,pTwo,width]
    exact Detour.rise h hp hh hf (local_bk hb))
  have ht := Witness.finish he (mass hp h hu hf hb) (moment hp h hu hf hb hc)
  exact (pay_charge hp h hu hf hw hd hc).prod
    (Gate.basic_charge ((Flow.double_prices_iff hp).mp ht)) (Gate.basic_symm _)

theorem payA (hp : p < pc nnSteps) (s : Finset Point) :
    ∃ t : Finset Point, 20 * (∑ x ∈ s, payment hp firstDir x) ≤
      ∑ x ∈ t, ∑ i, payment hp i x :=
  averaged _ _ (pay_nn hp) (pay_rotate hp)

theorem payB (hp : p < pc nnSteps) (s : Finset Point) :
    ∃ t : Finset Point, 20 * (∑ x ∈ s, payment hp firstDir x * displaced firstDir x) ≤
      ∑ x ∈ t, (∑ i, payment hp i x)*R x := by
  obtain ⟨r,hr⟩ := averaged s (fun i x => payment hp i x * displaced i x)
    (fun i x => mul_nonneg (pay_nn _ _ _) (sq_nonneg _)) (by
      intro i x
      rw [pay_rotate,displaced,displaced,show edge i = (align i).a (edge firstDir) by
        rw [← Motion.aligned,maps_first],← map_sub,rotation_length])
  obtain ⟨t,ht⟩ := gather (a:=fun i x => payment hp i x * displaced i x)
    (b:=fun i x => payment hp (rev i) x * R x) r
    (fun i x => by rw [pay_reverse]; rfl)
    (fun i x => mul_nonneg (pay_nn hp _ _) (sq_nonneg _))
  refine ⟨t,(hr.trans ht).trans_eq (sum_congr rfl fun x _ => ?_)⟩
  rw [← sum_mul]
  exact congrArg (· * R x) (Equiv.sum_comp flip (fun i => payment hp i x))

def priced (p : unitInterval) (j : Fin 6) := ∀ s : Finset Point,
  (∑ x ∈ s, ∑ i, sharedPart p i x) ≤ amount j ∧
  (∑ x ∈ s, sharedPart p firstDir x) ≤ amount j/20 ∧
  (∑ x ∈ s, (∑ i, sharedPart p i x) * R x) ≤ spread j ∧
  (∑ x ∈ s, sharedPart p firstDir x * displaced firstDir x) ≤ spread j/20

theorem shared_prices (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2)
    (ht : Charge ((allB hp).prod (Gate.basic hp)) (amount j) (spread j)) : priced p j := by
  have he (i x) : sharedPart p i x ≤ payment hp i x := (shared_le hp hb i x).trans_eq
    (pay_eq _ _ _).symm
  have h (x) : ∑ i, sharedPart p i x ≤ ∑ i, payment hp i x := sum_le_sum fun i _ => he i x
  let F := (allB hp).prod (Gate.basic hp)
  have hm (s : Finset Point) : ∑ x ∈ s, ∑ i, payment hp i x ≤ amount j := by
    simp only [pay_sum]
    exact (sum_le_sum fun x _ => le_abs_self (F.fn x)).trans
      ((F.sum.abs.sum_le_tsum s fun _ _ => abs_nonneg _).trans ht.size)
  have hw (s : Finset Point) : ∑ x ∈ s, (∑ i, payment hp i x)*R x ≤ spread j := by
    simp only [pay_sum]
    exact plain ht s
  intro s
  refine ⟨(sum_le_sum fun x _ => h x).trans (hm s),?_,
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (R_nn _)).trans (hw s),?_⟩
  · obtain ⟨t,hh⟩ := payA hp s
    apply (sum_le_sum fun x _ => he firstDir x).trans
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
    exact hh.trans (hm t)
  obtain ⟨t,hh⟩ := payB hp s
  apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (he firstDir x)
    (show 0 ≤ displaced firstDir x from sq_nonneg _)).trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm]
  exact hh.trans (hw t)
end C710.NoBLE.Directed.Spatial.Cut.Strip
