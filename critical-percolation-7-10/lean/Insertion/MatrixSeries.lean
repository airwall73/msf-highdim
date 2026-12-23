module

public import Insertion.OrderEnvelope

@[expose] public section


/-! M17–M19, lines 1571–1575. Infinite parity sums for all six sets of numerical matrix inputs. -/
namespace C710.NoBLE.Finite

noncomputable section
open scoped NNReal
open Finset
theorem exact_allowance {m : Inputs} (ht : test m) (i : Fin 5)
    {f : ℕ → ℝ} (hp : ∀ n, 0 ≤ f n) (hl : ∀ n, f n ≤ atOrder m n i)
    {c : ℝ} (hc : ∑ n ∈ range 48, f n ≤ c) :
    Allowance f (c + val 682585565) := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (envelope 50)
  have hb (n) : f (n+48) ≤ envelope 50 * (1/2)^n :=
    (hl _).trans ((order_price ht (n+48) i).trans (envelope_geometric n))
  have hs := hg.summable.of_nonneg_of_le (fun _ => hp _) hb
  have hu := (summable_nat_add_iff 48).mp hs
  refine ⟨hu,?_⟩
  rw [← hu.sum_add_tsum_nat_add 48]
  apply add_le_add hc
  apply (hs.tsum_le_tsum hb hg.summable).trans
  rw [hg.tsum_eq]
  exact le_trans (le_of_eq (show (envelope 50 * (1-(1/2:ℝ))⁻¹) = 2 * envelope 50 by ring))
    remainder_cap

def Total (m : Inputs) (t : Five × Five) :=
  ∀ i : Fin 5,
  Allowance (fun n => if n%2 = 0 then (atOrder m n i:ℝ) else 0)
      ((values t.1 i:ℝ)+val 682585565) ∧
  Allowance (fun n => if n%2 = 0 then 0 else (atOrder m n i:ℝ))
      ((values t.2 i:ℝ)+val 682585565)

theorem complete {m : Inputs} {t : Five × Five} (h : Verified m t) (ht : test m) :
    Total m t := by
  intro i
  obtain ⟨he,ho⟩ := enclosed h
  constructor
  · refine exact_allowance ht i (fun n => ?_) (fun n => ?_) ?_
    · split <;> positivity
    · split <;> first | exact le_rfl | positivity
    have hh := NNReal.coe_le_coe.mpr (he i)
    simpa only [evenSum,Finset.sum_apply,ite_apply,Pi.zero_apply,NNReal.coe_sum,
      apply_ite (fun z : ℝ≥0 => (z:ℝ)),NNReal.coe_zero] using hh
  refine exact_allowance ht i (fun n => ?_) (fun n => ?_) ?_
  · split <;> positivity
  · split <;> first | exact le_rfl | positivity
  have hh := NNReal.coe_le_coe.mpr (ho i)
  simpa only [oddSum,Finset.sum_apply,ite_apply,Pi.zero_apply,NNReal.coe_sum,
    apply_ite (fun z : ℝ≥0 => (z:ℝ)),NNReal.coe_zero] using hh

theorem matrix_series :
    Total m0 t0 ∧ Total m1 t1 ∧ Total m2 t2 ∧ Total m3 t3 ∧ Total m4 t4 ∧ Total m5 t5 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := test_all
  exact ⟨complete matrix0 h0,complete matrix1 h1,complete matrix2 h2,
    complete matrix3 h3,complete matrix4 h4,complete matrix5 h5⟩

end
end C710.NoBLE.Finite
