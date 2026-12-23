module

public import C710.Proofs.ReturnSound
public import C710.Proofs.ReturnTables

@[expose] public section


/-! Exact rational enclosures for NB5. No quadrature input is required. -/
noncomputable section
namespace C710.ReturnCertificate

open MeasureTheory Filter Topology Finset Triangle Orbit

variable {n k : ℕ} {s : Face} {x : Point}

attribute [local irreducible] sites

theorem adjacent_eq : coeff 3 0 neighbour = coeff 3 0 0 - coeff 2 0 0 := by
  have hh (y : Point) (hy : y ∈ nn.finite.toFinset) : coeff 3 0 (0-y) = coeff 3 0 neighbour := by
    have hm : 0-y ∈ sites neighbour := by
      rw [sites_neighbour (show neighbour ∈ nnSteps from unit_mem 0),nn.finite.mem_toFinset,
        zero_sub]
      exact nn.symmetric _ (nn.finite.mem_toFinset.mp hy)
    obtain ⟨σ,ε,he⟩ := (mem_sites neighbour (0-y)).mp hm
    rw [← he]
    exact green_input.shape.invariant σ ε _
  have hd := Symbol.card_pos nn.finite ⟨_,unit_mem 0⟩
  rw [← Orbit.resolvent,Lace.average_sum nn.finite,
    sum_congr rfl hh,sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ nn.finite]
  exact (inv_mul_cancel_left₀ hd.ne' (coeff 3 0 neighbour)).symm

theorem second_bound : coeff 2 0 0 < 120561/100000 := by
  have h := Book.upper Tables.second_valid
  obtain ⟨ha,hb,hc,he⟩ := Tables.second_values
  rw [ha,hb,hc,he] at h
  norm_num [price] at h
  linarith

theorem third_bound : coeff 3 0 0 < 150818/100000 := by
  have h := Book.upper Tables.third_valid
  obtain ⟨ha,hb,hc,he⟩ := Tables.third_values
  rw [ha,hb,hc,he] at h
  norm_num [price] at h
  linarith

theorem negativeThird_bound : 150817/100000 < coeff 3 0 0 := by
  have h := Book.upper Tables.negativeThird_valid
  obtain ⟨ha,hb,hc,he⟩ := Tables.negativeThird_values
  rw [ha,hb,hc,he] at h
  norm_num [price] at h
  linarith

theorem adjacent_bound : coeff 3 0 neighbour < 30257/100000 := by
  rw [adjacent_eq]
  have h := Book.upper Tables.adjacent_valid
  obtain ⟨ha,hb,hc,he⟩ := Tables.adjacent_values
  rw [ha,hb,hc,he] at h
  norm_num [price] at h
  linarith

theorem fourth_bound : coeff 4 0 0 < 220269/100000 := by
  have h := Book.upper Tables.fourth_valid
  obtain ⟨ha,hb,hc,he⟩ := Tables.fourth_values
  rw [ha,hb,hc,he] at h
  norm_num [price] at h
  linarith

/-- NB5, lines 842–844. Exact bounds at 1.20561, 1.50817, 1.50818,
0.30257 and 2.20269 by signed walk-count certificates. -/
theorem enclosures : Triangle.Enclosures :=
  ⟨second_bound,negativeThird_bound,third_bound,adjacent_bound,fourth_bound⟩

/-- R19, lines 617–622. The return integral is strictly below 0.405. -/
theorem return_integral : Numeric.walkIntegral nnSteps 4 < 405/1000 :=
  return_test enclosures

end C710.ReturnCertificate
