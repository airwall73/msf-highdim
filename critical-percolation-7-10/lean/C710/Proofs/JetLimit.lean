module

public import C710.Proofs.LowLimit

@[expose] public section


/-! Stability of the triangular quotient recurrence under pointwise convergence. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}

def prior (Q V : Values) (j : ℕ) :=
  ∑ l ∈ range j, (j.choose l : ℂ) * Q l * V (j-l)

theorem split (Q V : Values) (j : ℕ) :
    convolution Q V j = prior Q V j + Q j * V 0 := by
  simp [Jet.convolution,prior,sum_range_succ]

theorem prior_limit {Q V : ℕ → Values} {q v : Values}
    (hq : ∀ l < j, Tendsto (fun n => Q n l) atTop (𝓝 (q l)))
    (hv : ∀ l ≤ j, Tendsto (fun n => V n l) atTop (𝓝 (v l))) :
    Tendsto (fun n => prior (Q n) (V n) j) atTop (𝓝 (prior q v j)) :=
  tendsto_finsetSum _ fun l hl =>
    ((hq l (mem_range.mp hl)).const_mul _).mul (hv _ (Nat.sub_le ..))

/-- D12, lines 399–401. On the punctured box the quotient derivatives
converge order by order to the unique solution of the Leibniz equations. -/
theorem jet_limit {P V Q : ℕ → Values} {p v : Values}
    (hp : ∀ j ≤ m, Tendsto (fun n => P n j) atTop (𝓝 (p j)))
    (hv : ∀ j ≤ m, Tendsto (fun n => V n j) atTop (𝓝 (v j)))
    (hz : v 0 ≠ 0) (he : ∀ j ≤ m, ∀ᶠ n in atTop, P n j = convolution (Q n) (V n) j) :
    let q := fun j => limUnder atTop (fun n => Q n j)
    ∀ j ≤ m, Tendsto (fun n => Q n j) atTop (𝓝 (q j)) ∧ p j = convolution q v j := by
  intro q j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have ht := prior_limit (Q := Q) (V := V) (q := q) (v := v)
      (fun l hl => (ih l hl (by omega)).1) (fun l hl => hv l (hl.trans hj))
    have h₀ := hv 0 (Nat.zero_le _)
    have hq : Tendsto (fun n => Q n j) atTop (𝓝 (q j)) := by
      apply tendsto_nhds_limUnder
      refine ⟨_,(((hp j hj).sub ht).div h₀ hz).congr' ?_⟩
      filter_upwards [he j hj,h₀.eventually_ne hz] with n hn hn'
      simp only [Pi.div_apply]
      rw [hn,split,add_sub_cancel_left,mul_div_cancel_right₀ _ hn']
    refine ⟨hq,tendsto_nhds_unique (hp j hj) ?_⟩
    rw [split]
    apply (ht.add (hq.mul h₀)).congr'
    filter_upwards [he j hj] with n hn
    rw [hn,split]

end C710.Deconvolution.Endpt
