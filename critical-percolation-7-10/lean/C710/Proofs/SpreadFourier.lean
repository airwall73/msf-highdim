module

public import C710.Proofs.SpreadControl
public import C710.Proofs.SpreadGap
public import C710.Proofs.SpectralBound

@[expose] public section


/-! Section 3. The spread-out Fourier input to the spatial criterion. -/
noncomputable section
namespace C710.Spectral

open Filter Topology Finset Lace Criterion Deconvolution Deconvolution.Endpt

variable {d j : ℕ} {S : Set (Site d)} {f N F T : Site d → ℝ} {B c : ℝ}
  {k : Frequency d} {i : Fin d} {p : unitInterval}

open HKS

/-- HKS and S14, lines 495–506. The signed lace expansion and its joint
mass estimate under the bootstrap tests remain to be verified. -/
def LaceEstimate (S : Set (Site d)) : Prop :=
  ∀ p, 1 ≤ z S p → z S p < zc S → Inside S p →
    ∃ f : Site d → ℝ, (∀ x, f (-x) = f x) ∧ CosineMass S f ∧
      ∀ k, fourier (tau S p) k * fourier (denominator S (z S p) f) k =
        fourier (numerator f) k

/-- SF, lines 506–511. The graph constants are chosen before the bond parameter. -/
theorem spread (hd : 7 ≤ d) (h : Admissible S) (hm : 2 < degree S) (lit : Literature S)
    (ht : Tests S) (hl : LaceEstimate S) : Main.FourierInput S := by
  have hd' : 0 < d := by omega
  have hne := steps_exist hd' h
  have hpc := PathCount.zc_gt_one h hm
  obtain ⟨A,hA,hu⟩ := walk_upper hd' h
  obtain ⟨C,hC,hg⟩ := generated_gap hd' h
  let B := 1 + (2 + 2 * (d:ℝ) * (Real.pi^2 * A))
  let M := max B (1 + shiftCost h.finite.toFinset * B)
  have hB : 0 < B := by unfold B; positivity
  have hM : 0 < M := hB.trans_le (le_max_left _ _)
  have hc : 0 < (819/1000)/C := by positivity
  refine ⟨1,budget M ((819/1000)/C) d (d*Real.pi),hpc,
    budget_pos hM hc (Nat.cast_nonneg _),?_⟩
  intro p hp hp'
  have hs := lit.decay p hp'
  have hi := close hd' h hne ht lit.bk hs hp.le hp'
  obtain ⟨f,he,hf,heq⟩ := hl p hp.le hp' (gate_le.mp (gate_lt hi).le)
  obtain ⟨hfin,hcost⟩ := hf.weight hA hu
  have hn : Controlled (numerator f) B := (Controlled.mk hfin he hcost).num
  have hden := Controlled.denom h hne p hn
  have htau : Finite (tau S p) := by
    have ht' (x) : 0 ≤ tau S p x := MeasureTheory.measureReal_nonneg
    simpa only [Finite,abs_of_nonneg (ht' _)] using second h (lit.bk p) hs
  refine fourier_bound hd' htau hM hc (hn.mono (le_max_left _ _))
    (hden.mono (le_max_right _ _)) heq ?_
  intro k hk _
  have hz := zero_lt_one.trans hpc
  have h0 := (origin h hf.sum hz (heq 0)).2
  have h1 := increment h hne hz hf p hk
  have h2 := hg k hk
  have h3 : 0 ≤ 1-stepSymbol S k := sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hne k)).2
  apply le_trans _ (Complex.re_le_norm _)
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  apply le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 819/1000))
  rw [mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) h3]) hC.le

/-- SF, lines 506–511. All three balls and every cube. -/
theorem spread_all (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (ht : Main.AllSpread Tests) (hl : Main.AllSpread LaceEstimate) :
    Main.AllSpread Main.FourierInput := by
  have ha : Main.AllSpread (fun S => Tests S ∧ LaceEstimate S) :=
    ⟨⟨ht.1,hl.1⟩,⟨ht.2.1,hl.2.1⟩,⟨ht.2.2.1,hl.2.2.1⟩,
      fun d hd => ⟨ht.2.2.2 d hd,hl.2.2.2 d hd⟩⟩
  exact allSpread_map (fun d S hd h hm e => spread hd h hm (lit d S hd h) e.1 e.2) ha

end C710.Spectral
