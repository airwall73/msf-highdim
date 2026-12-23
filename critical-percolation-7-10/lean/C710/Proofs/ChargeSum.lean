module

public import C710.Proofs.EnergyBound

@[expose] public section


/-! One density for all orders and directions. -/

noncomputable section
namespace C710.Deconvolution.Jet

open MeasureTheory Finset Lace
variable {d : ℕ} {s : ℝ} {N F f : Site d → ℝ} {i : Fin d}

def Covers (s : ℝ) (f : Site d → ℝ) (L : ℝ) (i : Fin d) (w : Frequency d → ℝ) : Prop :=
  ∀ j, 3 ≤ j → j ≤ ⌈s⌉₊ → ∀ k, energy s f L i j k ≤ w k

theorem Covers.mono {L : ℝ} {w v : Frequency d → ℝ} (h : Covers s f L i w)
    (hv : ∀ k, w k ≤ v k) : Covers s f L i v :=
  fun j hl hu k => (h j hl hu k).trans (hv _)

theorem cover (hs : 9/2 ≤ s) (hm : Moment f (9/4) 1) (hw : weightedLp f s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L → ∀ i : Fin d, ∃ w : Frequency d → ℝ,
      (∀ k, 0 ≤ w k) ∧ Integrable w (torusMeasure d) ∧
      (∫ k, w k ∂torusMeasure d) ≤ B ∧ Covers s f L i w := by
  let t := Finset.Icc 3 ⌈s⌉₊
  choose! C hC h using fun (i : Fin d) j (hj : 3 ≤ j) => energy_bound hs hm hw i hj
  have hp (i : Fin d) : 0 ≤ ∑ j ∈ t, C i j :=
    sum_nonneg fun j hj => hC i j (mem_Icc.mp hj).1
  refine ⟨∑ i, ∑ j ∈ t, C i j,sum_nonneg fun i _ => hp i,?_⟩
  intro L hL i
  have hi (j) (hj : j ∈ t) := (h i j (mem_Icc.mp hj).1 L hL).1

  have hn (k : Frequency d) (j : ℕ) : 0 ≤ energy s f L i j k := density_pos _ _ hL _
  refine ⟨fun k => ∑ j ∈ t, energy s f L i j k,
    fun k => sum_nonneg fun j _ => hn k j,integrable_finsetSum _ hi,?_,?_⟩
  · rw [integral_finsetSum _ hi]
    exact (sum_le_sum (fun j hj => (h i j (mem_Icc.mp hj).1 L hL).2)).trans
      (single_le_sum (f := fun l => ∑ j ∈ t, C l j) (fun l _ => hp l) (mem_univ i))
  · intro j hl hu k
    exact single_le_sum (f := fun l => energy s f L i l k) (fun l _ => hn k l)
      (mem_Icc.mpr ⟨hl,hu⟩)

/-- D08, lines 379–387. One majorant covers the radial singularity
and every high derivative of both multipliers. -/
theorem joint (hd : 7 ≤ d) (hs : 9/2 ≤ s) (hn : Moment N (9/4) 1)
    (hf : Moment F (9/4) 1) (wn : weightedLp N s) (wf : weightedLp F s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : ℝ, 1 ≤ L → ∀ i : Fin d, ∃ w : Frequency d → ℝ,
      (∀ k, base k ≤ w k) ∧ Integrable w (torusMeasure d) ∧
      (∫ k, w k ∂torusMeasure d) ≤ B ∧ Covers s N L i w ∧ Covers s F L i w := by
  obtain ⟨A,hA,ha⟩ := cover hs hn wn
  obtain ⟨B,hB,hb⟩ := cover hs hf wf
  have hr (k : Frequency d) : 0 ≤ base k :=
    add_nonneg zero_le_one (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hc := base_integrable hd
  refine ⟨(∫ k, base k ∂torusMeasure d) + A + B,
    add_nonneg (add_nonneg (integral_nonneg hr) hA) hB,?_⟩
  intro L hL i
  obtain ⟨u,hu,hui,hua,huc⟩ := ha L hL i
  obtain ⟨v,hv,hvi,hvb,hvc⟩ := hb L hL i
  refine ⟨fun k => base k + u k + v k,fun k => by linarith [hu k,hv k],
    (hc.add hui).add hvi,?_, huc.mono fun k => by linarith [hr k,hv k],
    hvc.mono fun k => by linarith [hr k,hu k]⟩
  rw [integral_add (f := fun k => base k + u k) (hc.add hui) hvi,integral_add hc hui]
  exact add_le_add (add_le_add le_rfl hua) hvb

end C710.Deconvolution.Jet
