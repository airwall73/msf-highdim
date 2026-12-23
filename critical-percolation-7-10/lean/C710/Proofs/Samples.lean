module

public import C710.Proofs.StrongMajorant

@[expose] public section


/-! One sequence of radii for all high derivatives in a fixed direction. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}

def poly (f : Site d → ℝ) (i : Fin d) (j : ℕ) (L : ℝ) :=
  series (box d L) (multiplier i j f)


abbrev Family (d : ℕ) := ℕ → Frequency d → ℂ

def Fast (s : ℝ) (f : Site d → ℝ) (i : Fin d) (g : Family d) (n : ℕ) (L : ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 3 ⌈s⌉₊, MemLp (g j) (ENNReal.ofReal (exponent s j)) (torusMeasure d) ∧
    eLpNorm (poly f i j L - g j) (ENNReal.ofReal (exponent s j)) (torusMeasure d) ≤ speed n

theorem fast (hs : (⌈s⌉₊:ℝ) = s) (hm : Moment f (9/4) 1) (hw : weightedLp f s)
    (i : Fin d) : ∃ g : Family d, ∀ n, ∀ᶠ L in atTop, Fast s f i g n L := by
  have hj {j} (h : j ∈ Finset.Icc 3 ⌈s⌉₊) : (j:ℝ) ≤ s :=
    (Nat.cast_le.mpr (mem_Icc.mp h).2).trans_eq hs
  choose! g hg ht _ using fun j (h : j ∈ Finset.Icc 3 ⌈s⌉₊) =>
    (multiplier_limit (mem_Icc.mp h).1 (hj h) hm hw i).2
  refine ⟨g,fun n => ?_⟩
  apply (eventually_all_finset _).mpr
  intro j h
  have hn : 0 < speed n := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [(ht j h).eventually (gt_mem_nhds hn)] with L hL
  exact ⟨hg j h,hL.le⟩

/-- D12, lines 399–401. For a fast sequence, one integrable bound
covers every high power, with convergence at almost every k. -/
theorem samples (hs : (⌈s⌉₊:ℝ) = s) {g : Family d} {L : ℕ → ℝ}
    (h : ∀ n, Fast s f i g n (L n)) :
    ∃ W : Frequency d → ℝ, (∀ k, 0 ≤ W k) ∧ Integrable W (torusMeasure d) ∧
      ∀ᵐ k ∂torusMeasure d, ∀ j ∈ Icc 3 ⌈s⌉₊,
        Tendsto (fun n => poly f i j (L n) k) atTop (𝓝 (g j k)) ∧
          ∀ n, energy s f (L n) i j k ≤ W k := by
  have hj {j} (h : j ∈ Icc 3 ⌈s⌉₊) : (j:ℝ) ≤ s :=
    (Nat.cast_le.mpr (mem_Icc.mp h).2).trans_eq hs
  choose! W hn hi hae using fun j (hj' : j ∈ Icc 3 ⌈s⌉₊) =>
    majorant (v := fun n => poly f i j (L n)) (cost_bounds (mem_Icc.mp hj').1 (hj hj')).2.2.1
      (fun _ => HY.series_mem ..) (h 0 j hj').1 (fun n => (h n j hj').2)
  refine ⟨fun k => ∑ j ∈ Icc 3 ⌈s⌉₊, W j k, fun k => sum_nonneg fun j hj => hn j hj k,
    integrable_finsetSum _ hi,?_⟩
  filter_upwards [ae_all_iff.2 fun j => ae_all_iff.2 (hae j)] with k hk
  intro j hmem
  refine ⟨(hk j hmem).1,fun n => ?_⟩
  simp only [energy,density,hj hmem,↓reduceIte]
  exact ((hk j hmem).2 n).trans (single_le_sum (f := fun l => W l k)
    (fun l hl => hn l hl k) hmem)

end C710.Deconvolution.Endpt
