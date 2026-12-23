module

public import C710.Proofs.CompareJets

@[expose] public section


/-! A single weighted L¹ estimate for every order of the difference. -/
noncomputable section
namespace C710.Deconvolution.Endpt

open MeasureTheory Filter Topology Finset Lace Criterion Jet Wrap
open scoped ENNReal

variable {d j m : ℕ} {s c : ℝ} {N F f : Site d → ℝ} {k : Frequency d} {i : Fin d}
variable {a b : ℝ} {L : ℕ → ℝ} {W : Frequency d → ℝ} {P V : Values}
variable {N' F' : Site d → ℝ} {L' : ℕ → ℝ} {W' : Frequency d → ℝ} {b' : ℝ}

def delta (N F N' F' : Site d → ℝ) (i : Fin d) (L L' : ℕ → ℝ) (j : ℕ) :=
  limit N F i L j - limit N' F' i L' j

theorem meas (ht : Sequence N F i b L W) (hj : j ≤ d-2) :
    AEStronglyMeasurable (limit N F i L j) (torusMeasure d) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (fun n =>
    (show Continuous (approx N F i (L n) j) from
      (directional_smooth (clip_smooth (ht.ge n) (ht.cut n) N) i j).continuous).aestronglyMeasurable) ?_
  filter_upwards [ht.points] with k hk
  obtain ⟨p,v,hp⟩ := hk
  exact (hp.converges ht j hj).1

/-- D12 and D13, lines 395–404. The jth derivative of the matched
difference is bounded by r^(d−2−j) times an integrable function. -/
theorem weighted (hd : 7 ≤ d) (h : Input N F a c) (h' : Input N' F' a c)
    (ht : Sequence N F i b L W) (ht' : Sequence N' F' i b' L' W') (hj : j ≤ d-2) :
    ∃ Z : Frequency d → ℝ, Integrable Z (torusMeasure d) ∧
      ∀ᵐ k ∂torusMeasure d, ‖delta N F N' F' i L L' j k‖ ≤ frequencyNorm k ^ (d-2-j) * Z k := by
  obtain ⟨A,hA,ha⟩ := bounds hd h ht
  obtain ⟨B,hB,hb⟩ := bounds hd h' ht'
  obtain ⟨C,_,hc⟩ := compare hA hB ht.positive c j
  refine ⟨fun k => C * (W k + W' k),(ht.weight.add ht'.weight).const_mul C,?_⟩
  filter_upwards [ht.points,ht'.points] with k hk hk'
  obtain ⟨p,v,hp⟩ := hk
  obtain ⟨p',v',hp'⟩ := hk'
  have hh := hc i k _ _ _ _ _ _ _ _ hj hp.pos (ha k p v hp) (hb k p' v' hp')
  unfold qjet gain at hh
  rw [← mul_sub,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp.pos,
    ← mul_add] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp.pos (j+2))
  refine hh.trans ?_
  rw [← mul_assoc (frequencyNorm k ^ (j+2)),← pow_add,show (j+2)+(d-2-j) = d by omega]
  exact le_of_eq (by ring)

end C710.Deconvolution.Endpt
