module

public import C710.Proofs.SquareMass

@[expose] public section


/-! The strict subcriticality of the three-state starting point. -/
noncomputable section
namespace C710.NoSquare

open MeasureTheory Percolation Coupling Orbit Numeric Finset
open scoped ENNReal

variable {x y a b : Point} {p : unitInterval} {A : Set Point}

open Filter StartingPoint

/-- B04, line 935. A finite susceptibility rules out an infinite cluster
by a union bound over the complement of each finite set. -/
theorem no_infinite (p : unitInterval) (hp : 0 < delta p) :
    theta (graph nnSteps) 0 p ≤ 0 := by
  have ht := summable_of_sum_le (fun x => show 0 ≤ tau nnSteps p x from measureReal_nonneg)
    (susceptibility p hp)
  have hb (Y : Finset Point) : theta (graph nnSteps) 0 p ≤
      (∑' x, tau nnSteps p x) - ∑ x ∈ Y, tau nnSteps p x := by
    let f (x : Point) := if x ∈ Y then (∅ : Set (Configuration 10)) else connection 0 x
    have he : percolatesAt (0 : Point) ⊆ ⋃ x, f x := by
      intro ω ho
      obtain ⟨y,hy,hny⟩ := Set.Infinite.exists_notMem_finite
        (show (openCluster ω 0).Infinite from ho) Y.finite_toSet
      have hny' : y ∉ Y := hny
      exact Set.mem_iUnion.mpr ⟨y,by rw [show f y = connection 0 y from ite_eq_right hny']; exact hy⟩
    let g (x : Point) := if x ∈ Y then tau nnSteps p x else 0
    have hs : HasSum g (∑ x ∈ Y, g x) := hasSum_sum_of_ne_finset_zero fun x hx => ite_eq_right hx
    rw [sum_congr rfl (fun x hx => show g x = tau nnSteps p x from ite_eq_left hx)] at hs
    have hg : HasSum (fun x => (bondLaw nnSteps p).real (f x))
        ((∑' x, tau nnSteps p x) - ∑ x ∈ Y, tau nnSteps p x) := by
      apply (ht.hasSum.sub hs).congr_fun
      intro x
      by_cases hx : x ∈ Y <;> simp [g,f,hx,tau]
    have hle := (measure_mono (μ := bondLaw nnSteps p) he).trans (measure_iUnion_le _)
    have heq : ∑' x, bondLaw nnSteps p (f x) =
        ENNReal.ofReal (∑' x, (bondLaw nnSteps p).real (f x)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hg.summable]
      simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq] at hle
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun x => measureReal_nonneg),hg.tsum_eq] at hle'
    exact hle'
  have hl : Tendsto (fun Y : Finset Point =>
      (∑' x, tau nnSteps p x) - ∑ x ∈ Y, tau nnSteps p x) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ∑' x, tau nnSteps p x)).sub ht.hasSum
  exact ge_of_tendsto hl (Eventually.of_forall hb)

/-- B04, line 935. Δ is positive up to 0.05276, strictly beyond p₂. -/
theorem start_below : start < pc nnSteps := by
  have hm : (5276/100000:ℝ) ≤ (pc nnSteps:ℝ) := by
    simp only [pc,criticalProb]
    refine le_csInf ⟨1,Or.inr rfl⟩ ?_
    rintro r (⟨hr,hpos⟩|heq)
    · by_contra! hlt
      have hD : 0 < delta r := by
        have hh : delta (5276/100000) ≤ delta r := by
          unfold delta
          linarith [pow_le_pow_left₀ hr.1 hlt.le 2,pow_le_pow_left₀ hr.1 hlt.le 3]
        exact lt_of_lt_of_le (by norm_num [delta]) hh
      exact hpos.not_ge (no_infinite ⟨r,hr⟩ hD)
    · rw [Set.mem_singleton_iff] at heq
      rw [heq]
      norm_num
  change (start : ℝ) < (pc nnSteps : ℝ)
  exact lt_of_lt_of_le (by norm_num [start,pTwo] : (start:ℝ) < 5276/100000) hm

end C710.NoSquare
