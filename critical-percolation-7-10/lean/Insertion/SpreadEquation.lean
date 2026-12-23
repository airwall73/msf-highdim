module

public import C710.Proofs.SpreadFourier
public import C710.Proofs.PivotLimit
public import C710.Proofs.LaceSymmetry

@[expose] public section


/-! S14–S15, lines 495–511. Use the actual subcritical pivotal expansion.
The small block bound obtained from the walk rows also holds at z = 1.
Thus the mass estimate need not include a Fourier identity, a remainder
limit, summability, or a symmetry premise. -/

noncomputable section
namespace C710.HKS
open Filter Topology Finset MeasureTheory Lace Criterion Spectral Numeric Geometry
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval}
  {a R : ℕ → Site d → ℝ} {ρ : ℝ≥0∞}

theorem vanish (h : Admissible S) (hne : S.Nonempty)
    (ht : tDiagram S p ≠ ⊤) (hb : blockBound S p ρ) (hρ : ρ < 1)
    (hr : Blocks.Remainder S p R) :
    Tendsto (fun n => ⨆ x, ENNReal.ofReal |R (n+1) x|) atTop (𝓝 0) := by
  have hpow := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ).comp
    (tendsto_add_atTop_nat 1)
  have hh := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (z S p))
    (ENNReal.Tendsto.const_mul (a := tDiagram S p) hpow (Or.inr ht))
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero, zero_mul] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => bot_le) (Blocks.remainder_bound h hne hb hr)

/-- L07, lines 195–199. Here we use finiteness of the triangle supplied
by the S16 block calculation. No derivative estimate is required. -/
theorem multiplier (h : Admissible S) (hne : S.Nonempty)
    (ht : Summable (tau S p)) (hkBK : DoubleBK S p)
    (htop : tDiagram S p ≠ ⊤) (hb : blockBound S p ρ) (hρ : ρ < 1)
    (he : Expansion S p a R) (hz : a 0 0 = 0) :
    Summable (kernel a) ∧ ∀ k,
      fourier (denominator S (z S p) (kernel a)) k * fourier (tau S p) k =
        fourier (numerator (kernel a)) k := by
  have h0 : Summable (fun x => |a 0 x|) := by
    refine Summable.of_nonneg_of_le (fun x => abs_nonneg _) (fun x => ?_) ht
    have hτ : 0 ≤ tau S p x := measureReal_nonneg
    by_cases hx : x = 0
    · simpa only [hx,hz,abs_zero] using (show 0 ≤ tau S p 0 from measureReal_nonneg)
    exact (he.zero x hx).trans ((hkBK x hx).trans (mul_le_of_le_one_right hτ measureReal_le_one))
  have ha := absolute h htop hb hρ he.bound h0
  have hk := kernel_sum ha
  have hr := vanish h hne htop hb hρ he.remainder
  refine ⟨hk,?_⟩
  have hav := (average_summable h.finite ht).mul_left (z S p)
  have hg : Summable (continuation S p) := numerator_sum hav
  intro k
  have hc : fourier (continuation S p) k =
      1 + z S p * (fourier (stepKernel S) k * fourier (tau S p) k) := by
    rw [continuation, numerator_eq hav]
    congr 1
    exact (((average_eq h.finite ht k).mul_left (z S p : ℂ)).congr_fun
      (fun x => by simp [mul_assoc])).tsum_eq
  have hT : fourier (tau S p) k = fourier (continuation S p) k +
      fourier (convolution (kernel a) (continuation S p)) k := by
    apply HasSum.tsum_eq
    refine ((summable_series hg k).hasSum.add
      (summable_series (convolution_sum hk hg) k).hasSum).congr_fun fun x => ?_
    rw [spatial_identity he.split ha hg hr, Complex.ofReal_add, add_mul]
  rw [convolution_eq hk hg, hc] at hT
  rw [denominator_eq h.finite hk, numerator_eq hk]
  linear_combination hT

/-- S14, line 506. The remaining HKS inequality is the joint 0.181
budget for the ordinary lattice expansion. Both sums are finite tests. -/
def MassTests (S : Set (Site d)) : Prop :=
  ∀ p, 1 ≤ z S p → z S p < zc S → Inside S p →
  ∀ a R, Expansion S p a R → a 0 0 = 0 →
    ∃ A : ℝ, A ≤ 181/1000 ∧
      (∀ s : Finset (Site d), ∑ x ∈ s, |kernel a x| ≤ A) ∧
      ∀ k ∈ torusBox d, ∀ s : Finset (Site d),
        ∑ x ∈ s, |kernel a x| * (1-Real.cos (Symbol.phase k x)) ≤
          (181/1000-A) * (1-stepSymbol S k)

/-- S13–S16, lines 495–520. This also covers initialization z = 1. -/
theorem lace_of_row (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S)
    (finite : Exhaustion.FiniteBCH h.finite) (ht : Tests S) (hx : MassTests S)
    {m : ℕ} {x y u r : ℝ} (hm : 2 < m) (hdeg : m ≤ degree S)
    (hrow : Comparison.Row S x y u) (hr : spreadRow m x y u r) :
    LaceEstimate S := by
  intro p hp hpc hi
  have hne := steps_exist (by omega : 0 < d) h
  have hs := subcritical (by omega) h hne ht lit.bk lit.decay
  obtain ⟨hz,hcomp⟩ := Inversion.spread_input hd h hu hs.1 hs.2 p hp hpc
  have hv := Spread.v_le h.finite hne hz hcomp
  have htri := Spread.t_le hcomp.first
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hb,hρ⟩ := spread_blockBound hr (Nat.cast_le.mpr hdeg) hm'
    hrow.1 hrow.2.1 hrow.2.2 hv htri
  have hv' := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have htop := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top (by norm_num) hv'⟩) htri
  obtain ⟨a,R,he,h0⟩ := Exhaustion.expansion h hne (lit.decay p hpc) finite
  obtain ⟨hsum,heq⟩ := multiplier h hne (lit.decay p hpc) (lit.bk p).double htop hb hρ he h0
  obtain ⟨A,hA,hmass,hl⟩ := hx p hp hpc hi a R he h0
  have hma : (∑' x, |kernel a x|) ≤ A := le_of_tendsto hsum.abs.hasSum (Eventually.of_forall hmass)
  refine ⟨kernel a,?_,⟨hsum,hma.trans hA,?_⟩,fun k => (mul_comm _ _).trans (heq k)⟩
  · have hE : Equation S (fun _ => p) (fun _ => kernel a) := fun _ => heq
    intro x
    have hs' := subcritical_symmetry h hE 0 hsum (Equiv.refl _) (fun _ => true) x
    have hx : signedPerm (Equiv.refl _) (fun _ => true) x = -x := by
      funext i
      simp [signedPerm]
    rw [← hx]
    exact hs'
  · intro k hk s
    apply (hl k hk s).trans
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hma _)
      (sub_nonneg.mpr (abs_le.mp (Symbol.step_abs_le h.finite hne k)).2)

/-- The three balls and all unit cubes share the same analytic reduction. -/
theorem all_lace (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (finite : ∀ d (S : Set (Site d)), 7 ≤ d → ∀ h : Admissible S, Exhaustion.FiniteBCH h.finite)
    (walks : Comparison.WalkEstimates)
    (tests : Main.AllSpread Tests) (mass : Main.AllSpread MassTests) :
    Main.AllSpread LaceEstimate := by
  obtain ⟨h7,h8,h9⟩ := BallCount.degrees
  obtain ⟨b7,b8,b9⟩ := ball_rows
  obtain ⟨t7,t8,t9,tc⟩ := tests
  obtain ⟨m7,m8,m9,mc⟩ := mass
  have axis (d R : ℕ) (hr : 0 < R) (i : Fin d) : Pi.single i 1 ∈ ballSteps d R := by
    simpa [ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs] using (show 1 ≤ R from hr)
  have one (d : ℕ) (S : Set (Site d)) (hd : 7 ≤ d) (h : Admissible S)
      (hu : ∀ i, Pi.single i 1 ∈ S) :=
    @lace_of_row d S hd h hu (lit d S hd h) (finite d S hd h)
  refine ⟨one 7 _ (by decide) (ball_admissible 7 4 (by decide)) (axis _ _ (by decide))
      t7 m7 (m := 2240) (r := 142/10000) (by decide) h7.ge walks.ball7 (by simpa using b7),
    one 8 _ (by decide) (ball_admissible 8 3 (by decide)) (axis _ _ (by decide))
      t8 m8 (m := 832) (r := 216/10000) (by decide) h8.ge walks.ball8 (by simpa using b8),
    one 9 _ (by decide) (ball_admissible 9 3 (by decide)) (axis _ _ (by decide))
      t9 m9 (m := 1158) (r := 129/10000) (by decide) h9.ge walks.ball9 (by simpa using b9),?_⟩
  intro d hd
  refine one d _ hd (cube_admissible d) ?_ (tc d hd) (mc d hd) (m := 2186) (r := 160/10000)
    (by decide) (Cube.degree_bounds hd).1 (Comparison.cube_row walks d hd)
    (by simpa using cube_rows.1)
  intro i
  refine ⟨?_,fun j => ?_⟩
  · exact fun he => by simpa using congrFun he i
  · by_cases hj : j = i <;> simp [hj]

end C710.HKS
