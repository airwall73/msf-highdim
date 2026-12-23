module

public import C710.Proofs.UniformSup
public import C710.Proofs.LaceSeries

@[expose] public section


/-! Closedness of dominated continuous nonnegative kernels under convolution. -/
noncomputable section
namespace C710.Bootstrap

open MeasureTheory Filter Topology Finset
open scoped ENNReal

open Lace

variable {a p : unitInterval} {u v : unitInterval → PositiveKernel 10}

def Regular (a p : unitInterval) (u : unitInterval → PositiveKernel 10) : Prop :=
  ∃ f : unitInterval → Site 10 → ℝ,
    (∀ q x, 0 ≤ f q x) ∧ Summable (f p) ∧
    (∀ q ∈ Set.Icc a p, f q ≤ f p) ∧
    (∀ x, ContinuousOn (fun q => f q x) (Set.Icc a p)) ∧
    ∀ q ∈ Set.Icc a p, ∀ x, u q x = ENNReal.ofReal (f q x)

/-- E02, line 543. Pass through a convolution using the product
of the endpoint kernels as a summable dominating function. -/
theorem Regular.convolve (hu : Regular a p u) (hv : Regular a p v) :
    Regular a p (fun q => conv (u q) (v q)) := by
  obtain ⟨f,hf,sf,mf,cf,ef⟩ := hu
  obtain ⟨g,hg,sg,mg,cg,eg⟩ := hv
  let A := fun q x y => f q y * g q (x-y)
  have ha (q x y) : 0 ≤ A q x y := mul_nonneg (hf ..) (hg ..)
  have hs (x) : Summable (A p x) := by
    refine (sf.mul_right (∑' z, g p z)).of_nonneg_of_le (ha p x) (fun y => ?_)
    exact mul_le_mul_of_nonneg_left (sg.le_tsum _ fun z _ => hg _ z) (hf ..)
  have hm (q) (hq : q ∈ Set.Icc a p) (x y) : A q x y ≤ A p x y :=
    mul_le_mul (mf q hq _) (mg q hq _) (hg ..) (hf ..)
  have hqsum (q) (hq : q ∈ Set.Icc a p) (x) : Summable (A q x) :=
    (hs x).of_nonneg_of_le (ha q x) (hm q hq x)
  refine ⟨fun q => convolution (f q) (g q),fun q x => tsum_nonneg (ha q x),
    convolution_sum sf sg,?_,?_,?_⟩
  · exact fun q hq x => (hqsum q hq x).tsum_le_tsum (hm q hq x) (hs x)
  · intro x
    exact continuousOn_tsum (f := fun y q => A q x y) (fun y => (cf y).mul (cg _))
      (hs x) (fun y q hq => by rw [Real.norm_eq_abs,abs_of_nonneg (ha ..)]; exact hm q hq x y)
  · intro q hq x
    change conv (u q) (v q) x = ENNReal.ofReal (convolution (f q) (g q) x)
    rw [conv,convolution,ENNReal.ofReal_tsum_of_nonneg (ha q x) (hqsum q hq x)]
    exact tsum_congr fun y => by rw [ef q hq,eg q hq,ENNReal.ofReal_mul (hf q y)]

theorem Regular.power (hu : Regular a p u) (n : ℕ) :
    Regular a p (fun q => convPow (u q) n) := by
  induction n with
  | zero =>
    refine ⟨fun _ x => if x = 0 then 1 else 0,fun _ x => by by_cases hh : x = 0 <;> simp [hh],
      (hasSum_ite_eq (0 : Site 10) (1:ℝ)).summable,fun _ _ => le_rfl,
      fun _ => continuousOn_const,?_⟩
    intro _ _ x
    by_cases hx : x = 0 <;> simp [convPow,hx]
  | succ n ih => exact ih.convolve hu

theorem Regular.entry (hu : Regular a p u) (x : Site 10) :
    ContinuousOn (fun q => u q x) (Set.Icc a p) := by
  obtain ⟨f,_,_,_,hf,he⟩ := hu
  exact (ENNReal.continuous_ofReal.comp_continuousOn (hf x)).congr (fun q hq => he q hq x)

/-- E02, line 543. Take the off-origin supremum in real coordinates,
then return to the actual extended nonnegative kernel. -/
theorem Regular.sup (hu : Regular a p u) :
    ContinuousOn (fun q => offOriginSup (u q)) (Set.Icc a p) := by
  obtain ⟨f,hf,hs,hm,hc,he⟩ := hu
  let K : Set (Site 10) := {x | x ≠ 0}
  have hK : K.Nonempty := ⟨1,one_ne_zero⟩
  have hb (q) (hq : q ∈ Set.Icc a p) : BddAbove (f q '' K) := by
    refine ⟨∑' x, f p x,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (hm q hq x).trans (hs.le_tsum x fun y _ => hf p y)
  have hn (q) (hq : q ∈ Set.Icc a p) (x) : |f q x| ≤ f p x :=
    (abs_of_nonneg (hf q x)).le.trans (hm q hq x)
  have hs' (q) (hq : q ∈ Set.Icc a p) : Summable (f q) :=
    hs.of_nonneg_of_le (hf q) (hm q hq)
  have ct : ContinuousOn (fun q => sSup (f q '' K)) (Set.Icc a p) := by
    apply continuous_sup hK f hb
    intro r hr
    refine ⟨fun q => ∑' x, |f q x - f r x|,?_,?_⟩
    · simpa only [sub_self,abs_zero,tsum_zero] using
        (distance_continuous hs hn hc hr r hr).tendsto
    exact fun q hq x _ => ((hs' q hq).sub (hs' r hr)).abs.le_tsum x fun _ _ => abs_nonneg _
  apply (ENNReal.continuous_ofReal.comp_continuousOn ct).congr
  intro q hq
  have hl (x : Site 10) (hx : x ≠ 0) : u q x ≤ offOriginSup (u q) :=
    le_iSup₂_of_le x hx le_rfl
  have ht : offOriginSup (u q) ≤ ENNReal.ofReal (sSup (f q '' K)) := by
    apply iSup₂_le
    intro x hx
    rw [he q hq]
    exact ENNReal.ofReal_le_ofReal (le_csSup (hb q hq) (Set.mem_image_of_mem (f q) hx))
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  refine le_antisymm ht ?_
  change ENNReal.ofReal (sSup (f q '' K)) ≤ offOriginSup (u q)
  conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  apply csSup_le (hK.image _)
  rintro _ ⟨x,hx,rfl⟩
  have h := ENNReal.toReal_mono hfin (hl x hx)
  rwa [he q hq,ENNReal.toReal_ofReal (hf q x)] at h

end C710.Bootstrap
