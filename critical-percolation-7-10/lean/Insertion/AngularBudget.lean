module

public import Insertion.CosineBoxes

@[expose] public section


/-! S12–S14, lines 495–506. Parity and the signed multiplier tests
from the finite cosine sums and the proved unweighted estimates. -/
noncomputable section
namespace C710.HKS
open Exhaustion Lace Criterion Bootstrap CubeStep Filter Topology Finset Ordinary
variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a E : ℕ → Site d → ℝ}

def residue (a : ℕ → Site d → ℝ) (j : ℕ → ℕ) (x : Site d) := ∑' i, a (j i) x

theorem residue_bound {j : ℕ → ℕ} (hj : Function.Injective j)
    (ha : ∀ x, Summable (fun n => a n x)) (k : Frequency d) (s : Finset (Site d))
    {B : ℝ} (hc : ∀ n, charge k s a j n ≤ B) :
    ∑ x ∈ s, residue a j x * weight k x ≤ B := by
  have ht := hasSum_sum (s := s) (f := fun x n => a (j n) x * weight k x)
    (fun x _ => ((ha x).comp_injective hj).hasSum.mul_right (weight k x))
  exact le_of_tendsto' ht.tendsto_sum_nat hc

theorem Charges.budget (h : Admissible S) (hn : S.Nonempty)
    (hs : Stage S p) (he : Expansion S p a E)
    (h0 : Row S (a 0) (Cost.B/2) (Cost.v₀/2)) (hc : ∀ s m, Charges S s a m) :
    Budget S (kernel a) := by
  have ha (x) : Summable (fun i => a i x) :=
    (summable_nat_add_iff 1).mp (rest_sum h hs he x)
  have jo : Function.Injective oddIndex := fun _ _ he => by unfold oddIndex at he; omega
  have je : Function.Injective evenIndex := fun _ _ he => by unfold evenIndex at he; omega
  let O := residue a oddIndex
  let P := residue a evenIndex
  have ho (x) : 0 ≤ O x := tsum_nonneg fun _ => he.nonneg _ _
  have hp (x) : 0 ≤ P x := tsum_nonneg fun _ => he.nonneg _ _
  have hk (x) : kernel a x = (a 0 x + P x) - O x := by
    have hm : HasSum (fun i => signed a (2*i) x) (a 0 x + P x) := by
      have hs' : Summable (fun i => a (2*i) x) :=
        (ha x).comp_injective (fun _ _ ht => by omega)
      have hh := hs'.hasSum
      rw [tsum_eq_zero_add' (f := fun i => a (2*i) x) ((ha x).comp_injective je)] at hh
      simpa [signed,pow_mul,P,residue,evenIndex] using hh
    have ht : HasSum (fun i => signed a (2*i+1) x) (-O x) := by
      simpa [signed,pow_succ,pow_mul,oddIndex,O,residue] using ((ha x).comp_injective jo).hasSum.neg
    rw [sub_eq_add_neg]
    exact (HasSum.even_add_odd (f := fun i => signed a i x) hm ht).tsum_eq
  have odd (k) (hK : k ∈ torusBox d) (s) :
      ∑ x ∈ s, O x * weight k x ≤ 678/10000*(1-stepSymbol S k) :=
    residue_bound jo ha k s (fun m => (hc s m).odd k hK)
  refine ⟨⟨fun s => (negative_mass h hs he s).trans (by norm_num),?_⟩,
    ⟨fun s => (absolute_mass h hs he h0 s).trans (by norm_num),?_⟩⟩
  · intro k ht s
    refine (sum_le_sum ?_).trans (odd k ht s)
    intro x _
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg k x)
    rw [hk]
    linarith [he.nonneg 0 x,hp x]
  intro k ht s
  have heven : ∑ x ∈ s, P x * weight k x ≤ 76/1000*(1-stepSymbol S k) :=
    residue_bound je ha k s (fun m => (hc s m).even k ht)
  have hx (x) : |kernel a x| ≤ a 0 x + P x + O x := by
    rw [hk]
    exact abs_le.mpr ⟨by linarith [hp x,he.nonneg 0 x],by linarith [ho x]⟩
  apply (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hx x) (weight_nonneg k x)).trans
  simp only [add_mul,sum_add_distrib]
  apply (add_le_add (add_le_add (h0.loss k ht s) heven) (odd k ht s)).trans
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (abs_le.mp (C710.Symbol.step_abs_le h.finite hn k)).2)
  norm_num [Cost.v₀,Cost.k,Cost.l,Cost.g,Cost.e₃]

theorem CosineBoxes.tests (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S) (hc : Common S)
    (ho : CosineBoxes S) : LowTests S ∧ Joint S := by
  have hn := steps_exist (by omega : 0 < d) h
  have key (p) (hp : 1 ≤ z S p) (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p) :
      ∃ f, Summable f ∧ Angular.Eqn S p f ∧ Budget S f := by
    obtain ⟨a,R,he,h0,ha⟩ := ho.expansion h hn (lit.decay p hpc) hc hp hpc (by
      rcases hi with hz | hi
      · exact .inl ⟨hz,hc.start p hz⟩
      have hr := hi.regular_step h hn (lit.decay p hpc)
      exact .inr ⟨hi,Marked.marked hd h hu hi.1 hr,hc.next p hi.1 hr⟩)
    obtain ⟨hs,hq⟩ := coarse_equation hd h hu hc lit hp hpc hi he h0
    have hs' := ready hd h hu hc (lit.decay p hpc) hp hi
    have hz := Double.order_zero hd h hu hc (lit.decay p hpc) (lit.bk p) hi he h0
    exact ⟨kernel a,hs,hq,Charges.budget h hn hs' he hz ha⟩
  have low (p) (hp : 1 ≤ z S p) (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p) :
      Low S p := by
    obtain ⟨f,hs,hq,hb⟩ := key p hp hpc hi
    exact hb.low h hn (lit.decay p hpc) hp hpc hs hq
  refine ⟨⟨fun _ p hz hpc _ => low p hz.ge hpc (.inl hz),
    fun _ p hp hpc hi _ _ => low p hp hpc (.inr hi)⟩,?_⟩
  intro p hp hpc hi a R he h0
  obtain ⟨f,hs,hq,hb⟩ := key p hp hpc hi
  obtain ⟨hs',hq'⟩ := coarse_equation hd h hu hc lit hp hpc hi he h0
  rw [equation_unique h hs' hs hq' hq]
  refine ⟨7/1000,by norm_num,hb.absolute.mass,?_⟩
  rw [show (181:ℝ)/1000-7/1000 = 174/1000 by norm_num]
  exact hb.absolute.loss

end C710.HKS
