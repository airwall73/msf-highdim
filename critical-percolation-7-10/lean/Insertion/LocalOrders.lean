module

public import Insertion.GapRates

@[expose] public section


/-! S12 and S14. Apply the two local estimates to the unmodified
finite expansion, lines 176–195, 450–456 and 477–506. -/
noncomputable section
namespace C710.HKS
open Blocks Diagrams Exhaustion Criterion Bootstrap Finset Double
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p : unitInterval} {a : ℕ → Site d → ℝ}
  {V : Finset (Site d)} {N : ℕ}

/-- The open cosine estimates now concern only chains of one or two
intact pairs. Lines 450–456 and 491–506, by comparison with 176–195. -/
def LocalTests (S : Set (Site d)) : Prop :=
  Common S → ∀ p, 1 ≤ z S p → z S p < zc S → (z S p = 1 ∨ Inside S p) →
    ∀ k ∈ torusBox d, Gap.Local (positiveTau S p) (smeared S p) k
      (ENNReal.ofReal (1-stepSymbol S k))

theorem local_orders (hd : 7 ≤ d) (h : Admissible S) (hu : ∀ i, Pi.single i 1 ∈ S)
    (hs : Summable (tau S p)) (hb : Tails.ConnectionBK S p) (hp : 1 ≤ z S p)
    (hpc : z S p < zc S) (hi : z S p = 1 ∨ Inside S p) (hc : Common S)
    (ha : FiniteOrders h.finite p V a) (hl : LocalTests S) (n : ℕ) :
    AngularRow S V (a (2*(n+1))) (75/1000*(1/400)^n) ∧
    AngularRow S V (a (2*(n+1)+1)) (135/10^5*(1/400)^n) := by
  have hn : S.Nonempty := ⟨_,hu ⟨0,by omega⟩⟩
  have ht := Ordinary.ready hd h hu hc hs hp hi
  have hr := (intact h (Ordinary.blocks h ht)).1
  have hU := (le_iSup (convPow (positiveTau S p) 3) 0).trans (ht.cap h)
  have hy (k) (hk : k ∈ torusBox d) :=
    Gap.parity (even_lines h p).1 (Ends.inputs hd h hu hs hb hp hi hc k hk) hr hU
      (hl hc p hp hpc hi k hk) n
  have aux (m : ℕ) (c : ℝ) (hc : 0 ≤ c)
      (hh : ∀ k ∈ torusBox d, Gap.whole (positiveTau S p) (smeared S p) k m ≤
        ENNReal.ofReal c * Gap.tailRate^n * ENNReal.ofReal (1-stepSymbol S k)) :
      AngularRow S V (a (m+1)) (c*(1/400)^n) := by
    intro k hk
    have hg := sub_nonneg.mpr (abs_le.mp (C710.Symbol.step_abs_le h.finite hn k)).2
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity : 0 ≤ c*(1/400:ℝ)^n) hg),
      ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (ha.nonneg _ x) (weight_nonneg _ _)),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc,ENNReal.ofReal_pow (by norm_num)]
    simp only [ENNReal.ofReal_mul (ha.nonneg _ _)]
    have hm (x) := mul_le_mul_left ((ha.positive m x).trans (diagram_le h p _ m x)) (w k x)
    exact (sum_le_sum (s := V) (fun x _ => hm x)).trans ((ENNReal.sum_le_tsum _).trans (hh k hk))
  rw [show 2*(n+1) = 2*n+1+1 by omega]
  exact ⟨aux _ _ (by norm_num) (fun k hk => (hy k hk).1),
    aux _ _ (by norm_num) (fun k hk => (hy k hk).2)⟩

theorem geo400 {f : ℕ → ℝ} {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (h : ∀ i < N, f i ≤ b*(1/400)^i * t) :
    ∑ i ∈ range N, f i ≤ b*(400/399)*t := by
  have hg := ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/400)
    (by norm_num)).mul_left b).mul_right t
  refine (sum_le_sum fun i hi => h i (mem_range.mp hi)).trans
    ((hg.summable.sum_le_tsum (range N) (fun i _ => by positivity)).trans_eq ?_)
  rw [hg.tsum_eq]
  norm_num

theorem local_charges (h : Admissible S) (hn : S.Nonempty)
    (one : AngularRow S V (a 1) (66384/10^6))
    (ev : ∀ n < N, AngularRow S V (a (2*(n+1))) (75/1000*(1/400)^n))
    (od : ∀ n < N, AngularRow S V (a (2*(n+1)+1)) (135/10^5*(1/400)^n)) :
    Charges S V a N := by
  have ht (k) := sub_nonneg.mpr (abs_le.mp (C710.Symbol.step_abs_le h.finite hn k)).2
  constructor
  · intro k hk
    rcases N with _|n
    · simpa [charge] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 678/10000) (ht k))
    unfold charge
    rw [sum_range_succ']
    apply (add_le_add (geo400 (b := 135/10^5) (by norm_num) (ht k) ?_) (one k hk)).trans
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (ht k)
    intro i hi
    exact od i (by omega) k hk
  intro k hk
  unfold charge
  refine (geo400 (b := 75/1000) (by norm_num) (ht k) ?_).trans ?_
  · intro i hi
    exact ev i hi k hk
  exact mul_le_mul_of_nonneg_right (by norm_num) (ht k)


theorem LocalTests.boxes (hd : 7 ≤ d) (h : Admissible S)
    (hu : ∀ i, Pi.single i 1 ∈ S) (lit : Literature S)
    (fin : FiniteBCH h.finite) (hl : LocalTests S) : CosineBoxes S := by
  intro hf hc p hp hpc hi N
  have hi' := hi.imp And.left And.left
  obtain ⟨a,ha⟩ := fin p (region d N) (by simp [region,Deconvolution.box])
  have ho := local_orders hd h hu (lit.decay p hpc) (lit.bk p) hp hpc hi' hc ha hl
  exact ⟨a,ha,local_charges h ⟨_,hu ⟨0,by omega⟩⟩
    (ordinary_one_loss hd h hu (lit.decay p hpc) (lit.bk p) hp hi' hc ha)
    (fun i _ => (ho i).1) (fun i _ => (ho i).2)⟩

end C710.HKS
