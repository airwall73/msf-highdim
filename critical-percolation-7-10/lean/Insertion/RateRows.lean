module

public import Insertion.WeightedRows
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section


/-! N24I, P02 and P11–P15, revised lines 707–738 and 758–792.
Integrate the pointwise rate before taking any supremum. The first row
uses N15. Each subsequent row starts with the preceding outer bounds. -/

noncomputable section
namespace C710.Continuation
open Numeric StartingPoint Bootstrap
open scoped ENNReal

def seed (j : Fin 5) : Fin 6 → ℝ :=
  ![initial,limits 0,limits 1,limits 2,limits 3] j

def allowance (j : Fin 5) (i : Fin 6) : ℝ :=
  (smaller j i - seed j i)/(1574/10^6)

theorem margins (j : Fin 5) (i : Fin 6) : 0 ≤ seed j i ∧ 0 ≤ allowance j i := by
  fin_cases j <;> fin_cases i <;> norm_num [allowance,seed,initial,limits,smaller]

theorem at_left (hi : Initial) (j : Fin 5) (he : Earlier j)
    (hl : left j < pc nnSteps) (i : Fin 6) :
    weights (left j) i ≤ ENNReal.ofReal (seed j i) := by
  cases j using Fin.cases with
  | zero =>
    rw [first_left]
    exact hi.weight i
  | succ j =>
    have ha : right j.castSucc = (left j.succ:ℝ) := adjacent rfl
    have hx := he j.castSucc Fin.castSucc_lt_succ (left j.succ)
      ⟨show (left j.castSucc:ℝ) ≤ (left j.succ:ℝ) from (range _).trans_eq ha,ha.ge,hl⟩
    rw [show seed j.succ = limits j.castSucc by fin_cases j <;> rfl]
    exact ((leave_inner hx).2 i).le

def entry (n l : ℕ) (x : Site 10) (t : ℝ) : ℝ :=
  (W (Set.projIcc 0 1 zero_le_one t) n l x).toReal

theorem entry_eq (p : unitInterval) (n l : ℕ) (x : Site 10) :
    entry n l x p = (W p n l x).toReal := by
  rw [entry,Set.projIcc_of_mem _ p.property]

theorem entry_continuous {p : unitInterval} (hp : p < pc nnSteps)
    (a : unitInterval) (n l : ℕ) (x : Site 10) :
    ContinuousOn (entry n l x) (Set.Icc (a:ℝ) (p:ℝ)) := by
  obtain ⟨f,hf,_,_,hc,he⟩ := regular_W hp a n l
  have hm : Set.MapsTo (Set.projIcc 0 1 zero_le_one) (Set.Icc (a:ℝ) (p:ℝ)) (Set.Icc a p) := by
    intro t ht
    rw [Set.projIcc_of_mem _ (show t ∈ Set.Icc (0:ℝ) 1 from
      ⟨a.property.1.trans ht.1,ht.2.trans p.property.2⟩)]
    exact ⟨ht.1,ht.2⟩
  refine ((hc x).comp continuous_projIcc.continuousOn hm).congr ?_
  intro t ht
  dsimp only at he
  rw [entry,he _ (hm ht),ENNReal.toReal_ofReal (hf ..)]
  rfl

/-- Lines 707–738, 769–789. Still needed for each endpoint class are
Russo differentiation and the upper estimate on the normalized rate
from the smaller of the two diagram bounds. -/
def Rate (j : Fin 5) (p : unitInterval) (i : Fin 6) (n l : ℕ) (x : Site 10) : Prop :=
  ∀ t ∈ Set.Ioo (left j:ℝ) (p:ℝ), DifferentiableAt ℝ (entry n l x) t ∧
    deriv (entry n l x) t / 20 ≤ allowance j i

theorem integrate_rate {j : Fin 5} {p : unitInterval} (hp : OnRow j p)
    {i : Fin 6} {n l : ℕ} {x : Site 10} (hr : Rate j p i n l x)
    (hs : W (left j) n l x ≤ ENNReal.ofReal (seed j i)) :
    W p n l x ≤ ENNReal.ofReal (smaller j i) := by
  have hd := margins j i
  have h₀ : entry n l x (left j) ≤ seed j i := by
    rw [entry_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hd.1)
  have hl : (left j:ℝ) ≤ (p:ℝ) := hp.1
  have he : 20 * (right j - (left j:ℝ)) = 1574/10^6 := endpoint_increment j.val
  have hu : entry n l x p - entry n l x (left j) ≤
      20*allowance j i*((p:ℝ)-(left j:ℝ)) := by
    rcases hl.eq_or_lt with heq|hlt
    · rw [heq,sub_self,sub_self,mul_zero]
    obtain ⟨t,ht,he'⟩ := exists_deriv_eq_slope (entry n l x) hlt
      (entry_continuous hp.2.2 _ n l x) (fun t ht => (hr t ht).1.differentiableWithinAt)
    have hh := (hr t ht).2
    rw [he'] at hh
    exact (div_le_iff₀ (sub_pos.mpr hlt)).mp (by linarith)
  have hn := mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2.1 (left j:ℝ))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) hd.2)
  have hb : 20*allowance j i*(right j - (left j:ℝ)) = smaller j i - seed j i := by
    rw [mul_right_comm,he,allowance]
    ring
  have hv : entry n l x p ≤ smaller j i := by linarith
  obtain ⟨f,_,_,_,_,hf⟩ := regular_W hp.2.2 (left j) n l
  have hfin : W p n l x ≠ ⊤ := by
    dsimp only at hf
    rw [hf p ⟨hp.1,le_rfl⟩ x]
    exact ENNReal.ofReal_ne_top
  rw [entry_eq] at hv
  simpa only [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal hv

/-- N24 and N24M, lines 707–738. Rate comparisons for the actual
six weighted diagrams, at each point before taking any supremum. -/
def WeightRates : Prop :=
  ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p →
    Rate j p 0 1 6 0 ∧ (∀ x ≠ 0, Rate j p 1 0 0 x) ∧
    ∀ l : Fin 4, ∀ x ≠ 0, Rate j p l.succ.succ 1 l.val x

theorem WeightRates.rows (h : WeightRates) (hi : Initial) : WeightRows := by
  intro j hj p hp hs
  have h₀ := at_left hi j hj (hp.1.trans_lt hp.2.2)
  obtain ⟨hu,hv,hw⟩ := h j hj p hp hs
  refine ⟨integrate_rate hp hu (h₀ 0), fun x hx => integrate_rate hp (hv x hx) ?_,
    fun l x hx => integrate_rate hp (hw l x hx) ?_⟩
  · apply le_trans _ (h₀ 1)
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
  · apply le_trans _ (h₀ l.succ.succ)
    have he : weights (left j) l.succ.succ = offOriginSup (W (left j) 1 l.val) := by
      fin_cases l <;> rfl
    rw [he]
    exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

end C710.Continuation
