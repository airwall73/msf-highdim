module

public import C710.Proofs.ContinuationRows
public import C710.Proofs.HKSBootstrap

@[expose] public section


/-! Successive first-exit arguments, including a possibly critical right endpoint. -/
noncomputable section
namespace C710.Continuation

open Numeric StartingPoint Bootstrap
open scoped ENNReal

variable {i j : Fin 5} {p q : unitInterval}

def OnRow (j : Fin 5) (p : unitInterval) : Prop :=
  left j ≤ p ∧ (p:ℝ) ≤ right j ∧ p < pc nnSteps

def Segment (j : Fin 5) (p : unitInterval) : Prop :=
  ∀ q ∈ Set.Icc (left j) p, inBox q (outer j) (limits j)

def Complete (j : Fin 5) : Prop :=
  ∀ p, OnRow j p → inBox p (inner j) (smaller j)

def Earlier (j : Fin 5) : Prop := ∀ i < j, Complete i

/-- INIT and N15, lines 566–576 and 782. The initial Fourier and weighted bounds. -/
structure Initial : Prop where
  fourier : F2 start < 1126388/10^6
  weight : ∀ i, weights start i ≤ ENNReal.ofReal (initial i)

/-- P11–P15, lines 768–800. Each diagram calculation must justify its
printed row throughout an assumed segment, with earlier rows available. -/
def Improvements : Prop :=
  ∀ j, Earlier j → ∀ p, OnRow j p → Segment j p → inBox p (inner j) (smaller j)

theorem leave_inner (hx : inBox p (inner j) (smaller j)) :
    F2 p < outer j ∧ ∀ i, weights p i < ENNReal.ofReal (limits j i) := by
  obtain ⟨_,_,hg,hw⟩ := strict j
  exact ⟨hx.1.trans_lt hg,fun i => (hx.2 i).2.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (hw i).1).mpr (hw i).2)⟩

/-- P02 and P16, lines 782–787. At a subcritical left endpoint,
initialize the first row or use the preceding row at its right endpoint. -/
theorem enter (h : Initial) (he : Earlier j) (hp : left j < pc nnSteps) :
    F2 (left j) < outer j ∧ ∀ i, weights (left j) i < ENNReal.ofReal (limits j i) := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    rw [hj0,first_left]
    exact ⟨h.fourier.trans starts.1, fun i => (h.weight i).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff ((strict 0).2.2.2 i).1).mpr (starts.2 i))⟩
  let i : Fin 5 := ⟨j.val-1,by omega⟩
  have hij : i.val+1 = j.val := Nat.sub_add_cancel (by omega)
  have h' := adjacent hij
  have hle : left i ≤ left j := show (left i:ℝ) ≤ (left j:ℝ) from (range i).trans_eq h'
  have hx := he i (Fin.lt_def.mpr (by omega)) (left j) ⟨hle,h'.ge,hp⟩
  obtain ⟨hf,hw⟩ := leave_inner hx
  obtain ⟨hg,hc⟩ := nesting hij
  exact ⟨hf.trans hg,fun u => (hw u).trans_le (ENNReal.ofReal_le_ofReal (hc u).le)⟩

theorem one_row (h : Initial) (hi : Improvements) (he : Earlier j) : Complete j := by
  intro p hp
  have hl := hp.1.trans_lt hp.2.2
  obtain ⟨hg,hc⟩ := enter h he hl
  obtain ⟨h₁,_,h₂,hw⟩ := strict j
  exact (exit (left j) (right j) (outer j) (inner j) (limits j) (smaller j)
    (range j) hl h₁ (fun i => (hw i).1) hg hc h₂ (fun i => (hw i).2)
    (fun q hl hr hp => hi j he q ⟨hl,hr,hp⟩) p hp.1 hp.2.1 hp.2.2).1

/-- P16, lines 782–805. No application of EXIT is needed on an interval
whose left endpoint has already reached criticality. -/
theorem complete (h : Initial) (hi : Improvements) (j : Fin 5) : Complete j := by
  suffices hs : ∀ n : ℕ, ∀ i : Fin 5, i.val = n → Complete i from hs j.val j rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i he
    exact one_row h hi (fun u hu => ih u.val (he ▸ Fin.lt_def.mp hu) u rfl)

theorem segment (hc : Complete j) (hp : OnRow j p) : Segment j p := by
  intro q hq
  obtain ⟨hg,hw⟩ := leave_inner (hc q ⟨hq.1,(show (q:ℝ) ≤ p from hq.2).trans hp.2.1,
    hq.2.trans_lt hp.2.2⟩)
  exact ⟨hg.le,fun i => ⟨((strict j).2.2.2 i).1.le,(hw i).le⟩⟩

theorem cover (h : start ≤ p) (hu : (p:ℝ) ≤ pTwo + width/20) (hp : p < pc nnSteps) :
    ∃ j, OnRow j p := by
  let t := Finset.univ.filter (fun i : Fin 5 => (p:ℝ) ≤ right i)
  have ht : t.Nonempty := ⟨4,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.trans_eq last_right.symm⟩⟩
  let j := t.min' ht
  refine ⟨j,?_,(Finset.mem_filter.mp (t.min'_mem ht)).2,hp⟩
  by_cases hj : j.val = 0
  · rwa [show j = 0 from Fin.ext hj,first_left]
  let i : Fin 5 := ⟨j.val-1,by omega⟩
  have hij : i.val+1 = j.val := Nat.sub_add_cancel (by omega)
  by_contra! hn
  have hm : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (show (p:ℝ) < (left j:ℝ) from hn).le.trans_eq (adjacent hij).symm⟩
  exact (show i < j from Fin.lt_def.mpr (by omega)).not_ge (t.min'_le i hm)

/-- P16, lines 782–805. Uniform Fourier ceiling 1.25α throughout the
subcritical part of all five intervals, at each nonzero frequency. -/
theorem ceiling (h : Initial) (hi : Improvements) (hl : start ≤ p)
    (hu : (p:ℝ) ≤ pTwo + width/20) (hp : p < pc nnSteps) :
    Inversion.FourierCeiling nnSteps p (5/4*alpha) := by
  obtain ⟨j,hj⟩ := cover hl hu hp
  have hf := (leave_inner (complete h hi j p hj)).1.trans (strict j).2.1
  have ha : 0 < alpha := by norm_num [alpha]
  rw [F2,inv_mul_lt_iff₀ ha] at hf
  intro k hk hk0
  have hne := Criterion.steps_exist (by decide : 0 < 10) nn_admissible
  have hprof : profile nnSteps p k ≤ sSup (profile nnSteps p '' torusBox 10) :=
    le_csSup (profile_bdd nn_admissible hne p) ⟨k,hk,rfl⟩
  have hpos := Symbol.gap_pos nn_admissible.finite (fun i => by
    simp [nnSteps,ballSteps,l1,Pi.single_apply,apply_ite Int.natAbs]) hk hk0
  refine ⟨Lace.positive_fourier nn_admissible (nn_sum hp) k,?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀' hpos,mul_comm (5/4) alpha]
  exact hprof.trans hf.le

end C710.Continuation
