module

public import Insertion.BallGap

@[expose] public section


/-! A05, lines 867–871 and 879–882. The zero fibre omits the origin.
In each other fibre pair consecutive sites from the left endpoint. -/
noncomputable section
namespace C710.BallCount

open Symbol Geometry Numeric Finset

variable {d R : ℕ}

def fibres (d R : ℕ) := (fullBall_finite d R).toFinset

theorem mem_fibres (y : Site d) : y ∈ fibres d R ↔ l1 y ≤ R := Set.Finite.mem_toFinset _

def quota (R s : ℕ) := if s = 0 then 2*(R/2) else R-s

def pairs (d R : ℕ) :=
  2*(R/2) + ∑ s ∈ range (R-1), (R-(s+1)) * (size d (s+1) - size d s)

theorem shell (s : ℕ) (hs : s+1 ≤ R) :
    ((fibres d R).filter fun y => l1 y = s+1).card = size d (s+1) - size d s := by
  have he : ((fibres d R).filter fun y => l1 y = s+1) =
      fibres d (s+1) \ fibres d s := by
    ext y
    rw [mem_filter, mem_sdiff, mem_fibres, mem_fibres, mem_fibres]
    omega
  have hsub : fibres d s ⊆ fibres d (s+1) := fun y hy =>
    (mem_fibres y).mpr (Nat.le_succ_of_le ((mem_fibres _).mp hy))
  rw [he,card_sdiff_of_subset hsub]
  simp only [fibres,size, Set.ncard_eq_toFinset_card _ (fullBall_finite _ _)]

theorem pair_count (d R : ℕ) (hr : 0 < R) :
    ∑ y ∈ fibres d R, quota R (l1 y) = pairs d R := by
  have hm : ∀ y ∈ fibres d R, l1 y ∈ range (R+1) := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_fibres y).mp hy))
  rw [← sum_fiberwise_of_maps_to hm, sum_range_succ']
  have hz : ((fibres d R).filter fun y => l1 y = 0) = {0} := by
    ext x
    simp only [mem_filter, mem_fibres, l1_eq_zero, mem_singleton]
    exact ⟨And.right, fun h => ⟨by simp [h,l1],h⟩⟩
  rw [hz, sum_singleton, add_comm, pairs]
  congr 1
  · simp [quota,l1]
  rw [show range R = range (R-1+1) by rw [Nat.sub_add_cancel hr],sum_range_succ]
  have hend : ∑ y ∈ (fibres d R).filter (fun y => l1 y = R-1+1), quota R (l1 y) = 0 := by
    apply sum_eq_zero
    intro y hy
    rw [(mem_filter.mp hy).2, Nat.sub_add_cancel hr,quota,ite_eq_right hr.ne',Nat.sub_self]
  rw [hend,add_zero]
  refine sum_congr rfl fun s hs => ?_
  have hn := mem_range.mp hs
  calc
    _ = ∑ _y ∈ (fibres d R).filter (fun y => l1 y = s+1), (R-(s+1)) := by
      refine sum_congr rfl fun y hy => ?_
      simp [(mem_filter.mp hy).2,quota]
    _ = _ := by rw [sum_const,smul_eq_mul,shell _ (by omega),mul_comm]

def startAt (R s j : ℕ) : ℤ :=
  if s = 0 then 2*(j:ℤ) - 2*(↑(R/2) : ℤ) + (if j < R/2 then 0 else 1)
  else 2*(j:ℤ) - ↑(R-s)

theorem cell_valid {s j b : ℕ} (hs : s ≤ R) (hj : j < quota R s) (hb : b < 2) :
    0 < (startAt R s j + b).natAbs + s ∧ (startAt R s j + b).natAbs + s ≤ R := by
  unfold startAt quota at *
  split_ifs at * <;> omega

theorem cell_inj {s j k b c : ℕ} (hb : b < 2) (hc : c < 2)
    (h : startAt R s j + b = startAt R s k + c) : j = k ∧ b = c := by
  unfold startAt at h
  split_ifs at h <;> omega

abbrev Cell (d : ℕ) := Σ _ : Site d, ℕ × ℕ

def cells (d R : ℕ) : Finset (Cell d) :=
  (fibres d R).sigma fun y => range (quota R (l1 y)) ×ˢ range 2

def endpoint (R : ℕ) (i : Fin (d+1)) (z : Cell d) : Site (d+1) :=
  i.insertNth (startAt R (l1 z.1) z.2.1 + z.2.2) z.1

theorem cell_mem (i : Fin (d+1)) {z : Cell d} (hz : z ∈ cells d R) :
    endpoint R i z ∈ ballSteps (d+1) R := by
  obtain ⟨y,j,b⟩ := z
  simp only [cells,mem_sigma,mem_fibres,mem_product,mem_range] at hz
  have he : l1 (endpoint R i ⟨y,j,b⟩) = (startAt R (l1 y) j + b).natAbs + l1 y := by
    unfold l1
    rw [Fin.sum_univ_succAbove _ i]
    simp only [endpoint,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,l1]
  rw [ballSteps,Set.mem_ofPred_eq,he]
  exact cell_valid hz.1 hz.2.1 hz.2.2

theorem endpoints_unique (i : Fin (d+1)) :
    Set.InjOn (endpoint R i) (cells d R : Set (Cell d)) := by
  rintro ⟨y,j,b⟩ hz ⟨x,k,c⟩ hw he
  simp only [mem_coe,cells,mem_sigma,mem_product,mem_range] at hz hw
  simp only [endpoint,Fin.insertNth_inj] at he
  obtain ⟨he,rfl⟩ := he
  obtain ⟨rfl,rfl⟩ := cell_inj hz.2.2 hw.2.2 he
  rfl

end C710.BallCount
