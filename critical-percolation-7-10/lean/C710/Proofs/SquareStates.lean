module

public import C710.Proofs.TriangleFourier

@[expose] public section


/-! Appendix B. The three-state extension count for simple paths. -/
noncomputable section
namespace C710.NoSquare

open MeasureTheory Percolation Coupling Orbit Numeric Finset
open scoped ENNReal

variable {x y a b : Point} {p : unitInterval} {A : Set Point}

structure History where
  last : Point
  prev : Point
  square : Bool

variable {m : History}

structure Good (m : History) : Prop where
  first : m.last ∈ nnSteps
  second : m.prev ∈ nnSteps
  turn : m.prev ≠ -m.last
  closing : m.square → m.prev ≠ m.last

structure Past (m : History) (x : Point) (A : Set Point) : Prop extends Good m where
  one : x-m.last ∈ A
  two : m.prev ≠ m.last → x-m.last-m.prev ∈ A
  three : m.square → x-m.prev ∈ A

def steps := nn.finite.toFinset
def candidates (m : History) := steps.erase (-m.last)
def moves (m : History) := if m.square then (candidates m).erase (-m.prev) else candidates m

def update (m : History) (z : Point) : History := ⟨z,m.last,decide (z = -m.prev)⟩

def first (z : Point) : History := ⟨z,z,false⟩

theorem mem_steps : x ∈ steps ↔ x ∈ nnSteps := nn.finite.mem_toFinset

theorem card_steps : steps.card = 20 := by
  rw [steps,← Set.ncard_eq_toFinset_card _ nn.finite]
  change degree nnSteps = _
  rw [nnSteps,degree_eq_count,radius_one_count]

theorem no_reverse (hx : x ∈ nnSteps) : x ≠ -x := fun he =>
  nn.nonzero ((neg_eq_self.mp he.symm) ▸ hx)

theorem first_past (hx : a ∈ nnSteps) : Past (first a) (x+a) (insert x A) :=
  ⟨⟨hx,hx,no_reverse hx,by simp [first]⟩,by simp [first],by simp [first],by simp [first]⟩

theorem Past.move (h : Past m x A) (hy : y ∈ nnSteps) (hu : x+y ∉ A) : y ∈ moves m := by
  have h1 : y ∈ candidates m := mem_erase.mpr
    ⟨fun he => hu (by rw [he,← sub_eq_add_neg]; exact h.one),mem_steps.mpr hy⟩
  rw [moves]
  split
  · rename_i hs
    exact mem_erase.mpr ⟨fun he => hu (by rw [he,← sub_eq_add_neg]; exact h.three hs),h1⟩
  exact h1

/-- B01, lines 921–929. Remember the immediate predecessor and the
two corners that could complete an elementary square. -/
theorem Past.push (h : Past m x A) (hy' : y ∈ moves m) :
    Past (update m y) (x+y) (insert x A) := by
  have hc : y ∈ candidates m := by
    rw [moves] at hy'
    split at hy'
    · exact (mem_erase.mp hy').2
    exact hy'
  obtain ⟨h1,hy''⟩ := mem_erase.mp hc
  have hy := mem_steps.mp hy''
  have h2 : m.last ≠ -m.prev := fun he => h.turn (by simp [he])
  refine ⟨⟨hy,h.first,fun (he : m.last = -y) => h1 (by simp [he]),?_⟩,?_,?_,?_⟩
  · simp only [update,decide_eq_true_eq]
    intro he
    exact he.symm ▸ h2
  · simp [update]
  · intro _
    simpa [update] using (Set.mem_insert_of_mem x h.one)
  simp only [update,decide_eq_true_eq]
  intro he
  have hn : m.prev ≠ m.last := fun h' => h1 (he.trans (congrArg Neg.neg h'))
  exact Set.mem_insert_of_mem _ (by rw [he,← sub_eq_add_neg,sub_right_comm]; exact h.two hn)

/-- B02, lines 929–934. The three entries of Δh, before division by Δ. -/
def score (r : ℝ) (m : History) :=
  if m.square then 1 else if m.prev = m.last then 1+r+r^2 else 1+r

theorem score_bounds {r : ℝ} (hr : 0 ≤ r) (m : History) :
    1 ≤ score r m ∧ score r m ≤ 1+r+r^2 := by
  unfold score
  split_ifs <;> constructor <;> nlinarith

theorem Good.last_mem (h : Good m) : m.last ∈ candidates m :=
  mem_erase.mpr ⟨no_reverse h.first,mem_steps.mpr h.first⟩

theorem Good.size (h : Good m) : (candidates m).card = 19 := by
  rw [candidates,card_erase_of_mem (mem_steps.mpr (nn.symmetric _ h.first)),card_steps]

theorem plain (r : ℝ) (m : History) (s : Finset Point) (ha : m.last ∈ s)
    (hb : -m.prev ∉ s) :
    ∑ z ∈ s, score r (update m z) =
      1+r+r^2 + ((s.card:ℝ)-1)*(1+r) := by
  rw [← add_sum_erase s _ ha]
  have hn : m.last ≠ -m.prev := fun he => hb (he ▸ ha)
  have he : score r (update m m.last) = 1+r+r^2 := by simp [score,update,hn]
  have hh (z) (hz : z ∈ s.erase m.last) : score r (update m z) = 1+r := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hz
    have h3 : z ≠ -m.prev := fun he' => hb (he' ▸ h2)
    simp [score,update,h3,Ne.symm h1]
  rw [he,sum_congr rfl hh,sum_const,nsmul_eq_mul,card_erase_of_mem ha,
    Nat.cast_sub (card_pos.mpr ⟨_,ha⟩),Nat.cast_one]

/-- B01–B02, lines 921–935. The extension rows are (1,18,0),
(1,17,1) and (1,17,0), with the square-closing direction excluded. -/
theorem Good.transfer (h : Good m) (r : ℝ) :
    delta r + r * ∑ z ∈ moves m, score r (update m z) = score r m := by
  by_cases he : m.prev = m.last
  · have hs : ¬m.square := fun h' => h.closing h' he
    have hh : -m.prev ∉ candidates m := by simp [candidates,he]
    rw [moves,ite_eq_right hs,plain r m _ h.last_mem hh,h.size,score,
      ite_eq_right hs,ite_eq_left he,delta]
    push_cast
    ring
  have hb : -m.prev ∈ candidates m :=
    mem_erase.mpr ⟨neg_injective.ne he,mem_steps.mpr (nn.symmetric _ h.second)⟩
  have ha : m.last ∈ (candidates m).erase (-m.prev) :=
    mem_erase.mpr ⟨fun hh => h.turn (by simp [hh]),h.last_mem⟩
  have hu := plain r m _ ha (notMem_erase _ _)
  rw [card_erase_of_mem hb,h.size] at hu
  by_cases hs : m.square
  · rw [moves,ite_eq_left hs,hu,score,ite_eq_left hs,delta]
    norm_num
    ring
  have hh : score r (update m (-m.prev)) = 1 := by simp [score,update]
  rw [moves,ite_eq_right hs,← add_sum_erase _ _ hb,hh,hu,score,ite_eq_right hs,
    ite_eq_right he,delta]
  norm_num
  ring

end C710.NoSquare
