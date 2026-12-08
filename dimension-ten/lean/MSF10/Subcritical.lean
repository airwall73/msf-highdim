import MSF10.Statements
import MSF10.Exploration
import MSF10.PolygonBudget

/-! Statements and proofs for [8], `support/msf_subcritical_9_10.tex` (5 December 2026), and
the refinement at `pTwo` in the Dec6 manuscript. -/

noncomputable section

namespace MSF10

open Filter MeasureTheory Set
open MSF.Highdim (spreadAdj spreadCluster spreadLaw spreadPc)
open WP2 (Site)
open scoped Classical Matrix Topology

namespace Subcritical

/-- The degree minus one, denoted by `s` in [8]. -/
def branching (d : ℕ) : ℝ := 2 * (d : ℝ) - 1

/-- The parameter in [8], lines 35–38. -/
def starParameter (d : ℕ) : ℝ :=
  let D : ℝ := 2 * (d : ℝ)
  let s := branching d
  (1 + ((D - 3) ^ 2 + 1) / (s ^ 4 - s * (s - 1))) / s

/-- A signed coordinate unit step. -/
def UnitStep {d : ℕ} (a : Site d) : Prop := spreadAdj 1 0 a

/-- Perpendicular signed coordinate directions have zero lattice dot product. -/
def Perpendicular {d : ℕ} (a b : Site d) : Prop := ∑ i, a i * b i = 0

/-- A walk specified by its increments has nearest-neighbour steps. -/
def NearestNeighbour {d : ℕ} (w : List (Site d)) : Prop := ∀ a ∈ w, UnitStep a

/-- No contiguous block of `length` steps returns to its starting site. -/
def AvoidsReturn {d : ℕ} (length : ℕ) (w : List (Site d)) : Prop :=
  ∀ i, i + length ≤ w.length → ((w.drop i).take length).sum ≠ 0

/-- A nearest-neighbour walk with no immediate reversal. -/
def Nonbacktracking {d : ℕ} (w : List (Site d)) : Prop :=
  NearestNeighbour w ∧ AvoidsReturn 2 w

/-- A walk with no immediate reversal, including across the join of its last and first steps. -/
def CyclicallyNonbacktracking {d : ℕ} (w : List (Site d)) : Prop :=
  Nonbacktracking w ∧ ∀ a b, w.head? = some a → w.getLast? = some b → a ≠ -b

/-- A nearest-neighbour walk whose successive sites, including the origin, are distinct. -/
def SimplePath {d : ℕ} (w : List (Site d)) : Prop :=
  NearestNeighbour w ∧ (w.scanl (· + ·) 0).Nodup

/-- An oriented rooted simple polygon. The repeated terminal origin is excluded from the
distinctness test. -/
def SimplePolygon {d : ℕ} (w : List (Site d)) : Prop :=
  4 ≤ w.length ∧ NearestNeighbour w ∧ w.sum = 0 ∧ (w.dropLast.scanl (· + ·) 0).Nodup

/-- The first two directions `a,b` of an oriented square. -/
abbrev Square (d : ℕ) := Site d × Site d

/-- The four increments of the square specified by its first two directions. -/
def squareSteps {d : ℕ} (square : Square d) : List (Site d) :=
  [square.1, square.2, -square.1, -square.2]

/-- The direction and successor requirements shared by all inserted squares. -/
def SquareAllowed {d : ℕ} (following : Site d) (square : Square d) : Prop :=
  UnitStep square.1 ∧ UnitStep square.2 ∧ Perpendicular square.1 square.2 ∧ square.2 ≠ following

/-- The square constraints at a single site, with previous directions `A,B` and outgoing
genuine step `w`. An absent `B` permits the improved count in the Dec6 manuscript. -/
def AllowedSquares {d : ℕ} (A : Site d) (B : Option (Site d)) (w : Site d)
    (squares : List (Square d)) : Prop :=
  (∀ square ∈ squares, UnitStep square.1 ∧ UnitStep square.2 ∧
    Perpendicular square.1 square.2) ∧
  (∀ square, squares.head? = some square → square.1 ≠ A ∧ some square.1 ≠ B ∧ square.2 ≠ A) ∧
  squares.IsChain (fun square next => square.2 ≠ next.1) ∧
  ∀ square, squares.getLast? = some square → square.2 ≠ w

/-- Genuine increments preceding position `i` in reverse order. For a polygon the history
wraps around the root. -/
def preceding {d : ℕ} (cyclic : Bool) (w : List (Site d)) (i : ℕ) : List (Site d) :=
  ((if cyclic then w else []) ++ w.take i).reverse

/-- The forbidden direction `B` when the third preceding site is adjacent. -/
def thirdBack {d : ℕ} (history : List (Site d)) : Option (Site d) :=
  let B := -(history.take 3).sum
  if 3 ≤ history.length ∧ UnitStep B then some B else none

/-- An undecorated word with its ordered square lists, one before each genuine step. -/
abbrev Decoration (d : ℕ) := Σ w : List (Site d), Fin w.length → List (Square d)

/-- The constrained decorations of a simple path or a simple polygon of length at least six. -/
def AllowedDecoration {d : ℕ} (initial : Site d) (cyclic : Bool) (data : Decoration d) : Prop :=
  (if cyclic then SimplePolygon data.1 ∧ 6 ≤ data.1.length else SimplePath data.1) ∧
  ∀ i : Fin data.1.length,
    let history := preceding cyclic data.1 i
    let A := -history.headD (-initial)
    AllowedSquares A (thirdBack history) (data.1.get i) (data.2 i)

/-- Insert each ordered square list immediately before the corresponding genuine step. -/
def decorate {d : ℕ} (data : Decoration d) : List (Site d) :=
  (List.finRange data.1.length).flatMap fun i => (data.2 i).flatMap squareSteps ++ [data.1.get i]

/-- Scan from the current site, erasing four steps on a return and keeping one step otherwise. -/
def decode {d : ℕ} : List (Site d) → List (Site d)
  | a :: b :: c :: e :: rest =>
      if a + b + c + e = 0 then decode rest else a :: decode (b :: c :: e :: rest)
  | tail => tail

/-- Decoder correctness and injectivity on the full path and square-list data. -/
def DecoderStatement (d : ℕ) : Prop :=
  ∀ (initial : Site d), UnitStep initial → ∀ cyclic : Bool,
    (∀ data, AllowedDecoration initial cyclic data →
      decode (decorate data) = data.1 ∧ (decorate data).sum = data.1.sum ∧
      (decorate data).length = data.1.length + 4 * (∑ i : Fin data.1.length, (data.2 i).length) ∧
      (if cyclic then CyclicallyNonbacktracking (decorate data) else Nonbacktracking (decorate data))) ∧
    Set.InjOn decorate {data | AllowedDecoration initial cyclic data}

section DecoderProof

variable {d : ℕ}

private theorem unitStep_iff_signed {a : Site d} :
    UnitStep a ↔ ∃ i : Fin d, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ a = Pi.single i e := by
  have hdist : UnitStep a ↔ ∑ i, (a i).natAbs = 1 := by
    simp only [UnitStep, spreadAdj, Pi.zero_apply, zero_sub, Int.natAbs_neg]
    omega
  rw [hdist]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin d)), (a i).natAbs ≠ 0 := by
      by_contra! hz
      simp [Finset.sum_eq_zero hz] at h
    have hle (j : Fin d) : (a j).natAbs ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun k => (a k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have hi' : a i = 1 ∨ a i = -1 := by have := hle i; omega
    refine ⟨i, a i, hi', ?_⟩
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · have hpair : (a i).natAbs + (a j).natAbs ≤ 1 := by
        rw [← h, ← Finset.sum_pair (Ne.symm hj) (f := fun k => (a k).natAbs)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hj' : a j = 0 := by omega
      simp [Pi.single_eq_of_ne hj, hj']
  · rintro ⟨i, e, (rfl | rfl), rfl⟩ <;>
      rw [Finset.sum_eq_single i] <;> simp_all [Pi.single_apply]

private theorem unitStep_neg {a : Site d} (ha : UnitStep a) : UnitStep (-a) := by
  simp only [UnitStep, spreadAdj, Pi.zero_apply, Pi.neg_apply, zero_sub, Int.natAbs_neg] at ha ⊢
  exact ha

private theorem unitStep_ne_neg {a : Site d} (ha : UnitStep a) : a ≠ -a := by
  obtain ⟨i, e, he, rfl⟩ := unitStep_iff_signed.mp ha
  intro heq
  have h := congrFun heq i
  simp at h
  omega

private theorem perpendicular_ne {a b : Site d} (ha : UnitStep a)
    (h : Perpendicular a b) : a ≠ b ∧ a ≠ -b := by
  obtain ⟨i, e, he, rfl⟩ := unitStep_iff_signed.mp ha
  have hb : b i = 0 := by
    have hh : e * b i = 0 := by simpa [Perpendicular, Pi.single_apply, Finset.sum_ite_eq'] using h
    exact (mul_eq_zero.mp hh).resolve_left (by omega)
  constructor <;> intro heq <;> have heq' := congrFun heq i <;> simp [hb] at heq' <;> omega

/-- [PROVED] In a sum of two perpendicular unit steps, both signed directions are forced. -/
private theorem unit_pair_forces {a b x y : Site d} (ha : UnitStep a) (hb : UnitStep b)
    (hp : Perpendicular a b) (hx : UnitStep x) (hy : UnitStep y) (h : x + y = a + b) :
    y = a ∨ y = b := by
  obtain ⟨i, e, he, rfl⟩ := unitStep_iff_signed.mp ha
  obtain ⟨j, f, hf, rfl⟩ := unitStep_iff_signed.mp hb
  obtain ⟨k, g, hg, rfl⟩ := unitStep_iff_signed.mp hx
  obtain ⟨l, u, hu, rfl⟩ := unitStep_iff_signed.mp hy
  have hij : i ≠ j := by
    intro heq
    subst j
    have : e * f = 0 := by
      unfold Perpendicular at hp
      rw [Finset.sum_eq_single i] at hp
      · simpa using hp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rcases mul_eq_zero.mp this with hh | hh <;> omega
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [Pi.add_apply, Pi.single_apply, hij, Ne.symm hij, ite_false, zero_add, add_zero] at hi hj
  by_cases hil : l = i
  · subst l
    have hkj : j = k := by by_contra hne; simp [hne, hij.symm] at hj; omega
    subst k
    left
    simp [hij] at hi
    rw [hi]
  · have hik : i = k := by by_contra hne; simp [hne, Ne.symm hil] at hi; omega
    subst k
    have hjl : j = l := by by_contra hne; simp [hne, hij.symm] at hj; omega
    subst l
    right
    simp [hij.symm] at hj
    rw [hj]

private theorem unit_axis_cases {a b : Site d} (ha : UnitStep a) (hb : UnitStep b) :
    a = b ∨ a = -b ∨ Perpendicular a b := by
  obtain ⟨i, e, he, rfl⟩ := unitStep_iff_signed.mp ha
  obtain ⟨j, f, hf, rfl⟩ := unitStep_iff_signed.mp hb
  by_cases hij : i = j
  · subst j
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by ext k; by_cases hk : k = i <;> simp [hk]))
    · exact Or.inr (Or.inl (by ext k; by_cases hk : k = i <;> simp [hk]))
    · exact Or.inl rfl
  · right; right
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [hij]
    · simp [Pi.single_apply, hk]

/-- [PROVED] Three successive nonbacktracking unit steps end at a neighbour precisely when the
first and third increments are opposite. -/
private theorem unit_triple_iff {a b c : Site d} (ha : UnitStep a) (hb : UnitStep b) (hc : UnitStep c)
    (hab : a ≠ -b) (hbc : b ≠ -c) : UnitStep (a + b + c) ↔ c = -a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases unit_axis_cases ha hb with rfl | hrev | hp
    · obtain ⟨i, e, he, rfl⟩ := unitStep_iff_signed.mp ha
      obtain ⟨j, f, hf, rfl⟩ := unitStep_iff_signed.mp hc
      obtain ⟨k, g, hg, heq⟩ := unitStep_iff_signed.mp h
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.single_apply, ite_true] at hi
      have hij : i = j := by by_contra hn; simp [hn] at hi; split at hi <;> omega
      subst j
      have hf' : f = -e := by simp at hi; split at hi <;> omega
      rw [hf']
      ext l
      by_cases hl : l = i <;> simp [hl]
    · exact (hab hrev).elim
    · have hforce := unit_pair_forces ha hb hp h (unitStep_neg hc) (by abel : a + b + c + -c = a + b)
      rcases hforce with hca | hcb
      · simpa using congrArg Neg.neg hca
      · exact (hbc hcb.symm).elim
  · rw [h]
    simpa [add_right_comm a b, add_assoc, add_comm a b] using hb

private theorem scanl_sum_getElem (w : List (Site d)) (x : Site d) {i : ℕ}
    (hi : i < (w.scanl (· + ·) x).length) : (w.scanl (· + ·) x)[i] = x + (w.take i).sum := by
  induction w generalizing x i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst i
    simp
  | cons a w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.scanl_cons, List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih, add_assoc]

private theorem prefix_sum_ne {w : List (Site d)} (h : (w.scanl (· + ·) 0).Nodup)
    {i j : ℕ} (hij : i < j) (hj : j ≤ w.length) : (w.take i).sum ≠ (w.take j).sum := by
  have hi' : i < (w.scanl (· + ·) 0).length := by simp; omega
  have hj' : j < (w.scanl (· + ·) 0).length := by simp; omega
  intro heq
  have hget : (w.scanl (· + ·) 0)[i] = (w.scanl (· + ·) 0)[j] := by
    simpa only [scanl_sum_getElem, zero_add] using heq
  exact hij.ne ((List.nodup_iff_injective_get.mp h) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hget
    |> congrArg Fin.val)

private theorem prefix_sum_ne_polygon {w : List (Site d)} (h : SimplePolygon w)
    {i j : ℕ} (hij : i < j) (hj : j < w.length) : (w.take i).sum ≠ (w.take j).sum := by
  have hlen : j ≤ w.dropLast.length := by simp; omega
  have ht (n : ℕ) (hn : n ≤ j) : w.dropLast.take n = w.take n := by
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
  simpa only [ht i hij.le, ht j le_rfl] using prefix_sum_ne h.2.2.2 hij hlen

private theorem prefix_sum_add_block (w : List (Site d)) (i n : ℕ) :
    (w.take i).sum + ((w.drop i).take n).sum = (w.take (i + n)).sum := by
  rw [← List.sum_append, ← List.take_add]

private theorem SimplePath.avoidsReturn {w : List (Site d)} (h : SimplePath w)
    {n : ℕ} (hn : 0 < n) : AvoidsReturn n w := by
  intro i hi heq
  apply prefix_sum_ne h.2 (show i < i + n by omega) hi
  simpa [heq] using prefix_sum_add_block w i n

private theorem SimplePolygon.avoidsReturn {w : List (Site d)} (h : SimplePolygon w)
    {n : ℕ} (hn : 0 < n) (hnw : n < w.length) : AvoidsReturn n w := by
  intro i hi heq
  have hs : (w.take i).sum = (w.take (i + n)).sum := by
    simpa [heq] using prefix_sum_add_block w i n
  rcases Nat.lt_or_eq_of_le hi with hl | hl
  · exact prefix_sum_ne_polygon h (by omega) hl hs
  · have hs' : (w.take i).sum = 0 := by
      simpa [hl, h.2.2.1] using hs
    exact prefix_sum_ne_polygon h (i := 0) (j := i) (by omega) (by omega) (by simpa using hs'.symm)

private theorem avoidsReturn_tail {n : ℕ} {a : Site d} {w : List (Site d)}
    (h : AvoidsReturn n (a :: w)) : AvoidsReturn n w :=
  fun i hi => h (i + 1) (by simp; omega)

private theorem avoidsReturn_two_iff {w : List (Site d)} :
    AvoidsReturn 2 w ↔ w.IsChain (fun a b => a ≠ -b) := by
  induction w using List.twoStepInduction with
  | nil => simp [AvoidsReturn]
  | singleton a => simp [AvoidsReturn]
  | cons_cons a b w _ ih =>
    rw [List.isChain_cons_cons, ← ih]
    constructor
    · intro h
      refine ⟨?_, avoidsReturn_tail h⟩
      simpa [add_eq_zero_iff_eq_neg] using h 0 (by simp)
    · rintro ⟨hab, h⟩ (i | i) hi
      · simpa [add_eq_zero_iff_eq_neg] using hab
      · exact h i (by simp only [List.length_cons] at hi ⊢; omega)

private abbrev Block (d : ℕ) := List (Square d) × Site d

private def blockWord (b : Block d) : List (Site d) := b.1.flatMap squareSteps ++ [b.2]

private def expandBlocks (blocks : List (Block d)) : List (Site d) := blocks.flatMap blockWord

private theorem expandBlocks_cons (b : Block d) (blocks : List (Block d)) :
    expandBlocks (b :: blocks) = blockWord b ++ expandBlocks blocks := rfl

private def blocksOf (data : Decoration d) : List (Block d) :=
  List.ofFn fun i => (data.2 i, data.1.get i)

private theorem expand_blocksOf (data : Decoration d) : expandBlocks (blocksOf data) = decorate data := by
  simp [expandBlocks, blocksOf, blockWord, decorate, List.ofFn_eq_map, List.flatMap_map]

private theorem genuine_blocksOf (data : Decoration d) : (blocksOf data).map Prod.snd = data.1 := by
  apply List.ext_getElem <;> simp [blocksOf]

private def BlocksAllowed (initial : Site d) : List (Site d) → List (Block d) → Prop
  | _, [] => True
  | history, (squares, w) :: blocks =>
    AllowedSquares (-history.headD (-initial)) (thirdBack history) w squares ∧
      BlocksAllowed initial (w :: history) blocks

private theorem blocksAllowed_of_local (initial : Site d) (past : List (Site d)) (blocks : List (Block d))
    (h : ∀ i : Fin blocks.length,
      let history := (past ++ (blocks.map Prod.snd).take i).reverse
      AllowedSquares (-history.headD (-initial)) (thirdBack history) blocks[i].2 blocks[i].1) :
    BlocksAllowed initial past.reverse blocks := by
  induction blocks generalizing past with
  | nil => trivial
  | cons b blocks ih =>
    rcases b with ⟨squares, w⟩
    refine ⟨?_, ?_⟩
    · simpa using h ⟨0, by simp⟩
    · rw [show w :: past.reverse = (past ++ [w]).reverse by simp]
      apply ih
      intro i
      simpa [List.append_assoc] using h i.succ

private theorem allowed_blocksOf {initial : Site d} {cyclic : Bool} {data : Decoration d}
    (h : AllowedDecoration initial cyclic data) :
    BlocksAllowed initial (if cyclic then data.1 else []).reverse (blocksOf data) := by
  apply blocksAllowed_of_local
  intro i
  have hi : (i : ℕ) < data.1.length := by simpa [blocksOf] using i.isLt
  have hg : (blocksOf data)[i] = (data.2 ⟨i, hi⟩, data.1.get ⟨i, hi⟩) := by
    change (List.ofFn (fun j => (data.2 j, data.1.get j)))[(i : ℕ)] = _
    rw [List.getElem_ofFn]
  simp only [genuine_blocksOf]
  simpa only [hg, preceding] using h.2 ⟨i, hi⟩

private def parseMarks : List (Site d) → List (Square d ⊕ Site d)
  | a :: b :: c :: e :: rest =>
    if a + b + c + e = 0 then .inl (a, b) :: parseMarks rest
    else .inr a :: parseMarks (b :: c :: e :: rest)
  | tail => tail.map Sum.inr

private def genuineMark : Square d ⊕ Site d → Option (Site d) :=
  fun
  | .inl _ => none
  | .inr a => some a

@[simp] private theorem genuineMark_inl (s : Square d) : genuineMark (.inl s) = none := rfl

@[simp] private theorem genuineMark_inr (a : Site d) : genuineMark (.inr a) = some a := rfl

private theorem genuine_parseMarks (w : List (Site d)) :
    (parseMarks w).filterMap genuineMark = decode w := by
  fun_induction parseMarks with
  | case1 a b c e rest heq ih => simpa [decode, heq, List.filterMap_cons] using ih
  | case2 a b c e rest heq ih => simpa [decode, heq] using congrArg (List.cons a) ih
  | case3 tail h =>
    match tail with
    | [] | [_] | [_, _] | [_, _, _] => simp [decode]
    | a :: b :: c :: e :: rest => exact False.elim (h a b c e rest rfl)

private def blockMarks (blocks : List (Block d)) : List (Square d ⊕ Site d) :=
  blocks.flatMap fun b => b.1.map Sum.inl ++ [Sum.inr b.2]

private def groupMarks : List (Square d ⊕ Site d) → List (Block d)
  | [] => []
  | .inr w :: rest => ([], w) :: groupMarks rest
  | .inl q :: rest =>
    match groupMarks rest with
    | [] => []
    | (qs, w) :: blocks => (q :: qs, w) :: blocks

private theorem groupMarks_append (qs : List (Square d)) (w : Site d) (rest : List (Square d ⊕ Site d)) :
    groupMarks (qs.map Sum.inl ++ Sum.inr w :: rest) = (qs, w) :: groupMarks rest := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [groupMarks, ih]

private theorem group_blockMarks (blocks : List (Block d)) : groupMarks (blockMarks blocks) = blocks := by
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    rcases b with ⟨qs, w⟩
    simpa [blockMarks, List.append_assoc, groupMarks_append] using congrArg (List.cons (qs, w)) ih

private theorem genuine_blockMarks (blocks : List (Block d)) :
    (blockMarks blocks).filterMap genuineMark = blocks.map Prod.snd := by
  have hs (qs : List (Square d)) : (qs.map Sum.inl).filterMap genuineMark = [] := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [List.filterMap_cons, ih]
  induction blocks with
  | nil => rfl
  | cons b blocks ih => simpa [blockMarks, hs] using congrArg (List.cons b.2) ih

private theorem parseMarks_squares (qs : List (Square d)) (w : List (Site d)) :
    parseMarks (qs.flatMap squareSteps ++ w) = qs.map Sum.inl ++ parseMarks w := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨a, b⟩
    simp [squareSteps, parseMarks, ih]

private theorem parseMarks_genuine (a : Site d) (w : List (Site d))
    (h : 4 ≤ (a :: w).length → ((a :: w).take 4).sum ≠ 0) :
    parseMarks (a :: w) = Sum.inr a :: parseMarks w := by
  match w with
  | [] | [_] | [_, _] => simp [parseMarks]
  | b :: c :: e :: rest =>
    have h' : a + b + c + e ≠ 0 := by
      simpa [add_assoc] using h (by simp)
    simp only [parseMarks, ite_eq_right h']

/-- [PROVED] A four-step return beginning at a genuine increment cannot reach the first square after
one, two or three genuine increments. Four genuine increments cannot return either. -/
private theorem genuine_no_false_erasure {initial a : Site d} {history : List (Site d)}
    (blocks : List (Block d)) (h : BlocksAllowed initial (a :: history) blocks)
    (hunit : NearestNeighbour (a :: blocks.map Prod.snd))
    (havoid : AvoidsReturn 4 (a :: blocks.map Prod.snd))
    (hlen : 4 ≤ (a :: expandBlocks blocks).length) : ((a :: expandBlocks blocks).take 4).sum ≠ 0 := by
  rcases blocks with _ | ⟨⟨qs₁, b⟩, blocks⟩
  · simp [expandBlocks] at hlen
  rcases qs₁ with _ | ⟨⟨u, v⟩, qs₁⟩
  · rcases blocks with _ | ⟨⟨qs₂, c⟩, blocks⟩
    · simp [expandBlocks, blockWord] at hlen
    rcases qs₂ with _ | ⟨⟨u, v⟩, qs₂⟩
    · rcases blocks with _ | ⟨⟨qs₃, e⟩, blocks⟩
      · simp [expandBlocks, blockWord] at hlen
      rcases qs₃ with _ | ⟨⟨u, v⟩, qs₃⟩
      · simpa [expandBlocks, blockWord] using havoid 0 (by simp)
      · have hu := (h.2.2.1.1 (u, v) (by simp)).1
        intro hz
        have hsum : a + (b + (c + u)) = 0 := by
          simpa [expandBlocks, blockWord, squareSteps] using hz
        have heq : -(c + (b + a)) = u := by
          symm
          apply add_eq_zero_iff_eq_neg.mp
          simpa [add_comm, add_left_comm, add_assoc] using hsum
        have hthird : thirdBack (c :: b :: a :: history) = some u := by
          simp [thirdBack, heq, hu]
        exact (h.2.2.1.2.1 (u, v) rfl).2.1 hthird.symm
    · obtain ⟨hu, hv, hp⟩ := h.2.1.1 (u, v) (by simp)
      intro hz
      have hsum : a + (b + (u + v)) = 0 := by
        simpa [expandBlocks, blockWord, squareSteps] using hz
      have heq : -a + -b = u + v := by
        rw [← neg_add, eq_comm, eq_neg_iff_add_eq_zero]
        simpa [add_comm, add_left_comm, add_assoc] using hsum
      have hforce := unit_pair_forces hu hv hp (unitStep_neg (hunit a (by simp)))
        (unitStep_neg (hunit b (by simp))) heq
      have hfirst := h.2.1.2.1 (u, v) rfl
      exact hforce.elim (fun hh => hfirst.1 hh.symm) (fun hh => hfirst.2.2 hh.symm)
  · intro hz
    have hsum : a + (u + (v + -u)) = 0 := by
      simpa [expandBlocks, blockWord, squareSteps] using hz
    have hsum' : v + a = 0 := by convert hsum using 1; abel
    exact (h.1.2.1 (u, v) rfl).2.2 (add_eq_zero_iff_eq_neg.mp hsum')

private theorem parse_expandBlocks {initial : Site d} {history : List (Site d)} (blocks : List (Block d))
    (h : BlocksAllowed initial history blocks) (hunit : NearestNeighbour (blocks.map Prod.snd))
    (havoid : AvoidsReturn 4 (blocks.map Prod.snd)) : parseMarks (expandBlocks blocks) = blockMarks blocks := by
  induction blocks generalizing history with
  | nil => rfl
  | cons b blocks ih =>
    rcases b with ⟨qs, a⟩
    have htail : NearestNeighbour (blocks.map Prod.snd) := fun x hx => hunit x (List.mem_cons_of_mem _ hx)
    have hkeep := parseMarks_genuine a (expandBlocks blocks) (genuine_no_false_erasure blocks h.2 hunit havoid)
    change parseMarks ((qs.flatMap squareSteps ++ [a]) ++ expandBlocks blocks) = _
    rw [List.append_assoc, List.singleton_append, parseMarks_squares, hkeep,
      ih h.2 htail (avoidsReturn_tail havoid)]
    simp [blockMarks, List.append_assoc]

private theorem chain_square_run (qs : List (Square d)) {w : Site d} {tail : List (Site d)}
    (htail : (w :: tail).IsChain (fun a b => a ≠ -b))
    (hunit : ∀ q ∈ qs, UnitStep q.1 ∧ UnitStep q.2 ∧ Perpendicular q.1 q.2)
    (hchain : qs.IsChain (fun q next => q.2 ≠ next.1))
    (hlast : ∀ q, qs.getLast? = some q → q.2 ≠ w) :
    (qs.flatMap squareSteps ++ w :: tail).IsChain (fun a b => a ≠ -b) := by
  induction qs with
  | nil => exact htail
  | cons q qs ih =>
    rcases q with ⟨a, b⟩
    have hq := hunit (a, b) (by simp)
    have hab := perpendicular_ne hq.1 hq.2.2
    have hrest := ih (fun q hq => hunit q (List.mem_cons_of_mem _ hq)) hchain.tail (by
      intro q hq
      exact hlast q (by simp [List.getLast?_cons, hq]))
    have hnext : ∀ t ∈ (qs.flatMap squareSteps ++ w :: tail).head?, -b ≠ -t := by
      intro t ht
      have hbt : b ≠ t := by
        rcases qs with _ | ⟨q, qs⟩
        · have : w = t := by simpa using ht
          subst t
          exact hlast (a, b) rfl
        · have : q.1 = t := by simpa [squareSteps] using ht
          subst t
          exact hchain.rel
      exact fun he => hbt (by simpa using congrArg Neg.neg he)
    have hba : b ≠ -(-a) := by simpa using Ne.symm hab.1
    have hneg : -a ≠ -(-b) := fun he => hab.2 (by simpa using congrArg Neg.neg he)
    change (a :: b :: -a :: -b :: _).IsChain _
    exact .cons_cons hab.2 (.cons_cons hba (.cons_cons hneg (hrest.cons hnext)))

private theorem expand_chain {initial : Site d} {history : List (Site d)} (blocks : List (Block d))
    (h : BlocksAllowed initial history blocks)
    (hgen : (history.head?.toList ++ blocks.map Prod.snd).IsChain (fun a b => a ≠ -b)) :
    (history.head?.toList ++ expandBlocks blocks).IsChain (fun a b => a ≠ -b) := by
  induction blocks generalizing history with
  | nil => exact hgen
  | cons b blocks ih =>
    rcases b with ⟨qs, a⟩
    have hgentail : (a :: blocks.map Prod.snd).IsChain (fun a b => a ≠ -b) := hgen.right_of_append
    have htail := ih h.2 hgentail
    have hsq := chain_square_run qs htail h.1.1 h.1.2.2.1 h.1.2.2.2
    rcases history with _ | ⟨prev, history⟩
    · simpa [expandBlocks, blockWord, List.append_assoc] using hsq
    · change (prev :: ((qs.flatMap squareSteps ++ [a]) ++ expandBlocks blocks)).IsChain _
      rw [List.append_assoc, List.singleton_append]
      apply hsq.cons
      intro t ht
      rcases qs with _ | ⟨q, qs⟩
      · have : a = t := by simpa using ht
        subst t
        exact hgen.rel
      · have : q.1 = t := by simpa [squareSteps] using ht
        subst t
        intro heq
        exact (h.1.2.1 q rfl).1 (by simpa using congrArg Neg.neg heq.symm)

private theorem expand_nearest (blocks : List (Block d)) {initial : Site d} {history : List (Site d)}
    (h : BlocksAllowed initial history blocks) (hw : NearestNeighbour (blocks.map Prod.snd)) :
    NearestNeighbour (expandBlocks blocks) := by
  induction blocks generalizing history with
  | nil => simp [NearestNeighbour, expandBlocks]
  | cons b blocks ih =>
    rcases b with ⟨qs, a⟩
    intro x hx
    simp only [expandBlocks, List.flatMap_cons, blockWord, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
      have hu := h.1.1 q hq
      simp [squareSteps] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hu.1
      · exact hu.2.1
      · exact unitStep_neg hu.1
      · exact unitStep_neg hu.2.1
    · exact hw _ (by simp)
    · exact ih h.2 (fun y hy => hw y (List.mem_cons_of_mem _ hy)) x hx

private theorem expand_sum (blocks : List (Block d)) :
    (expandBlocks blocks).sum = (blocks.map Prod.snd).sum := by
  have hsq (qs : List (Square d)) : (qs.flatMap squareSteps).sum = 0 := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp [squareSteps, ih]
  induction blocks with
  | nil => rfl
  | cons b blocks ih => simp [expandBlocks_cons, blockWord, hsq, ih]

private theorem expand_length (blocks : List (Block d)) :
    (expandBlocks blocks).length = blocks.length + 4 * (blocks.map (fun b => b.1.length)).sum := by
  have hsq (qs : List (Square d)) : (qs.flatMap squareSteps).length = 4 * qs.length := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [squareSteps, ih]; omega
  induction blocks with
  | nil => rfl
  | cons b blocks ih =>
    simp [expandBlocks_cons, blockWord, hsq, ih]
    omega

private theorem expand_last (blocks : List (Block d)) :
    (expandBlocks blocks).getLast? = (blocks.map Prod.snd).getLast? := by
  induction blocks using List.reverseRecOn with
  | nil => rfl
  | append_singleton blocks b _ => simp [expandBlocks, blockWord]

private theorem polygon_join {w : List (Site d)} (h : SimplePolygon w) {a b : Site d}
    (ha : w.head? = some a) (hb : w.getLast? = some b) : b ≠ -a := by
  have hlen := h.1
  have hfirst : (w.take 1).sum = a := by cases w <;> simp_all
  have hlast : (w.take (w.length - 1)).sum = -b := by
    obtain ⟨stem, rfl⟩ := List.getLast?_eq_some_iff.mp hb
    have hs : stem.sum + b = 0 := by simpa using h.2.2.1
    simpa using add_eq_zero_iff_eq_neg.mp hs
  intro heq
  apply prefix_sum_ne_polygon h (i := 1) (j := w.length - 1) (by omega) (by omega)
  simp [hfirst, hlast, heq]

private theorem blocksOf_injective : Function.Injective (blocksOf (d := d)) := by
  rintro ⟨w, qs⟩ ⟨w', qs'⟩ heq
  have hw : w = w' := by simpa [genuine_blocksOf] using congrArg (List.map Prod.snd) heq
  subst w'
  congr
  funext i
  have he := congrArg (fun bs : List (Block d) => bs[(i : ℕ)]?) heq
  simpa [blocksOf] using he

/-- [PROVED] The four-step decoder recovers the path and its ordered squares in every dimension. -/
theorem decoder_correct : DecoderStatement d := by
  intro initial _ cyclic
  have hparse (data : Decoration d) (hd : AllowedDecoration initial cyclic data) :
      parseMarks (decorate data) = blockMarks (blocksOf data) := by
    have hw : NearestNeighbour data.1 ∧ AvoidsReturn 4 data.1 := by
      cases cyclic
      · exact ⟨hd.1.1, hd.1.avoidsReturn (by decide)⟩
      · exact ⟨hd.1.1.2.1, hd.1.1.avoidsReturn (by decide) (by have := hd.1.2; omega)⟩
    rw [← expand_blocksOf]
    exact parse_expandBlocks _ (allowed_blocksOf hd) (by simpa only [genuine_blocksOf] using hw.1)
      (by simpa only [genuine_blocksOf] using hw.2)
  refine ⟨?_, ?_⟩
  · intro data hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← genuine_parseMarks, hparse data hd, genuine_blockMarks, genuine_blocksOf]
    · rw [← expand_blocksOf, expand_sum, genuine_blocksOf]
    · rw [← expand_blocksOf, expand_length]
      simp [blocksOf, List.sum_ofFn]
    · have hallow := allowed_blocksOf hd
      rcases cyclic with _ | _
      · change Nonbacktracking (decorate data)
        have hw : SimplePath data.1 := hd.1
        have hg := avoidsReturn_two_iff.mp (hw.avoidsReturn (n := 2) (by decide))
        rw [← expand_blocksOf]
        exact ⟨expand_nearest _ hallow (by simpa only [genuine_blocksOf] using hw.1),
          avoidsReturn_two_iff.mpr (expand_chain _ hallow (by simpa [genuine_blocksOf] using hg))⟩
      · change CyclicallyNonbacktracking (decorate data)
        obtain ⟨hw, hlen⟩ := hd.1
        have hg := avoidsReturn_two_iff.mp (hw.avoidsReturn (n := 2) (by decide) (by omega))
        have hh : (data.1.reverse.head?.toList ++ data.1).IsChain (fun a b => a ≠ -b) := by
          rw [List.head?_reverse]
          generalize hb : data.1.getLast? = last
          cases last with
          | none => exact hg
          | some b => exact hg.cons (fun a ha => polygon_join hw ha hb)
        have hc := expand_chain _ hallow (by simpa only [ite_true, genuine_blocksOf] using hh)
        rw [← expand_blocksOf]
        refine ⟨⟨expand_nearest _ hallow (by simpa only [genuine_blocksOf] using hw.2.1),
          avoidsReturn_two_iff.mpr hc.right_of_append⟩, ?_⟩
        intro a b ha hb hab
        rw [expand_last, genuine_blocksOf] at hb
        have hc' : (b :: expandBlocks (blocksOf data)).IsChain (fun a b => a ≠ -b) := by
          simpa [List.head?_reverse, hb] using hc
        exact hc'.rel_head? ha (by simpa using congrArg Neg.neg hab.symm)
  · intro data hd other ho heq
    apply blocksOf_injective
    rw [← group_blockMarks (blocksOf data), ← group_blockMarks (blocksOf other),
      ← hparse data hd, ← hparse other ho, heq]

end DecoderProof

/-- The number `N_n(x)` of nonbacktracking walks from zero to `x` in `n` steps. -/
def nbCount {d : ℕ} (n : ℕ) (x : Site d) : ℕ :=
  {w : List (Site d) | w.length = n ∧ w.sum = x ∧ Nonbacktracking w}.ncard

section FiniteWords

variable {d : ℕ}

private def signedStep (i : Fin d × Bool) : Site d := Pi.single i.1 (if i.2 then 1 else -1)

private theorem signedStep_injective : Function.Injective (signedStep (d := d)) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := congrFun h i
  have hij : i = j := by
    by_contra hn
    cases b <;> simp [signedStep, hn] at hi
  subst j
  cases b <;> cases c <;> simp_all [signedStep]

private def unitSteps (d : ℕ) : Finset (Site d) := Finset.univ.map ⟨signedStep, signedStep_injective⟩

private theorem mem_unitSteps {a : Site d} : a ∈ unitSteps d ↔ UnitStep a := by
  rw [unitStep_iff_signed]
  constructor
  · intro h
    obtain ⟨⟨i, b⟩, -, rfl⟩ := Finset.mem_map.mp h
    cases b
    · exact ⟨i, -1, Or.inr rfl, rfl⟩
    · exact ⟨i, 1, Or.inl rfl, rfl⟩
  · rintro ⟨i, e, (rfl | rfl), rfl⟩
    · exact Finset.mem_map.mpr ⟨(i, true), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_map.mpr ⟨(i, false), Finset.mem_univ _, rfl⟩

private theorem card_unitSteps (d : ℕ) : (unitSteps d).card = 2 * d := by
  simp [unitSteps, Nat.mul_comm]

private theorem nearest_cons {a : Site d} {w : List (Site d)} :
    NearestNeighbour (a :: w) ↔ UnitStep a ∧ NearestNeighbour w := by
  simp [NearestNeighbour]

private def prependEmbedding : (List (Site d) × Site d) ↪ List (Site d) where
  toFun x := x.2 :: x.1
  inj' := by rintro ⟨w, a⟩ ⟨w', a'⟩ h; simpa [and_comm] using h

@[simp] private theorem prependEmbedding_apply (w : List (Site d)) (a : Site d) :
    prependEmbedding (w, a) = a :: w := rfl

private def nnWords (d : ℕ) : ℕ → Finset (List (Site d))
  | 0 => {[]}
  | n + 1 => ((nnWords d n).product (unitSteps d)).map prependEmbedding

private theorem mem_nnWords (w : List (Site d)) (n : ℕ) :
    w ∈ nnWords d n ↔ w.length = n ∧ NearestNeighbour w := by
  induction n generalizing w with
  | zero => cases w <;> simp [nnWords, NearestNeighbour]
  | succ n ih =>
    cases w <;> simp [nnWords, Finset.mem_map, Finset.mem_product, ih,
      mem_unitSteps, nearest_cons, and_left_comm, and_comm, and_assoc]

private def nbWords (d n : ℕ) : Finset (List (Site d)) :=
  (nnWords d n).filter (fun w => w.IsChain (fun a b => a ≠ -b))

private theorem mem_nbWords {w : List (Site d)} {n : ℕ} :
    w ∈ nbWords d n ↔ w.length = n ∧ Nonbacktracking w := by
  simp [nbWords, mem_nnWords, Nonbacktracking, avoidsReturn_two_iff, and_assoc]

private def nbEnding (n : ℕ) (x : Site d) : Finset (List (Site d)) := (nbWords d n).filter (fun w => w.sum = x)

private theorem mem_nbEnding {w : List (Site d)} {n : ℕ} {x : Site d} :
    w ∈ nbEnding n x ↔ w.length = n ∧ w.sum = x ∧ Nonbacktracking w := by
  simp [nbEnding, mem_nbWords, and_left_comm, and_comm, and_assoc]

private theorem nbCount_eq_card (n : ℕ) (x : Site d) : nbCount n x = (nbEnding n x).card := by
  have h : {w : List (Site d) | w.length = n ∧ w.sum = x ∧ Nonbacktracking w} = ↑(nbEnding n x) :=
    Set.ext fun _ => mem_nbEnding.symm
  rw [nbCount, h, Set.ncard_coe_finset]

private def prependDirections (w : List (Site d)) : Finset (Site d) :=
  (unitSteps d).filter fun a => ∀ b ∈ w.head?, a ≠ -b

private theorem mem_prependDirections {a : Site d} {w : List (Site d)} :
    a ∈ prependDirections w ↔ UnitStep a ∧ ∀ b ∈ w.head?, a ≠ -b := by
  simp [prependDirections, mem_unitSteps]

private theorem card_prependDirections {w : List (Site d)} (hw : NearestNeighbour w) :
    (prependDirections w).card = if w = [] then 2 * d else 2 * d - 1 := by
  cases w with
  | nil => simp [prependDirections, card_unitSteps]
  | cons a w =>
    have hset : prependDirections (a :: w) = (unitSteps d).erase (-a) := by
      ext b
      simp [prependDirections, and_comm]
    rw [hset, Finset.card_erase_of_mem (mem_unitSteps.mpr (unitStep_neg (hw _ (by simp))))]
    simp [card_unitSteps]

private theorem card_nbWords_succ (n : ℕ) :
    (nbWords d (n + 1)).card = ∑ w ∈ nbWords d n, (prependDirections w).card := by
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun v _ => v.2 :: v.1)
  · rintro ⟨w, a⟩ hw
    obtain ⟨hw, ha⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hlen, hnn, hnb⟩ := mem_nbWords.mp hw
    obtain ⟨ha, hout⟩ := mem_prependDirections.mp ha
    exact mem_nbWords.mpr ⟨by simp [hlen], nearest_cons.mpr ⟨ha, hnn⟩,
      avoidsReturn_two_iff.mpr ((avoidsReturn_two_iff.mp hnb).cons hout)⟩
  · rintro ⟨w, a⟩ _ ⟨w', a'⟩ _ heq
    simpa [and_comm] using heq
  · intro v hv
    cases v with
    | nil => have := (mem_nbWords.mp hv).1; simp at this
    | cons a w =>
      obtain ⟨hlen, hnn, hnb⟩ := mem_nbWords.mp hv
      have h := List.isChain_cons.mp (avoidsReturn_two_iff.mp hnb)
      exact ⟨⟨w, a⟩, Finset.mem_sigma.mpr
        ⟨mem_nbWords.mpr ⟨by simpa using hlen, (nearest_cons.mp hnn).2, avoidsReturn_two_iff.mpr h.2⟩,
         mem_prependDirections.mpr ⟨(nearest_cons.mp hnn).1, h.1⟩⟩, rfl⟩

private theorem card_nbWords_dd (n : ℕ) : (nbWords dd (n + 1)).card = 20 * 19 ^ n := by
  induction n with
  | zero =>
    rw [card_nbWords_succ]
    have h : nbWords dd 0 = {[]} := by
      ext w
      cases w <;> simp [mem_nbWords, Nonbacktracking, NearestNeighbour, avoidsReturn_two_iff]
    rw [h, Finset.sum_singleton, card_prependDirections (w := []) (by simp [NearestNeighbour])]
    norm_num [dd]
  | succ n ih =>
    rw [card_nbWords_succ]
    calc
      _ = ∑ w ∈ nbWords dd (n + 1), 19 := by
        apply Finset.sum_congr rfl
        intro w hw
        obtain ⟨hlen, hnn, -⟩ := mem_nbWords.mp hw
        have hne : w ≠ [] := by rintro rfl; simp at hlen
        simp [card_prependDirections hnn, hne, dd]
      _ = _ := by simp [ih, pow_succ, Nat.mul_assoc]

private theorem mem_nbEnding_cons {a x : Site d} {w : List (Site d)} {n : ℕ} :
    a :: w ∈ nbEnding (n + 1) x ↔ w ∈ nbEnding n (x - a) ∧ a ∈ prependDirections w := by
  have hs : a + w.sum = x ↔ w.sum = x - a := by rw [eq_sub_iff_add_eq, add_comm w.sum]
  simp only [mem_nbEnding, mem_prependDirections, List.length_cons, Nat.succ_inj, List.sum_cons,
    Nonbacktracking, nearest_cons, avoidsReturn_two_iff, List.isChain_cons, hs]
  tauto

private theorem nbCount_zero (x : Site d) : nbCount 0 x = if x = 0 then 1 else 0 := by
  rw [nbCount_eq_card]
  have h : nbEnding 0 x = if x = 0 then {[]} else ∅ := by
    ext w
    by_cases hx : x = 0 <;> cases w <;>
      simp [mem_nbEnding, Nonbacktracking, NearestNeighbour, avoidsReturn_two_iff, hx, eq_comm]
  split <;> simp_all

private theorem nbCount_one (x : Site d) : nbCount 1 x = if UnitStep x then 1 else 0 := by
  rw [nbCount_eq_card]
  have h : nbEnding 1 x = if UnitStep x then {[x]} else ∅ := by
    ext w
    rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> by_cases hx : UnitStep x <;>
      simp_all [mem_nbEnding, Nonbacktracking, NearestNeighbour, avoidsReturn_two_iff]
  split <;> simp_all

/-- [PROVED] Prepending a step fails only when it reverses the old first step. Removing that pair
leaves a nonbacktracking walk, with one forbidden direction unless the remaining walk is empty. -/
private theorem nbCount_recurrence (n : ℕ) (x : Site dd) :
    (∑ a ∈ unitSteps dd, nbCount (n + 1) (x - a)) =
      nbCount (n + 2) x + (if n = 0 then 20 else 19) * nbCount n x := by
  let candidates := (unitSteps dd).sigma (fun a => nbEnding (n + 1) (x - a))
  let good (v : Σ _ : Site dd, List (Site dd)) : Prop := v.1 ∈ prependDirections v.2
  have hc : candidates.card = ∑ a ∈ unitSteps dd, nbCount (n + 1) (x - a) := by
    simp [candidates, Finset.card_sigma, nbCount_eq_card]
  have hgood : (candidates.filter good).card = nbCount (n + 2) x := by
    rw [nbCount_eq_card]
    apply Finset.card_bij (fun v _ => v.1 :: v.2)
    · rintro ⟨a, w⟩ hv
      obtain ⟨hcand, hg⟩ := Finset.mem_filter.mp hv
      exact mem_nbEnding_cons.mpr ⟨(Finset.mem_sigma.mp hcand).2, hg⟩
    · rintro ⟨a, w⟩ _ ⟨b, v⟩ _ he
      simpa using he
    · intro w hw
      rcases w with _ | ⟨a, w⟩
      · have := (mem_nbEnding.mp hw).1; simp at this
      · obtain ⟨hw, ha⟩ := mem_nbEnding_cons.mp hw
        exact ⟨⟨a, w⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨mem_unitSteps.mpr (mem_prependDirections.mp ha).1, hw⟩, ha⟩, rfl⟩
  have hbad : (candidates.filter (fun v => ¬good v)).card =
      ((nbEnding n x).sigma prependDirections).card := by
    symm
    apply Finset.card_bij (fun v _ => ⟨-v.2, v.2 :: v.1⟩)
    · rintro ⟨w, a⟩ hv
      obtain ⟨hw, ha⟩ := Finset.mem_sigma.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_unitSteps.mpr (unitStep_neg (mem_prependDirections.mp ha).1)
      · exact mem_nbEnding_cons.mpr ⟨by simpa using hw, ha⟩
      · simp [good, mem_prependDirections]
    · rintro ⟨w, a⟩ _ ⟨v, b⟩ _ he
      have h := congrArg (fun z : Σ _ : Site dd, List (Site dd) => z.2) he
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rintro ⟨b, w⟩ hw
      obtain ⟨hcand, hg⟩ := Finset.mem_filter.mp hw
      obtain ⟨hb, hw⟩ := Finset.mem_sigma.mp hcand
      have hb' := mem_unitSteps.mp hb
      rcases w with _ | ⟨a, w⟩
      · have := (mem_nbEnding.mp hw).1; simp at this
      · have he : b = -a := by simpa [good, mem_prependDirections, hb'] using hg
        subst b
        obtain ⟨hw, ha⟩ := mem_nbEnding_cons.mp hw
        exact ⟨⟨w, a⟩, Finset.mem_sigma.mpr ⟨by simpa using hw, ha⟩, rfl⟩
  have hsize : ((nbEnding n x).sigma prependDirections).card =
      (if n = 0 then 20 else 19) * nbCount n x := by
    rw [Finset.card_sigma, nbCount_eq_card]
    calc
      _ = ∑ w ∈ nbEnding n x, (if n = 0 then 20 else 19) := by
        apply Finset.sum_congr rfl
        intro w hw
        have hw' := mem_nbEnding.mp hw
        simp [card_prependDirections hw'.2.2.1, ← hw'.1, dd]
      _ = _ := by simp [Nat.mul_comm]
  rw [← hc, ← Finset.card_filter_add_card_filter_not good (s := candidates), hgood, hbad, hsize]

end FiniteWords

/-- The Green kernel and the walk resolvent in its simple-random-walk series form. -/
def WalkResolvent {d : ℕ} (walkPower : ℕ → Site d → ℝ) (green : Site d → ℝ) : Prop :=
  let s := branching d
  let q := s⁻¹
  ∀ x : Site d,
    Summable (fun n => walkPower n x) ∧
    (∀ z : ℝ, |z| < q →
      let r := (2 * (d : ℝ) * z) / (1 + s * z ^ 2)
      Summable (fun n => (nbCount n x : ℝ) * z ^ n) ∧
      Summable (fun n => r ^ n * walkPower n x) ∧
      (∑' n, (nbCount n x : ℝ) * z ^ n) =
        ((1 - z ^ 2) / (1 + s * z ^ 2)) * (∑' n, r ^ n * walkPower n x)) ∧
    Summable (fun n => (nbCount n x : ℝ) * q ^ n) ∧
    (∑' n, (nbCount n x : ℝ) * q ^ n) = (1 - q) * green x ∧
    Tendsto (fun z : ℝ => ∑' n, (nbCount n x : ℝ) * z ^ n) (𝓝[<] q) (𝓝 ((1 - q) * green x))

section WalkProof

private def adjacency (f : Site dd → ℝ) (x : Site dd) : ℝ := ∑ a ∈ unitSteps dd, f (x - a)

private def originMass (x : Site dd) : ℝ := if x = 0 then 1 else 0

private theorem Jpow_zero_eq : Jpow 0 = originMass := rfl

private theorem Jpow_succ_eq (n : ℕ) (x : Site dd) : Jpow (n + 1) x = 1 / 20 * adjacency (Jpow n) x := by
  rw [Jpow, conv, tsum_eq_sum (s := unitSteps dd), adjacency, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro a ha
    have h : spreadAdj 1 0 a := mem_unitSteps.mp ha
    simp [J, h, mul_comm]
  · intro a ha
    have h : ¬spreadAdj 1 0 a := fun h => ha (mem_unitSteps.mpr h)
    simp [J, h]

private theorem Jpow_bounds (n : ℕ) (x : Site dd) : 0 ≤ Jpow n x ∧ Jpow n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [Jpow_zero_eq]; unfold originMass; split <;> norm_num
  | succ n ih =>
    rw [Jpow_succ_eq]
    have hle : adjacency (Jpow n) x ≤ 20 := by
      calc
        _ ≤ ∑ _a ∈ unitSteps dd, (1 : ℝ) := Finset.sum_le_sum fun a _ => (ih (x - a)).2
        _ = _ := by norm_num [card_unitSteps, dd]
    exact ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => (ih (x - a)).1), by linarith⟩

private def radiusSq (x : Site dd) : ℝ := ∑ i, (x i : ℝ) ^ 2

private theorem radiusSq_nonneg (x : Site dd) : 0 ≤ radiusSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem radiusSq_sub_single (x : Site dd) (i : Fin dd) (e : ℤ) :
    radiusSq (x - Pi.single i e) = radiusSq x - 2 * e * x i + (e : ℝ) ^ 2 := by
  have h : radiusSq (x - Pi.single i e) =
      ∑ j : Fin dd, ((x j : ℝ) ^ 2 + if j = i then -2 * e * x i + (e : ℝ) ^ 2 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp [Pi.sub_apply]
      ring
    · simp [Pi.sub_apply, hj]
  rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [radiusSq]
  ring

private def walkPotential (x : Site dd) : ℝ := 6 / (2 + radiusSq x)

/-- [PROVED] The function `6 / (2 + |x|²)` dominates the unit mass at the origin plus its one-step average. -/
private theorem walkPotential_superharmonic (x : Site dd) :
    originMass x + 1 / 20 * adjacency walkPotential x ≤ walkPotential x := by
  let R := radiusSq x
  let t := 2 + R
  let B := (t + 1) ^ 2 - 4 * R
  have hR : 0 ≤ R := radiusSq_nonneg x
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : 0 < t + 1 := by linarith
  have hB : 0 < B := by dsimp [B, t]; nlinarith [sq_nonneg R]
  have hpair (i : Fin dd) :
      walkPotential (x - Pi.single i 1) + walkPotential (x - Pi.single i (-1)) ≤
        12 / (t + 1) + 48 * (x i : ℝ) ^ 2 / ((t + 1) * B) := by
    let c : ℝ := x i
    have hc : c ^ 2 ≤ R := Finset.single_le_sum (f := fun j => (x j : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h₁ : 2 + radiusSq (x - Pi.single i 1) = t + 1 - 2 * c := by
      rw [radiusSq_sub_single]
      norm_num [t, R, c]
      ring
    have h₂ : 2 + radiusSq (x - Pi.single i (-1)) = t + 1 + 2 * c := by
      rw [radiusSq_sub_single]
      norm_num [t, R, c]
      ring
    have hpos₁ : 0 < t + 1 - 2 * c := by rw [← h₁]; linarith [radiusSq_nonneg (x - Pi.single i 1)]
    have hpos₂ : 0 < t + 1 + 2 * c := by rw [← h₂]; linarith [radiusSq_nonneg (x - Pi.single i (-1))]
    have hprod : (t + 1)^2 - 4 * c^2 = (t + 1 - 2 * c) * (t + 1 + 2 * c) := by ring
    have hden : B ≤ (t + 1)^2 - 4 * c^2 := by dsimp only [B]; linarith only [hc]
    unfold walkPotential
    rw [h₁, h₂]
    calc
      _ = 12 / (t + 1) + 48 * c ^ 2 / ((t + 1) * ((t + 1)^2 - 4 * c^2)) := by
        rw [hprod]
        field_simp
        ring
      _ ≤ _ := add_le_add (le_refl _) (div_le_div_of_nonneg_left (show 0 ≤ 48 * c ^ 2 by positivity)
        (mul_pos ht' hB) (mul_le_mul_of_nonneg_left hden ht'.le))
  have hsum : adjacency walkPotential x =
      ∑ i : Fin dd, (walkPotential (x - Pi.single i 1) + walkPotential (x - Pi.single i (-1))) := by
    simp [adjacency, unitSteps, Finset.sum_map, Fintype.sum_prod_type, signedStep]
  by_cases hx : x = 0
  · subst x
    have hr (i : Fin dd) (e : ℤ) : radiusSq ((0 : Site dd) - Pi.single i e) = (e : ℝ)^2 := by
      rw [radiusSq_sub_single]
      simp [radiusSq]
    have hzero : radiusSq (0 : Site dd) = 0 := by simp [radiusSq]
    simp only [hsum, originMass, walkPotential, hr, hzero, ite_true]
    norm_num [dd]
  · rw [originMass, ite_eq_right hx, zero_add, hsum]
    have hbound : (∑ i : Fin dd, (12 / (t + 1) + 48 * (x i : ℝ)^2 / ((t + 1) * B))) =
        120 / (t + 1) + 48 * R / ((t + 1) * B) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
      norm_num [R, radiusSq, dd, mul_div_assoc]
    apply (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hpair i).trans_eq hbound)
      (by norm_num : (0 : ℝ) ≤ 1 / 20)).trans
    change 1 / 20 * (120 / (t + 1) + 48 * R / ((t + 1) * B)) ≤ 6 / t
    have hcontrol : 48 * R * t ≤ 120 * B := by
      dsimp [B, t]
      nlinarith [sq_nonneg R]
    field_simp
    nlinarith only [hcontrol]

private theorem Jpow_summable (x : Site dd) : Summable (fun n => Jpow n x) := by
  apply summable_of_sum_range_le (fun n => (Jpow_bounds n x).1) (c := walkPotential x)
  intro n
  induction n generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith [radiusSq_nonneg x])
  | succ n ih =>
    rw [Finset.sum_range_succ', Jpow_zero_eq]
    simp_rw [Jpow_succ_eq]
    rw [← Finset.mul_sum]
    have hexchange : ∑ i ∈ Finset.range n, adjacency (Jpow i) x =
        ∑ a ∈ unitSteps dd, ∑ i ∈ Finset.range n, Jpow i (x - a) := Finset.sum_comm
    rw [hexchange, add_comm]
    apply le_trans _ (walkPotential_superharmonic x)
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ih (x - a))
      (by norm_num : (0 : ℝ) ≤ 1 / 20))

private theorem nbCount_le (n : ℕ) (x : Site dd) : (nbCount n x : ℝ) ≤ (20 / 19) * 19 ^ n := by
  cases n with
  | zero => rw [nbCount_zero]; split <;> norm_num
  | succ n =>
    have h : nbCount (n + 1) x ≤ 20 * 19 ^ n := by
      rw [nbCount_eq_card, ← card_nbWords_dd]
      exact Finset.card_filter_le _ _
    calc
      _ ≤ 20 * (19 : ℝ) ^ n := by exact_mod_cast h
      _ = _ := by rw [pow_succ]; ring

private theorem nb_abs_bound (k n : ℕ) (z : ℝ) (x : Site dd) :
    |(nbCount (n + k) x : ℝ) * z ^ n| ≤ ((20 / 19) * 19 ^ k) * (19 * |z|) ^ n := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  apply (mul_le_mul_of_nonneg_right (nbCount_le (n + k) x) (pow_nonneg (abs_nonneg z) n)).trans_eq
  rw [pow_add, mul_pow]
  ring

private theorem nb_abs_summable (k : ℕ) {z : ℝ} (hz : |z| < 1 / 19) (x : Site dd) :
    Summable fun n => |(nbCount (n + k) x : ℝ) * z ^ n| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => nb_abs_bound k n z x)
    ((summable_geometric_of_lt_one (by positivity) (show 19 * |z| < 1 by linarith)).mul_left _)

private def nbSeries (k : ℕ) (z : ℝ) (x : Site dd) : ℝ := ∑' n, (nbCount (n + k) x : ℝ) * z ^ n

private def srwSeries (r : ℝ) (x : Site dd) : ℝ := ∑' n, r ^ n * Jpow n x

private theorem srw_abs_bound (r : ℝ) (n : ℕ) (x : Site dd) : |r ^ n * Jpow n x| ≤ |r| ^ n := by
  rw [abs_mul, abs_pow, abs_of_nonneg (Jpow_bounds n x).1]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg r) _) (Jpow_bounds n x).2

private theorem srw_abs_summable {r : ℝ} (hr : |r| < 1) (x : Site dd) :
    Summable fun n => |r ^ n * Jpow n x| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => srw_abs_bound r n x)
    (summable_geometric_of_lt_one (abs_nonneg r) hr)

private theorem adjacency_mul (c : ℝ) (f : Site dd → ℝ) (x : Site dd) :
    adjacency (fun y => c * f y) x = c * adjacency f x := by simp [adjacency, Finset.mul_sum]

private theorem adjacency_sub (f g : Site dd → ℝ) (x : Site dd) :
    adjacency (fun y => f y - g y) x = adjacency f x - adjacency g x := by
  simp [adjacency, Finset.sum_sub_distrib]

private theorem adjacency_tsum (f : ℕ → Site dd → ℝ) (h : ∀ x, Summable (fun n => f n x)) (x : Site dd) :
    adjacency (fun y => ∑' n, f n y) x = ∑' n, adjacency (f n) x := by
  unfold adjacency
  exact (Summable.tsum_finsetSum (fun a _ => h (x - a))).symm

private theorem nbSeries_shift (k : ℕ) {z : ℝ} (hz : |z| < 1 / 19) (x : Site dd) :
    nbSeries k z x = nbCount k x + z * nbSeries (k + 1) z x := by
  unfold nbSeries
  rw [(nb_abs_summable k hz x).of_abs.tsum_eq_zero_add]
  rw [← tsum_mul_left]
  simp only [zero_add, pow_zero, mul_one, pow_succ]
  congr 1
  apply tsum_congr
  intro n
  rw [show n + 1 + k = n + (k + 1) by omega]
  ring

private theorem adjacency_origin (x : Site dd) : adjacency originMass x = nbCount 1 x := by
  rw [nbCount_one]
  simp [adjacency, originMass, sub_eq_zero, Finset.sum_ite_eq, mem_unitSteps]

private theorem nb_recurrence_real (n : ℕ) (x : Site dd) :
    (nbCount (n + 2) x : ℝ) = adjacency (fun y => (nbCount (n + 1) y : ℝ)) x -
      19 * nbCount n x - (if n = 0 then originMass x else 0) := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (nbCount_recurrence n x)
  push_cast at h
  change adjacency (fun y => (nbCount (n + 1) y : ℝ)) x = _ at h
  by_cases hn : n = 0
  · subst n
    by_cases hx : x = 0 <;> norm_num [nbCount_zero, originMass, hx] at h ⊢ <;> linarith
  · simp [hn] at h ⊢
    linarith

private theorem nbSeries_equation {z : ℝ} (hz : |z| < 1 / 19) (x : Site dd) :
    (1 + 19 * z ^ 2) * nbSeries 0 z x =
      (1 - z ^ 2) * originMass x + z * adjacency (nbSeries 0 z) x := by
  have h₂ : nbSeries 2 z x = adjacency (nbSeries 1 z) x - 19 * nbSeries 0 z x - originMass x := by
    have hs (k : ℕ) (y : Site dd) := (nb_abs_summable k hz y).of_abs
    have ha : Summable (fun n => ∑ a ∈ unitSteps dd, (nbCount (n + 1) (x - a) : ℝ) * z ^ n) :=
      summable_sum (fun a _ => hs 1 (x - a))
    have hm : Summable (fun n => 19 * ((nbCount (n + 0) x : ℝ) * z ^ n)) := (hs 0 x).mul_left _
    have h0 : Summable (fun n : ℕ => if n = 0 then originMass x else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
    change (∑' n, (nbCount (n + 2) x : ℝ) * z ^ n) = _
    calc
      _ = ∑' n, ((∑ a ∈ unitSteps dd, (nbCount (n + 1) (x - a) : ℝ) * z ^ n) -
          19 * ((nbCount (n + 0) x : ℝ) * z ^ n) - (if n = 0 then originMass x else 0)) := by
        apply tsum_congr
        intro n
        rw [nb_recurrence_real, sub_mul, sub_mul, adjacency, Finset.sum_mul, mul_assoc]
        split <;> simp_all
      _ = _ := by
        rw [(ha.sub hm).tsum_sub h0, ha.tsum_sub hm, tsum_mul_left, tsum_ite_eq]
        unfold nbSeries
        rw [adjacency_tsum _ (hs 1)]
        simp only [adjacency]
  have h₀ (y : Site dd) : nbSeries 0 z y = originMass y + z * nbSeries 1 z y := by
    rw [nbSeries_shift 0 hz y]
    simp [nbCount_zero, originMass]
  have h₁ := nbSeries_shift 1 hz x
  have ha : adjacency (nbSeries 0 z) x = (nbCount 1 x : ℝ) + z * adjacency (nbSeries 1 z) x := by
    simp only [adjacency, h₀, Finset.sum_add_distrib, ← Finset.mul_sum, ← adjacency_origin]
  rw [h₂] at h₁
  linear_combination h₀ x + z * h₁ - z * ha

private theorem srwSeries_equation {r : ℝ} (hr : |r| < 1) (x : Site dd) :
    srwSeries r x = originMass x + (r / 20) * adjacency (srwSeries r) x := by
  unfold srwSeries
  rw [(srw_abs_summable hr x).of_abs.tsum_eq_zero_add]
  rw [adjacency_tsum _ (fun y => (srw_abs_summable hr y).of_abs), ← tsum_mul_left]
  simp only [pow_zero, one_mul, Jpow_zero_eq]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ, Jpow_succ_eq, adjacency_mul]
  ring

private def walkRatio (z : ℝ) : ℝ := 20 * z / (1 + 19 * z ^ 2)

private def walkFactor (z : ℝ) : ℝ := (1 - z ^ 2) / (1 + 19 * z ^ 2)

private theorem walkRatio_abs_lt {z : ℝ} (hz : |z| < 1 / 19) : |walkRatio z| < 1 := by
  have hd : 0 < 1 + 19 * z ^ 2 := by positivity
  rw [walkRatio, abs_div, abs_of_pos hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  apply (div_lt_one hd).mpr
  have h := mul_pos (show 0 < 1 - 19 * |z| by linarith) (show 0 < 1 - |z| by linarith)
  nlinarith only [h, sq_abs z]

private theorem walk_resolvent_unique {f : Site dd → ℝ} {r : ℝ} (hr : |r| < 1)
    (hf : ∀ x, f x = (r / 20) * adjacency f x) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : ∀ x, f x = 0 := by
  have hb (n : ℕ) (x : Site dd) : |f x| ≤ C * |r| ^ n := by
    induction n generalizing x with
    | zero => simpa using hC x
    | succ n ih =>
      calc
        |f x| = |r| / 20 * |adjacency f x| := by rw [hf x, abs_mul, abs_div]; norm_num
        _ ≤ |r| / 20 * (∑ a ∈ unitSteps dd, |f (x - a)|) :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ |r| / 20 * (20 * (C * |r| ^ n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc
            _ ≤ ∑ _a ∈ unitSteps dd, C * |r| ^ n := Finset.sum_le_sum fun a _ => ih (x - a)
            _ = _ := by norm_num [card_unitSteps, dd]
        _ = _ := by rw [pow_succ]; ring
  intro x
  have hlim : Tendsto (fun n : ℕ => C * |r| ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).const_mul C
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim (.of_forall fun n => hb n x)) (abs_nonneg _))

private theorem nbSeries_eq_srwSeries {z : ℝ} (hz : |z| < 1 / 19) (x : Site dd) :
    nbSeries 0 z x = walkFactor z * srwSeries (walkRatio z) x := by
  let r := walkRatio z
  let c := walkFactor z
  let f := fun y => nbSeries 0 z y - c * srwSeries r y
  have hr : |r| < 1 := walkRatio_abs_lt hz
  have hf (y : Site dd) : f y = (r / 20) * adjacency f y := by
    have hnb := nbSeries_equation hz y
    have hden : 0 < 1 + 19 * z ^ 2 := by positivity
    have hn : nbSeries 0 z y = c * originMass y + (r / 20) * adjacency (nbSeries 0 z) y := by
      dsimp [c, r, walkRatio, walkFactor]
      field_simp [hden.ne']
      linear_combination hnb
    dsimp [f]
    rw [adjacency_sub, adjacency_mul, hn, srwSeries_equation hr y]
    ring
  have hNbBound (y : Site dd) : |nbSeries 0 z y| ≤ ∑' n : ℕ, (20 / 19) * (19 * |z|) ^ n := by
    have hs := nb_abs_summable 0 hz y
    have ht := (summable_geometric_of_lt_one (by positivity) (show 19 * |z| < 1 by linarith)).mul_left (20 / 19)
    have hn := norm_tsum_le_tsum_norm (f := fun n => (nbCount (n + 0) y : ℝ) * z ^ n)
      (by simpa only [Real.norm_eq_abs] using hs)
    rw [Real.norm_eq_abs] at hn
    exact hn.trans (by simpa only [Real.norm_eq_abs] using
      (hs.tsum_le_tsum (fun n => by simpa only [pow_zero, mul_one] using nb_abs_bound 0 n z y) ht))
  have hSrBound (y : Site dd) : |srwSeries r y| ≤ ∑' n : ℕ, |r| ^ n := by
    have hs := srw_abs_summable hr y
    have hn := norm_tsum_le_tsum_norm (f := fun n => r ^ n * Jpow n y) (by simpa only [Real.norm_eq_abs] using hs)
    rw [Real.norm_eq_abs] at hn
    exact hn.trans (by simpa only [Real.norm_eq_abs] using (hs.tsum_le_tsum (fun n => srw_abs_bound r n y)
      (summable_geometric_of_lt_one (abs_nonneg r) hr)))
  have hbound (y : Site dd) : |f y| ≤ (∑' n : ℕ, (20 / 19) * (19 * |z|) ^ n) + |c| * (∑' n : ℕ, |r| ^ n) := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (hNbBound y) (mul_le_mul_of_nonneg_left (hSrBound y) (abs_nonneg c))
  exact sub_eq_zero.mp (walk_resolvent_unique hr hf hbound x)

private theorem q_walk_limit (x : Site dd) :
    Tendsto (fun z : ℝ => nbSeries 0 z x) (𝓝[<] (1 / 19)) (𝓝 ((1 - 1 / 19) * G x)) := by
  let q : ℝ := 1 / 19
  have hq : 0 < q := by norm_num [q]
  have hnear : ∀ᶠ z : ℝ in 𝓝[<] q, z ∈ Ioo 0 q :=
    (eventually_gt_nhds hq).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
  have hmid : ∀ᶠ z : ℝ in 𝓝[<] q, |z| < q := hnear.mono fun z hz => by simpa [abs_of_pos hz.1] using hz.2
  have hr : Tendsto walkRatio (𝓝[<] q) (𝓝 1) := by
    have hc : ContinuousAt walkRatio q := by unfold walkRatio; fun_prop (disch := positivity)
    have hval : walkRatio q = 1 := by norm_num [walkRatio, q]
    rw [← hval]
    exact hc.continuousWithinAt
  have hc : Tendsto walkFactor (𝓝[<] q) (𝓝 (1 - 1 / 19)) := by
    have hc : ContinuousAt walkFactor q := by unfold walkFactor; fun_prop (disch := positivity)
    have hval : walkFactor q = 1 - 1 / 19 := by norm_num [walkFactor, q]
    rw [← hval]
    exact hc.continuousWithinAt
  have hr' : Tendsto walkRatio (𝓝[<] q) (𝓝[Icc (-1) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr, hmid.mono fun z hz => ?_⟩
    exact ⟨(abs_lt.mp (walkRatio_abs_lt hz)).1.le, (abs_lt.mp (walkRatio_abs_lt hz)).2.le⟩
  have hsr : ContinuousOn (fun r => srwSeries r x) (Icc (-1) 1) := by
    apply continuousOn_tsum (u := fun n => Jpow n x) (fun n => by fun_prop) (Jpow_summable x)
    intro n r hr
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Jpow_bounds n x).1]
    exact mul_le_of_le_one_left (Jpow_bounds n x).1 (pow_le_one₀ (abs_nonneg r) (abs_le.mpr hr))
  have hG : srwSeries 1 x = G x := by simp [srwSeries, G]
  have hlim := hc.mul ((hsr 1 (by norm_num)).tendsto.comp hr')
  rw [hG] at hlim
  exact hlim.congr' (hmid.mono fun z hz => (nbSeries_eq_srwSeries hz x).symm)

private theorem q_nb_summable (x : Site dd) : Summable (fun n => (nbCount n x : ℝ) * (1 / 19) ^ n) := by
  let q : ℝ := 1 / 19
  have hq : 0 < q := by norm_num [q]
  apply summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le n))
    (c := (1 - q) * G x)
  intro m
  have hp : Tendsto (fun z : ℝ => ∑ n ∈ Finset.range m, (nbCount n x : ℝ) * z ^ n)
      (𝓝[<] q) (𝓝 (∑ n ∈ Finset.range m, (nbCount n x : ℝ) * q ^ n)) :=
    (show Continuous (fun z : ℝ => ∑ n ∈ Finset.range m, (nbCount n x : ℝ) * z ^ n) by fun_prop)
      |>.continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto hp (q_walk_limit x)
  filter_upwards [(eventually_gt_nhds hq).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Iio q ∈ 𝓝[<] q)] with z hz hzq
  have habs : |z| < q := by rwa [abs_of_pos hz]
  exact (nb_abs_summable 0 habs x).of_abs.sum_le_tsum _ (fun n _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le n))

private theorem q_nb_sum (x : Site dd) : nbSeries 0 (1 / 19) x = (1 - 1 / 19) * G x := by
  let q : ℝ := 1 / 19
  have hq : 0 < q := by norm_num [q]
  have hc : ContinuousOn (fun z => nbSeries 0 z x) (Icc (-q) q) := by
    apply continuousOn_tsum (u := fun n => (nbCount n x : ℝ) * q ^ n)
      (fun n => by fun_prop) (q_nb_summable x)
    intro n z hz
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, Nat.add_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) n) (Nat.cast_nonneg _)
  have hsub : 𝓝[<] q ≤ 𝓝[Icc (-q) q] q := by
    change Tendsto id (𝓝[<] q) (𝓝[Icc (-q) q] q)
    refine tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [(eventually_gt_nhds (show -q < q by linarith)).filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : Iio q ∈ 𝓝[<] q)] with z hz hzq
    exact ⟨hz.le, (mem_Iio.mp hzq).le⟩
  exact tendsto_nhds_unique ((hc q ⟨by linarith, le_rfl⟩).mono_left hsub) (q_walk_limit x)

private theorem walk_resolvent_dd : WalkResolvent Jpow G := by
  have hs : branching dd = 19 := by norm_num [branching]
  have hD : 2 * (dd : ℝ) = 20 := by norm_num
  simp only [WalkResolvent, hs, hD, ← one_div]
  intro x
  refine ⟨Jpow_summable x, ?_, q_nb_summable x, q_nb_sum x, q_walk_limit x⟩
  intro z hz
  exact ⟨(nb_abs_summable 0 hz x).of_abs, (srw_abs_summable (walkRatio_abs_lt hz) x).of_abs,
    nbSeries_eq_srwSeries hz x⟩

end WalkProof

/-- Total walks of length `n` with neither a reversal nor a contiguous elementary square. -/
def restrictedCount (d n : ℕ) : ℕ :=
  {w : List (Site d) | w.length = n ∧ Nonbacktracking w ∧ AvoidsReturn 4 w}.ncard

/-- The restricted-walk transition matrix in straight, perpendicular and three-side order. -/
def restrictedMatrix (d : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := branching d
  !![1, s - 1, 0; 1, s - 2, 1; 1, s - 2, 0]

/-- The determinant `Delta(p)` in [8], line 138. -/
def delta (d : ℕ) (p : ℝ) : ℝ := 1 - (branching d - 1) * (p + p ^ 2) - p ^ 3

/-- The positive numerator of the inverse applied to the all-ones vector. -/
def restrictedNumerator (p : ℝ) : Fin 3 → ℝ := ![1 + p + p ^ 2, 1 + p, 1]

/-- The path count and susceptibility bound obtained from the positive three-state resolvent. -/
def RestrictedWalkBound {d : ℕ} (twoPoint : ℝ → Site d → ℝ) (susceptibility : ℝ → ℝ) : Prop :=
  let M := restrictedMatrix d
  let ones : Fin 3 → ℝ := fun _ => 1
  (∀ n : ℕ, (restrictedCount d (n + 1) : ℝ) = 2 * (d : ℝ) * ((M ^ n).mulVec ones) 0) ∧
  ∀ p ∈ Icc (0 : ℝ) 1,
    (1 - p • M).det = delta d p ∧
    (1 - p • M).mulVec (restrictedNumerator p) = (fun i => delta d p * ones i) ∧
    (0 < delta d p →
      let h := fun i => restrictedNumerator p i / delta d p
      (∀ i, 0 < h i ∧ (p • M).mulVec h i < h i) ∧
      ((1 - p • M)⁻¹).mulVec ones = h ∧
      Summable (fun n => (restrictedCount d n : ℝ) * p ^ n) ∧
      (∑' n, (restrictedCount d n : ℝ) * p ^ n) = 1 + 2 * (d : ℝ) * p * h 0 ∧
      Summable (twoPoint p) ∧ susceptibility p ≤ 1 + 2 * (d : ℝ) * p * h 0)

section RestrictedCounts

private def restrictedWords (d n : ℕ) : Finset (List (Site d)) :=
  (nbWords d n).filter (AvoidsReturn 4)

private theorem mem_restrictedWords {d n : ℕ} {w : List (Site d)} :
    w ∈ restrictedWords d n ↔ w.length = n ∧ Nonbacktracking w ∧ AvoidsReturn 4 w := by
  simp [restrictedWords, mem_nbWords, and_assoc]

private theorem restrictedCount_eq_card (d n : ℕ) : restrictedCount d n = (restrictedWords d n).card := by
  have h : {w : List (Site d) | w.length = n ∧ Nonbacktracking w ∧ AvoidsReturn 4 w} =
      ↑(restrictedWords d n) := Set.ext fun _ => mem_restrictedWords.symm
  rw [restrictedCount, h, Set.ncard_coe_finset]

private theorem restrictedCount_zero (d : ℕ) : restrictedCount d 0 = 1 := by
  have h : restrictedWords d 0 = {[]} := by
    ext w
    cases w <;> simp [mem_restrictedWords, Nonbacktracking, NearestNeighbour, AvoidsReturn]
  simp [restrictedCount_eq_card, h]

private def walkState {d : ℕ} : List (Site d) → Fin 3
  | a :: b :: c :: _ => if a = b then 0 else if c = -a then 2 else 1
  | a :: b :: [] => if a = b then 0 else 1
  | _ => 0

private def restrictedDirections {d : ℕ} (w : List (Site d)) : Finset (Site d) :=
  (prependDirections w).filter fun a => 4 ≤ (a :: w).length → ((a :: w).take 4).sum ≠ 0

private theorem mem_restrictedWords_cons {d n : ℕ} {a : Site d} {w : List (Site d)} :
    a :: w ∈ restrictedWords d (n + 1) ↔ w ∈ restrictedWords d n ∧ a ∈ restrictedDirections w := by
  have hav : AvoidsReturn 4 (a :: w) ↔
      (4 ≤ (a :: w).length → ((a :: w).take 4).sum ≠ 0) ∧ AvoidsReturn 4 w := by
    refine ⟨fun h => ⟨h 0, avoidsReturn_tail h⟩, ?_⟩
    rintro ⟨h₀, h⟩ (i | i) hi
    · exact h₀ hi
    · exact h i (by simp only [List.length_cons] at hi; omega)
  simp only [mem_restrictedWords, restrictedDirections, Finset.mem_filter, mem_prependDirections,
    Nonbacktracking, avoidsReturn_two_iff, List.isChain_cons, nearest_cons, hav, List.length_cons, Nat.succ_inj]
  tauto

private theorem one_step_restricted {d : ℕ} {a : Site d} :
    [a] ∈ restrictedWords d 1 ↔ UnitStep a := by
  simp [mem_restrictedWords, Nonbacktracking, NearestNeighbour, AvoidsReturn]

private theorem restrictedDirections_pair {d : ℕ} {u v : Site d} {tail : List (Site d)}
    (h : Nonbacktracking (u :: v :: tail)) :
    restrictedDirections (u :: v :: tail) = if tail.head? = some (-u) then
      ((unitSteps d).erase (-u)).erase (-v) else (unitSteps d).erase (-u) := by
  rcases tail with _ | ⟨t, tail⟩
  · ext a
    simp [restrictedDirections, mem_prependDirections, mem_unitSteps, and_comm]
  · have hu := h.1 u (by simp)
    have hv := h.1 v (by simp)
    have ht := h.1 t (by simp)
    have hc := avoidsReturn_two_iff.mp h.2
    have hfour (a : Site d) (ha : UnitStep a) : a + (u + (v + t)) = 0 ↔ t = -u ∧ a = -v := by
      refine ⟨fun he => ?_, ?_⟩
      · have hb : u + v + t = -a := add_eq_zero_iff_eq_neg.mp (by simpa [add_assoc, add_comm a] using he)
        have ht' := (unit_triple_iff hu hv ht hc.rel hc.tail.rel).mp (hb ▸ unitStep_neg ha)
        refine ⟨ht', add_eq_zero_iff_eq_neg.mp ?_⟩
        rw [ht'] at he
        convert he using 1
        abel
      · rintro ⟨rfl, rfl⟩
        abel
    ext a
    by_cases ha : UnitStep a
    · have hno : (4 ≤ (a :: u :: v :: t :: tail).length → ((a :: u :: v :: t :: tail).take 4).sum ≠ 0) ↔
          ¬(t = -u ∧ a = -v) := by
        change (4 ≤ (a :: u :: v :: t :: tail).length → a + (u + (v + (t + 0))) ≠ 0) ↔ ¬(t = -u ∧ a = -v)
        rw [add_zero]
        simp only [ne_eq, hfour a ha]
        simp
      by_cases ht' : t = -u <;>
        simp only [restrictedDirections, Finset.mem_filter, hno, mem_prependDirections]
      all_goals simp [ha, ht', and_comm, mem_unitSteps]
    · by_cases ht' : t = -u <;> simp [restrictedDirections, mem_prependDirections, mem_unitSteps, ha, ht']

private theorem sum_step_payoff {u v : Site dd} (hu : UnitStep u) (hv : UnitStep v)
    (hrev : u ≠ -v) (hfwd : u ≠ v) (dropClosing : Bool) (f : Fin 3 → ℝ) :
    (∑ a ∈ (if dropClosing then ((unitSteps dd).erase (-u)).erase (-v) else (unitSteps dd).erase (-u)),
      f (if a = u then 0 else if a = -v then 2 else 1)) =
      if dropClosing then f 0 + 17 * f 1 else f 0 + 17 * f 1 + f 2 := by
  let s := (unitSteps dd).erase (-u)
  have ha : u ∈ s := Finset.mem_erase.mpr ⟨unitStep_ne_neg hu, mem_unitSteps.mpr hu⟩
  have hb : -v ∈ s.erase u := by
    simp [s, mem_unitSteps, unitStep_neg hv, Ne.symm hrev, Ne.symm hfwd]
  have hcard : ((s.erase u).erase (-v)).card = 17 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, Finset.card_erase_of_mem (s := unitSteps dd)
      (mem_unitSteps.mpr (unitStep_neg hu)), card_unitSteps]
    decide
  have hconst : (∑ a ∈ (s.erase u).erase (-v), f (if a = u then 0 else if a = -v then 2 else 1)) = 17 * f 1 := by
    calc
      _ = ∑ _a ∈ (s.erase u).erase (-v), f 1 := by
        apply Finset.sum_congr rfl
        intro a ha
        simp only [Finset.mem_erase] at ha
        simp [ha.1, ha.2.1]
      _ = _ := by simp [hcard]
  cases dropClosing
  · change (∑ a ∈ s, f (if a = u then 0 else if a = -v then 2 else 1)) = _
    rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ hb, hconst]
    simp [Ne.symm hrev]
    ring
  · have hkeep : u ∈ s.erase (-v) := Finset.mem_erase.mpr ⟨hrev, ha⟩
    change (∑ a ∈ s.erase (-v), f (if a = u then 0 else if a = -v then 2 else 1)) = _
    rw [← Finset.sum_erase_add _ _ hkeep, Finset.erase_right_comm, hconst]
    simp
    ring

private theorem sum_step_payoff_straight {u : Site dd} (hu : UnitStep u) (f : Fin 3 → ℝ) :
    (∑ a ∈ (unitSteps dd).erase (-u), f (if a = u then 0 else 1)) = f 0 + 18 * f 1 := by
  let s := (unitSteps dd).erase (-u)
  have ha : u ∈ s := Finset.mem_erase.mpr ⟨unitStep_ne_neg hu, mem_unitSteps.mpr hu⟩
  have hcard : (s.erase u).card = 18 := by
    rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem (s := unitSteps dd)
      (mem_unitSteps.mpr (unitStep_neg hu)), card_unitSteps]
    decide
  change (∑ a ∈ s, f (if a = u then 0 else 1)) = _
  rw [← Finset.sum_erase_add _ _ ha]
  have hconst : (∑ a ∈ s.erase u, f (if a = u then 0 else 1)) = 18 * f 1 := by
    calc
      _ = ∑ _a ∈ s.erase u, f 1 := Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      _ = _ := by simp [hcard]
  rw [hconst]
  simp
  ring

private theorem restricted_transition (w : List (Site dd)) (hne : w ≠ []) (h : Nonbacktracking w)
    (f : Fin 3 → ℝ) :
    (∑ a ∈ restrictedDirections w, f (walkState (a :: w))) = (restrictedMatrix dd).mulVec f (walkState w) := by
  have hs₁ : branching dd - 1 = 18 := by norm_num [branching]
  have hs₂ : branching dd - 2 = 17 := by norm_num [branching]
  rcases w with _ | ⟨u, _ | ⟨v, tail⟩⟩
  · exact (hne rfl).elim
  · have hu := h.1 u (by simp)
    have hs : restrictedDirections [u] = (unitSteps dd).erase (-u) := by
      ext a
      simp [restrictedDirections, mem_prependDirections, mem_unitSteps, and_comm]
    rw [hs, show walkState [u] = 0 from rfl]
    simpa [walkState, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, restrictedMatrix,
      hs₁] using sum_step_payoff_straight hu f
  · have hu := h.1 u (by simp)
    have hv := h.1 v (by simp)
    have hrev : u ≠ -v := (avoidsReturn_two_iff.mp h.2).rel
    have hs (a : Site dd) : walkState (a :: u :: v :: tail) =
        if a = u then 0 else if a = -v then 2 else 1 := by
      have hv : v = -a ↔ a = -v := ⟨fun h => by simp [h], fun h => by simp [h]⟩
      simp [walkState, hv]
    simp_rw [hs]
    rw [restrictedDirections_pair h]
    by_cases he : u = v
    · subst v
      have hno : tail.head? ≠ some (-u) := by
        intro he
        have hc := (avoidsReturn_two_iff.mp h.2).tail.rel_head? he
        exact hc (neg_neg u).symm
      rw [ite_eq_right hno]
      have hstate : walkState (u :: u :: tail) = 0 := by cases tail <;> simp [walkState]
      rw [hstate]
      have hsum : (∑ a ∈ (unitSteps dd).erase (-u), f (if a = u then 0 else if a = -u then 2 else 1)) =
          ∑ a ∈ (unitSteps dd).erase (-u), f (if a = u then 0 else 1) := by
        exact Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
      rw [hsum]
      simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, restrictedMatrix, hs₁] using
        sum_step_payoff_straight hu f
    · by_cases ht : tail.head? = some (-u)
      · have hstate : walkState (u :: v :: tail) = 2 := by
          rcases tail with _ | ⟨a, tail⟩ <;> simp_all [walkState]
        rw [ite_eq_left ht, hstate]
        simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, restrictedMatrix, hs₂] using
          sum_step_payoff hu hv hrev he true f
      · have hstate : walkState (u :: v :: tail) = 1 := by
          rcases tail with _ | ⟨a, tail⟩ <;> simp_all [walkState]
        rw [ite_eq_right ht, hstate]
        simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, restrictedMatrix, hs₂] using
          sum_step_payoff hu hv hrev he false f

private theorem restricted_succ_sum {d : ℕ} (n : ℕ) (f : List (Site d) → ℝ) :
    ∑ w ∈ restrictedWords d (n + 1), f w =
      ∑ w ∈ restrictedWords d n, ∑ a ∈ restrictedDirections w, f (a :: w) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun v _ => v.2 :: v.1)
  · intro v hv
    exact mem_restrictedWords_cons.mpr (Finset.mem_sigma.mp hv)
  · rintro ⟨w, a⟩ _ ⟨w', a'⟩ _ he
    simpa [and_comm] using he
  · intro w hw
    rcases w with _ | ⟨a, w⟩
    · have := (mem_restrictedWords.mp hw).1; simp at this
    · exact ⟨⟨w, a⟩, Finset.mem_sigma.mpr (mem_restrictedWords_cons.mp hw), rfl⟩
  · intros; rfl

private theorem restricted_payoff (n : ℕ) (f : Fin 3 → ℝ) :
    (∑ w ∈ restrictedWords dd (n + 1), f (walkState w)) = 20 * ((restrictedMatrix dd ^ n).mulVec f) 0 := by
  induction n generalizing f with
  | zero =>
    let e : Site dd ↪ List (Site dd) := ⟨fun a => [a], by simp [Function.Injective]⟩
    have he_apply (a : Site dd) : e a = [a] := rfl
    have he : restrictedWords dd 1 = (unitSteps dd).map e := by
      ext w
      rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
      · simp [he_apply, mem_restrictedWords]
      · simp [he_apply, one_step_restricted, mem_unitSteps]
      · simp [he_apply, mem_restrictedWords]
    rw [he, Finset.sum_map]
    change (∑ _a ∈ unitSteps dd, f 0) = _
    norm_num [card_unitSteps, dd, Matrix.one_mulVec]
  | succ n ih =>
    rw [restricted_succ_sum]
    calc
      _ = ∑ w ∈ restrictedWords dd (n + 1), (restrictedMatrix dd).mulVec f (walkState w) := by
        apply Finset.sum_congr rfl
        intro w hw
        obtain ⟨hlen, hnb, -⟩ := mem_restrictedWords.mp hw
        exact restricted_transition w (by rintro rfl; simp at hlen) hnb f
      _ = _ := by rw [ih, Matrix.mulVec_mulVec, pow_succ]

/-- [PROVED] The three-state matrix counts all length-`n+1` restricted walks in dimension ten. -/
theorem restricted_count_proved (n : ℕ) :
    (restrictedCount dd (n + 1) : ℝ) = 2 * (dd : ℝ) *
      ((restrictedMatrix dd ^ n).mulVec (fun _ => 1)) 0 := by
  have hD : 2 * (dd : ℝ) = 20 := by norm_num
  rw [hD, restrictedCount_eq_card]
  simpa using restricted_payoff n (fun _ => 1)

end RestrictedCounts

/-- [PROVED] The determinant and numerator identity of the three-state matrix. -/
theorem restricted_matrix_identity (d : ℕ) (p : ℝ) :
    (1 - p • restrictedMatrix d).det = delta d p ∧
    (1 - p • restrictedMatrix d).mulVec (restrictedNumerator p) = fun _ => delta d p := by
  constructor
  · rw [Matrix.det_fin_three]
    simp [restrictedMatrix, delta, Matrix.sub_apply]
    ring
  · funext i
    fin_cases i <;>
      simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three, restrictedMatrix,
        restrictedNumerator, delta, Matrix.one_apply, Matrix.sub_apply] <;> ring

private theorem restricted_matrix_nonneg {d : ℕ} (hd : 2 ≤ d) (i j : Fin 3) :
    0 ≤ restrictedMatrix d i j := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  fin_cases i <;> fin_cases j <;> simp [restrictedMatrix, branching] <;> linarith

private theorem mulVec_mono_of_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v w : Fin 3 → ℝ} (h : ∀ i, v i ≤ w i) (i : Fin 3) :
    A.mulVec v i ≤ A.mulVec w i := by
  simp only [Matrix.mulVec_apply, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA i j)

/-- [PROVED] A positive three-state resolvent gives a convergent geometric path series. -/
theorem restricted_matrix_series {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 0 ≤ p)
    (hΔ : 0 < delta d p) :
    let M := restrictedMatrix d
    let h := fun i => restrictedNumerator p i / delta d p
    (∀ i, 0 < h i ∧ (p • M).mulVec h i < h i) ∧
    ((1 - p • M)⁻¹).mulVec (fun _ => 1) = h ∧
    ∀ i, HasSum (fun n : ℕ => p ^ n * ((M ^ n).mulVec (fun _ => 1)) i) (h i) := by
  let M := restrictedMatrix d
  let A : Matrix (Fin 3) (Fin 3) ℝ := p • M
  let h := fun i => restrictedNumerator p i / delta d p
  let ones : Fin 3 → ℝ := fun _ => 1
  have hA (i j : Fin 3) : 0 ≤ A i j := mul_nonneg hp (restricted_matrix_nonneg hd i j)
  have hpos (i : Fin 3) : 0 < h i := by
    apply div_pos _ hΔ
    fin_cases i <;> simp [restrictedNumerator] <;> positivity
  have hsolve : (1 - A).mulVec h = ones := by
    have hh : h = (delta d p)⁻¹ • restrictedNumerator p := by
      funext i
      simp [h, div_eq_mul_inv, mul_comm]
    rw [hh, Matrix.mulVec_smul, (restricted_matrix_identity d p).2]
    funext i
    simp [ones, hΔ.ne']
  have hsub (i : Fin 3) : h i - A.mulVec h i = 1 := by
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, ones] using congrFun hsolve i
  have hinv : ((1 - A)⁻¹).mulVec ones = h := by
    have hunit : IsUnit (1 - A).det := by
      rw [(restricted_matrix_identity d p).1]
      exact isUnit_iff_ne_zero.mpr hΔ.ne'
    rw [← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  have hvec_nonneg (i : Fin 3) : 0 ≤ A.mulVec h i := by
    simpa only [Matrix.mulVec_zero, Pi.zero_apply] using mulVec_mono_of_nonneg (v := 0) hA (fun j => (hpos j).le) i
  have hone (i : Fin 3) : 1 ≤ h i := by linarith [hsub i, hvec_nonneg i]
  have hmax (i : Fin 3) : h i ≤ h 0 := by
    apply div_le_div_of_nonneg_right _ hΔ.le
    fin_cases i <;> simp [restrictedNumerator] <;> nlinarith [sq_nonneg p]
  let r : ℝ := 1 - (h 0)⁻¹
  have hr₀ : 0 ≤ r := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hone 0))
  have hr₁ : r < 1 := sub_lt_self _ (inv_pos.mpr (hpos 0))
  have hcontract (i : Fin 3) : A.mulVec h i ≤ r * h i := by
    have hi : (h 0)⁻¹ * h i ≤ 1 := by
      calc
        (h 0)⁻¹ * h i ≤ (h 0)⁻¹ * h 0 := mul_le_mul_of_nonneg_left (hmax i) (inv_nonneg.mpr (hpos 0).le)
        _ = 1 := inv_mul_cancel₀ (hpos 0).ne'
    rw [show r = 1 - (h 0)⁻¹ from rfl, sub_mul, one_mul]
    linarith [hsub i]
  have hpow (n : ℕ) (i : Fin 3) : 0 ≤ (A ^ n).mulVec h i ∧ (A ^ n).mulVec h i ≤ r ^ n * h i := by
    induction n generalizing i with
    | zero => simp [Matrix.one_mulVec, (hpos i).le]
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine ⟨?_, ?_⟩
      · simpa only [Matrix.mulVec_zero, Pi.zero_apply] using
          mulVec_mono_of_nonneg (v := 0) hA (fun j => (ih j).1) i
      · calc
          A.mulVec ((A ^ n).mulVec h) i ≤ A.mulVec (r ^ n • h) i :=
            mulVec_mono_of_nonneg hA (fun j => (ih j).2) i
          _ = r ^ n * A.mulVec h i := by rw [Matrix.mulVec_smul]; rfl
          _ ≤ r ^ (n + 1) * h i := by
            rw [pow_succ, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hcontract i) (pow_nonneg hr₀ _)
  have hstep (n : ℕ) (i : Fin 3) :
      (A ^ n).mulVec ones i = (A ^ n).mulVec h i - (A ^ (n + 1)).mulVec h i := by
    have hh : ones = h - A.mulVec h := by funext j; exact (hsub j).symm
    rw [hh, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ]
    rfl
  have hpartial (i : Fin 3) (n : ℕ) :
      ∑ j ∈ Finset.range n, (A ^ j).mulVec ones i = h i - (A ^ n).mulVec h i := by
    induction n with
    | zero => simp [Matrix.one_mulVec]
    | succ n ih => rw [Finset.sum_range_succ, ih, hstep]; ring
  refine ⟨fun i => ⟨hpos i, by linarith [hsub i]⟩, hinv, fun i => ?_⟩
  have hzero : Tendsto (fun n : ℕ => (A ^ n).mulVec h i) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ => r ^ n * h i) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const (h i)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (hpow n i).1) (fun n => (hpow n i).2)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr
  · have hterm (n : ℕ) : (A ^ n).mulVec ones i = p ^ n * ((M ^ n).mulVec ones) i := by
      simp [A, smul_pow, Matrix.smul_mulVec]
    change Tendsto (fun n => ∑ j ∈ Finset.range n, p ^ j * ((M ^ j).mulVec ones) i) atTop (𝓝 (h i))
    simp only [← hterm, hpartial]
    simpa using tendsto_const_nhds.sub hzero
  · have hM (n : ℕ) (i : Fin 3) : 0 ≤ (M ^ n).mulVec ones i := by
      induction n generalizing i with
      | zero => simp [Matrix.one_mulVec, ones]
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simpa only [Matrix.mulVec_zero, Pi.zero_apply] using
          mulVec_mono_of_nonneg (v := 0) (restricted_matrix_nonneg hd) (fun j => ih j) i
    exact mul_nonneg (pow_nonneg hp _) (hM n i)

/-- [PROVED] The weighted restricted-walk count is summable wherever the determinant is positive. -/
theorem restricted_path_series_proved {p : ℝ} (hp : 0 ≤ p) (hΔ : 0 < delta dd p) :
    let h := fun i => restrictedNumerator p i / delta dd p
    Summable (fun n => (restrictedCount dd n : ℝ) * p ^ n) ∧
      (∑' n, (restrictedCount dd n : ℝ) * p ^ n) = 1 + 2 * (dd : ℝ) * p * h 0 := by
  let D : ℝ := 2 * (dd : ℝ)
  let h := fun i => restrictedNumerator p i / delta dd p
  have hs := (restricted_matrix_series (d := dd) (by decide) hp hΔ).2.2 0
  have htail : HasSum (fun n => (restrictedCount dd (n + 1) : ℝ) * p ^ (n + 1)) (D * p * h 0) := by
    have he (n : ℕ) : (restrictedCount dd (n + 1) : ℝ) * p ^ (n + 1) =
        D * p * (p ^ n * (restrictedMatrix dd ^ n).mulVec (fun _ => 1) 0) := by
      rw [restricted_count_proved, pow_succ]
      dsimp [D]
      ring
    simp only [he]
    exact hs.mul_left (D * p)
  have hsum : Summable (fun n => (restrictedCount dd n : ℝ) * p ^ n) :=
    (summable_nat_add_iff 1).mp htail.summable
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add, htail.tsum_eq]
  simp [restrictedCount_zero, D, h]

section PercolationWalks

open MSF.Highdim (SpreadBond SpreadWgt spreadGraph spreadOpened)
open scoped ENNReal
open private spreadOpened_symm spreadWeight_eq_label from MSF.Highdim.ProofForestLower

variable {d : ℕ}

private def openGraph (ω : SpreadWgt d 1) (p : ℝ) : SimpleGraph (Site d) where
  Adj := spreadOpened ω p
  symm := ⟨fun _ _ => spreadOpened_symm⟩
  loopless := ⟨fun x h => (spreadGraph d 1).loopless.irrefl x h.1⟩

private theorem openGraph_le (ω : SpreadWgt d 1) (p : ℝ) : openGraph ω p ≤ spreadGraph d 1 :=
  fun _ _ h => h.1

private theorem walk_of_reachable {ω : SpreadWgt d 1} {p : ℝ} {x y : Site d}
    (h : Relation.ReflTransGen (spreadOpened ω p) x y) : Nonempty ((openGraph ω p).Walk x y) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | tail _ h ih => obtain ⟨w⟩ := ih; exact ⟨w.concat h⟩

private def increments {H : SimpleGraph (Site d)} {x y : Site d} : H.Walk x y → List (Site d)
  | .nil => []
  | .cons (u := u) (v := v) _ w => (v - u) :: increments w

private theorem scan_increments {H : SimpleGraph (Site d)} {x y : Site d} (w : H.Walk x y) :
    (increments w).scanl (· + ·) x = w.support := by
  induction w with
  | nil => rfl
  | @cons u v y _ w ih =>
    have he : u + (v - u) = v := by abel
    simp [increments, he, ih]

private theorem increments_length {H : SimpleGraph (Site d)} {x y : Site d} (w : H.Walk x y) :
    (increments w).length = w.length := by induction w <;> simp_all [increments]

private theorem increments_sum {H : SimpleGraph (Site d)} {x y : Site d} (w : H.Walk x y) :
    (increments w).sum = y - x := by
  induction w with
  | nil => simp [increments]
  | cons h w ih => simp only [increments, List.sum_cons, ih]; abel

private theorem increments_unit {x y : Site d} (w : (spreadGraph d 1).Walk x y) : NearestNeighbour (increments w) := by
  induction w with
  | nil => simp [increments, NearestNeighbour]
  | @cons u v y h w ih =>
    apply nearest_cons.mpr ⟨?_, ih⟩
    change spreadAdj 1 u v at h
    simpa only [UnitStep, spreadAdj, Pi.zero_apply, Pi.sub_apply, zero_sub, neg_sub] using h

private def walkBonds {x y : Site d} (w : (spreadGraph d 1).Walk x y) : Finset (SpreadBond d 1) :=
  w.edges.toFinset.attach.map
    ⟨fun e : ↥w.edges.toFinset => (⟨e.1, w.edges_subset_edgeSet (List.mem_toFinset.mp e.2)⟩ : SpreadBond d 1),
      fun _ _ h => Subtype.ext (congrArg (fun e : SpreadBond d 1 => e.val) h)⟩

private theorem mem_walkBonds {x y : Site d} {w : (spreadGraph d 1).Walk x y} {e : SpreadBond d 1} :
    e ∈ walkBonds w ↔ e.1 ∈ w.edges := by
  unfold walkBonds
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_map.mp h
    exact List.mem_toFinset.mp f.2
  · intro h
    exact Finset.mem_map.mpr ⟨⟨e.1, List.mem_toFinset.mpr h⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private theorem card_walkBonds {x y : Site d} {w : (spreadGraph d 1).Walk x y} (h : w.IsPath) :
    (walkBonds w).card = w.length := by
  rw [walkBonds, Finset.card_map, Finset.card_attach, List.toFinset_card_of_nodup
    (w.edges_nodup_of_support_nodup h.support_nodup), SimpleGraph.Walk.length_edges]

private theorem open_walk_labels {ω : SpreadWgt d 1} {p : ℝ} {x y : Site d}
    (w : (openGraph ω p).Walk x y) {e : SpreadBond d 1} (he : e.1 ∈ w.edges) : (ω e : ℝ) ≤ p := by
  induction w with
  | nil => simp at he
  | @cons u v z h w ih =>
    rcases List.mem_cons.mp he with he | he
    · have h' : spreadOpened ω p u v := h
      have he' : e = ⟨s(u, v), h'.1⟩ := Subtype.ext he
      rw [he', ← spreadWeight_eq_label ω h'.1]
      exact h'.2
    · exact ih he

private def wordEvent (p : unitInterval) (x : Site d) (w : List (Site d)) : Set (SpreadWgt d 1) :=
  if h : ∃ v : (spreadGraph d 1).Walk 0 x, increments v = w ∧ v.IsPath then
    (↑(walkBonds h.choose) : Set (SpreadBond d 1)).pi (fun _ => Iic p)
  else ∅

private theorem wordEvent_measure_le (p : unitInterval) (x : Site d) (w : List (Site d)) :
    spreadLaw d 1 (wordEvent p x w) ≤ if w.sum = x then ENNReal.ofReal (p : ℝ) ^ w.length else 0 := by
  unfold wordEvent
  split
  · rename_i h
    have hsum : w.sum = x := by rw [← h.choose_spec.1, increments_sum, sub_zero]
    have hlen : h.choose.length = w.length := (increments_length _).symm.trans (congrArg List.length h.choose_spec.1)
    rw [ite_eq_left hsum, spreadLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
    simp [unitInterval.volume_Iic, card_walkBonds h.choose_spec.2, hlen]
  · simp

private abbrev RestrictedWordIndex (d : ℕ) := Σ n : ℕ, {w // w ∈ restrictedWords d n}

private theorem reachable_word {ω : SpreadWgt d 1} (p : unitInterval) (x : Site d)
    (hω : x ∈ spreadCluster ω (p : ℝ) 0) :
    ∃ word : List (Site d), SimplePath word ∧ word.sum = x ∧ ω ∈ wordEvent p x word := by
  obtain ⟨w⟩ := walk_of_reachable hω
  let w' := w.toPath.val
  let path := w'.mapLe (openGraph_le ω (p : ℝ))
  have hp : path.IsPath := by
    exact SimpleGraph.Walk.IsPath.mk' (by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact w.toPath.2.support_nodup)
  let word := increments path
  have hs : SimplePath word := ⟨increments_unit path, by rw [scan_increments]; exact hp.support_nodup⟩
  refine ⟨word, hs, by simp [word, increments_sum], ?_⟩
  have hex : ∃ v : (spreadGraph d 1).Walk 0 x, increments v = word ∧ v.IsPath := ⟨path, rfl, hp⟩
  change ω ∈ wordEvent p x word
  rw [wordEvent, dite_eq_left hex]
  have heq : hex.choose = path := by
    apply SimpleGraph.Walk.ext_support
    rw [← scan_increments, ← scan_increments, hex.choose_spec.1]
  intro e he
  have he' := mem_walkBonds.mp he
  rw [heq, SimpleGraph.Walk.edges_mapLe_eq_edges] at he'
  exact open_walk_labels w' he'

private theorem reachable_subset_wordEvents (p : unitInterval) (x : Site d) :
    {ω | x ∈ spreadCluster ω (p : ℝ) 0} ⊆ ⋃ j : RestrictedWordIndex d, wordEvent p x j.2.1 := by
  intro ω hω
  obtain ⟨word, hs, -, hw⟩ := reachable_word p x hω
  let j : RestrictedWordIndex d := ⟨word.length, word, mem_restrictedWords.mpr
    ⟨rfl, ⟨hs.1, hs.avoidsReturn (by decide)⟩, hs.avoidsReturn (by decide)⟩⟩
  exact Set.mem_iUnion.mpr ⟨j, hw⟩

private abbrev SimpleEnding (x : Site d) := {w : List (Site d) // SimplePath w ∧ w.sum = x}

private theorem measure_le_simple_walk_series (p : unitInterval) (x : Site d) :
    spreadLaw d 1 {ω | x ∈ spreadCluster ω (p : ℝ) 0} ≤
      ∑' w : SimpleEnding x, (ENNReal.ofReal (p : ℝ)) ^ w.1.length := by
  have hsub : {ω | x ∈ spreadCluster (R := 1) ω (p : ℝ) 0} ⊆ ⋃ w : SimpleEnding x, wordEvent p x w.1 := by
    intro ω hω
    obtain ⟨w, hs, hx, hw⟩ := reachable_word p x hω
    exact mem_iUnion.mpr ⟨⟨w, hs, hx⟩, hw⟩
  exact (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun w => by
    simpa [w.2.2] using wordEvent_measure_le p x w.1))

private theorem percolation_restricted_bound {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (h : Summable (fun n => (restrictedCount dd n : ℝ) * p ^ n)) :
    Summable (tau p) ∧ chi p ≤ ∑' n, (restrictedCount dd n : ℝ) * p ^ n := by
  let P : unitInterval := ⟨p, hp⟩
  let wgt (j : RestrictedWordIndex dd) : ℝ≥0∞ := (ENNReal.ofReal p) ^ j.1
  let bound (x : Site dd) := ∑' j : RestrictedWordIndex dd, if j.2.1.sum = x then wgt j else 0
  have hmass : (∑' j, wgt j) = ENNReal.ofReal (∑' n, (restrictedCount dd n : ℝ) * p ^ n) := by
    rw [ENNReal.tsum_sigma' wgt, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 n)) h]
    apply tsum_congr
    intro n
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow hp.1, ENNReal.ofReal_natCast]
    simp [wgt, tsum_fintype, restrictedCount_eq_card]
  have hbound : (∑' x, bound x) = ∑' j, wgt j := by
    unfold bound
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro j
    simp [eq_comm]
  have hfinite : (∑' x, bound x) ≠ ⊤ := by rw [hbound, hmass]; exact ENNReal.ofReal_ne_top
  have hx_fin (x : Site dd) : bound x ≠ ⊤ := ne_top_of_le_ne_top hfinite (ENNReal.le_tsum x)
  have hpoint (x : Site dd) : tau p x ≤ (bound x).toReal := by
    apply ENNReal.toReal_mono (hx_fin x)
    have he := measure_mono (μ := spreadLaw dd 1) (reachable_subset_wordEvents P x)
    exact he.trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => by
      have hj := wordEvent_measure_le P x j.2.1
      simpa only [(mem_restrictedWords.mp j.2.2).1] using hj))
  have hbs := ENNReal.summable_toReal hfinite
  have ht := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hpoint hbs
  refine ⟨ht, (ht.tsum_le_tsum hpoint hbs).trans_eq ?_⟩
  rw [← ENNReal.tsum_toReal_eq hx_fin, hbound, hmass,
    ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 n))]

end PercolationWalks

/-- Insertion weights at a single site, summed by the number of inserted squares. -/
def insertionTerm {d : ℕ} (A : Site d) (B : Option (Site d)) (w : Site d) (n : ℕ) : ℝ :=
  ({squares : List (Square d) | squares.length = n ∧ AllowedSquares A B w squares}.ncard : ℝ) *
    (branching d)⁻¹ ^ (4 * n)

/-- Counts for an additional square, and lower bounds for the first square and its generating
series with and without a perpendicular direction `B`. -/
def SquareChoiceBounds (d H K₁ K₂ : ℕ) : Prop :=
  ∀ (A w : Site d), UnitStep A → UnitStep w →
    {square | SquareAllowed w square}.ncard = H ∧
    ∀ B : Option (Site d), (∀ b, B = some b → UnitStep b ∧ Perpendicular A b) →
      let K := if B.isSome then K₁ else K₂
      K ≤ {square | AllowedSquares A B w [square]}.ncard ∧
      Summable (insertionTerm A B w) ∧
      1 + (K : ℝ) / (branching d ^ 4 - H) ≤ ∑' n, insertionTerm A B w n

section SquareCounts

private theorem perpendicular_symm {d : ℕ} {a b : Site d} (h : Perpendicular a b) : Perpendicular b a := by
  simpa only [Perpendicular, mul_comm] using h

private def perpSteps (a : Site dd) : Finset (Site dd) := ((unitSteps dd).erase a).erase (-a)

private theorem mem_perpSteps {a b : Site dd} (ha : UnitStep a) : b ∈ perpSteps a ↔ UnitStep b ∧ Perpendicular a b := by
  constructor
  · intro h
    obtain ⟨hn, h'⟩ := Finset.mem_erase.mp h
    obtain ⟨he, hu⟩ := Finset.mem_erase.mp h'
    have hb := mem_unitSteps.mp hu
    refine ⟨hb, (unit_axis_cases ha hb).resolve_left (Ne.symm he) |>.resolve_left ?_⟩
    exact fun h => hn (by simpa using congrArg Neg.neg h.symm)
  · rintro ⟨hb, hp⟩
    have hn := perpendicular_ne ha hp
    exact Finset.mem_erase.mpr ⟨fun he => hn.2 (by simp [he]), Finset.mem_erase.mpr ⟨Ne.symm hn.1, mem_unitSteps.mpr hb⟩⟩

private theorem card_perpSteps {a : Site dd} (ha : UnitStep a) : (perpSteps a).card = 18 := by
  unfold perpSteps
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm (unitStep_ne_neg ha), mem_unitSteps.mpr (unitStep_neg ha)⟩),
    Finset.card_erase_of_mem (mem_unitSteps.mpr ha), card_unitSteps]
  decide

private def squarePool (F : Finset (Site dd)) : Finset (Square dd) :=
  (F.product (unitSteps dd)).filter fun s => Perpendicular s.1 s.2

private theorem mem_squarePool {F : Finset (Site dd)} {s : Square dd} :
    s ∈ squarePool F ↔ s.1 ∈ F ∧ UnitStep s.2 ∧ Perpendicular s.1 s.2 := by
  simp [squarePool, mem_unitSteps, and_assoc]

private theorem second_fiber {F : Finset (Site dd)} {a : Site dd} (ha : a ∈ F) (hu : UnitStep a) :
    ((squarePool F).filter (fun s => s.1 = a)).card = 18 := by
  rw [← card_perpSteps hu]
  apply Finset.card_bij (fun s _ => s.2)
  · intro s hs
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hs
    exact (mem_perpSteps hu).mpr ⟨(mem_squarePool.mp hs).2.1, he ▸ (mem_squarePool.mp hs).2.2⟩
  · rintro ⟨b, c⟩ hs ⟨b', c'⟩ ht he
    exact Prod.ext ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm) he
  · intro b hb
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨mem_squarePool.mpr ⟨ha, (mem_perpSteps hu).mp hb⟩, rfl⟩, rfl⟩

private theorem card_squarePool {F : Finset (Site dd)} (hF : F ⊆ unitSteps dd) :
    (squarePool F).card = F.card * 18 := by
  have h : ((squarePool F).filter (fun q => q.1 ∈ F)) = squarePool F := by
    exact Finset.filter_true_of_mem fun q hq => (mem_squarePool.mp hq).1
  rw [← h, ← Finset.sum_card_fiberwise_eq_card_filter _ _ Prod.fst, Finset.sum_const_nat]
  exact fun a ha => second_fiber ha (mem_unitSteps.mp (hF ha))

private def extraSquares (w : Site dd) : Finset (Square dd) :=
  (squarePool (unitSteps dd)).filter (fun q => q.2 ≠ w)

private theorem mem_extraSquares {w : Site dd} {s : Square dd} : s ∈ extraSquares w ↔ SquareAllowed w s := by
  simp [extraSquares, mem_squarePool, mem_unitSteps, SquareAllowed, and_assoc]

private theorem first_fiber_le {F C : Finset (Site dd)} (hF : F ⊆ unitSteps dd) {t : Site dd} (ht : UnitStep t)
    (hC : ∀ a ∈ F, a ∈ perpSteps t → a ∈ C) : ((squarePool F).filter (fun q => q.2 = t)).card ≤ C.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    obtain ⟨h₁, -, hp⟩ := mem_squarePool.mp hq
    exact hC q.1 h₁ ((mem_perpSteps ht).mpr ⟨mem_unitSteps.mp (hF h₁), he ▸ perpendicular_symm hp⟩)
  · intro q hq r hr he
    exact Prod.ext he ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm)

private theorem card_extraSquares {w : Site dd} (hw : UnitStep w) : (extraSquares w).card = 342 := by
  have hfiber : ((squarePool (unitSteps dd)).filter (fun q => q.2 = w)).card = 18 := by
    rw [← card_perpSteps hw]
    apply Finset.card_bij (fun q _ => q.1)
    · intro q hq
      obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
      exact (mem_perpSteps hw).mpr ⟨mem_unitSteps.mp (mem_squarePool.mp hq).1,
        he ▸ perpendicular_symm (mem_squarePool.mp hq).2.2⟩
    · intro q hq r hr he
      exact Prod.ext he ((Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm)
    · intro a ha
      obtain ⟨ha, hp⟩ := (mem_perpSteps hw).mp ha
      exact ⟨(a, w), Finset.mem_filter.mpr ⟨mem_squarePool.mpr ⟨mem_unitSteps.mpr ha, hw, perpendicular_symm hp⟩,
        rfl⟩, rfl⟩
  have h := Finset.card_filter_add_card_filter_not (s := squarePool (unitSteps dd)) (fun q => q.2 ≠ w)
  change (extraSquares w).card + ((squarePool (unitSteps dd)).filter (fun q => ¬(q.2 ≠ w))).card = _ at h
  simp only [not_not, hfiber, card_squarePool (fun _ h => h), card_unitSteps, dd] at h
  omega

private def firstSquares (A : Site dd) (B : Option (Site dd)) (w : Site dd) : Finset (Square dd) :=
  (extraSquares w).filter fun q => q.1 ≠ A ∧ some q.1 ≠ B ∧ q.2 ≠ A

private theorem mem_firstSquares {A w : Site dd} {B : Option (Site dd)} {q : Square dd} :
    q ∈ firstSquares A B w ↔ AllowedSquares A B w [q] := by
  simp [firstSquares, mem_extraSquares, SquareAllowed, AllowedSquares, and_assoc, and_left_comm, and_comm]

private theorem firstSquares_bound {A w : Site dd} (hA : UnitStep A) (hw : UnitStep w)
    (B : Option (Site dd)) (hB : ∀ b, B = some b → UnitStep b ∧ Perpendicular A b) :
    (if B.isSome then 290 else 306) ≤ (firstSquares A B w).card := by
  let F := (unitSteps dd).filter (fun a => a ≠ A ∧ some a ≠ B)
  have hF : F ⊆ unitSteps dd := Finset.filter_subset _ _
  let remove (t : Site dd) := (squarePool F).filter fun q => q.2 ≠ t
  have hfirst : firstSquares A B w = (remove A).filter fun q => q.2 ≠ w := by
    ext q
    simp [firstSquares, mem_extraSquares, SquareAllowed, remove, mem_squarePool, F, mem_unitSteps,
      and_assoc, and_comm, and_left_comm]
  have hsum₁ : (remove A).card + ((squarePool F).filter fun q => q.2 = A).card = F.card * 18 := by
    simpa only [remove, not_not, card_squarePool hF] using
      Finset.card_filter_add_card_filter_not (s := squarePool F) (fun q => q.2 ≠ A)
  have hsum₂ : (firstSquares A B w).card + ((remove A).filter fun q => q.2 = w).card = (remove A).card := by
    simpa only [hfirst, not_not] using Finset.card_filter_add_card_filter_not (s := remove A) (fun q => q.2 ≠ w)
  have hsubset : ((remove A).filter fun q => q.2 = w) ⊆ (squarePool F).filter (fun q => q.2 = w) := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
  cases B with
  | none =>
    have hf : F = (unitSteps dd).erase A := by ext a; simp [F, and_comm]
    have hcard : F.card = 19 := by rw [hf, Finset.card_erase_of_mem (mem_unitSteps.mpr hA), card_unitSteps]; decide
    have ha := first_fiber_le hF hA (C := perpSteps A) (fun _ _ h => h)
    have hw' := (Finset.card_le_card hsubset).trans (first_fiber_le hF hw (C := perpSteps w) (fun _ _ h => h))
    rw [card_perpSteps hA] at ha
    rw [card_perpSteps hw] at hw'
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    omega
  | some B =>
    obtain ⟨hBu, hAB⟩ := hB B rfl
    have hne := perpendicular_ne hA hAB
    have hf : F = ((unitSteps dd).erase A).erase B := by ext a; simp [F, and_comm, and_left_comm, and_assoc]
    have hcard : F.card = 18 := by
      rw [hf, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne.1, mem_unitSteps.mpr hBu⟩),
        Finset.card_erase_of_mem (mem_unitSteps.mpr hA), card_unitSteps]
      decide
    have hbudget (t : Site dd) (ht : UnitStep t) (u : Site dd) (hu : u ∈ perpSteps t) (huf : u ∉ F) :
        ((squarePool F).filter fun q => q.2 = t).card ≤ 17 := by
      have h := first_fiber_le hF ht (C := (perpSteps t).erase u)
        (fun a ha hat => Finset.mem_erase.mpr ⟨fun h => huf (h ▸ ha), hat⟩)
      rwa [Finset.card_erase_of_mem hu, card_perpSteps ht] at h
    have ha := hbudget A hA B ((mem_perpSteps hA).mpr ⟨hBu, hAB⟩) (by simp [hf])
    have hw' : ((squarePool F).filter fun q => q.2 = w).card ≤ 17 := by
      rcases unit_axis_cases hA hw with rfl | he | hp
      · exact ha
      · have hb : Perpendicular w B := by
          unfold Perpendicular at hAB ⊢
          simp only [he, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hAB
          exact hAB
        exact hbudget w hw B ((mem_perpSteps hw).mpr ⟨hBu, hb⟩) (by simp [hf])
      · exact hbudget w hw A ((mem_perpSteps hw).mpr ⟨hA, perpendicular_symm hp⟩) (by simp [hf])
    have hw'' := (Finset.card_le_card hsubset).trans hw'
    simp only [Option.isSome_some, ite_true]
    omega

private def FreeSquares (w : Site dd) (qs : List (Square dd)) : Prop :=
  (∀ q ∈ qs, UnitStep q.1 ∧ UnitStep q.2 ∧ Perpendicular q.1 q.2) ∧
  qs.IsChain (fun q next => q.2 ≠ next.1) ∧ ∀ q, qs.getLast? = some q → q.2 ≠ w

private def followingSquare (w : Site dd) (qs : List (Square dd)) : Site dd :=
  (qs.head?.map Prod.fst).getD w

private theorem free_squares_cons (w : Site dd) (q : Square dd) (qs : List (Square dd)) :
    FreeSquares w (q :: qs) ↔ q ∈ extraSquares (followingSquare w qs) ∧ FreeSquares w qs := by
  cases qs with
  | nil => simp [FreeSquares, followingSquare, mem_extraSquares, SquareAllowed, and_assoc]
  | cons r rs =>
    simp only [FreeSquares, List.isChain_cons, List.getLast?_cons_cons, List.forall_mem_cons,
      followingSquare, List.head?_cons, Option.map_some, Option.getD_some, Option.mem_some_iff,
      forall_eq', mem_extraSquares, SquareAllowed]
    tauto

private theorem allowed_squares_cons (A : Site dd) (B : Option (Site dd)) (w : Site dd) (q : Square dd)
    (qs : List (Square dd)) :
    AllowedSquares A B w (q :: qs) ↔ q ∈ firstSquares A B (followingSquare w qs) ∧ FreeSquares w qs := by
  have hr : AllowedSquares A B w (q :: qs) ↔
      FreeSquares w (q :: qs) ∧ q.1 ≠ A ∧ some q.1 ≠ B ∧ q.2 ≠ A := by
    simp [AllowedSquares, FreeSquares, and_assoc, and_left_comm, and_comm]
  simp [hr, free_squares_cons, firstSquares, and_assoc, and_left_comm, and_comm]

private theorem followingSquare_unit {w : Site dd} (hw : UnitStep w) {qs : List (Square dd)}
    (h : FreeSquares w qs) : UnitStep (followingSquare w qs) := by
  cases qs with
  | nil => exact hw
  | cons q qs => exact (h.1 q (by simp)).1

private def prependSquareEmbedding : (Σ _ : List (Square dd), Square dd) ↪ List (Square dd) where
  toFun x := x.2 :: x.1
  inj' := by rintro ⟨qs, q⟩ ⟨rs, r⟩ h; simpa [and_comm] using h

private def extendSquareRuns (s : Finset (List (Square dd))) (f : List (Square dd) → Finset (Square dd)) :=
  (s.sigma f).map prependSquareEmbedding

private theorem mem_extendSquare_cons {s : Finset (List (Square dd))} {f : List (Square dd) → Finset (Square dd)}
    {q : Square dd} {qs : List (Square dd)} : q :: qs ∈ extendSquareRuns s f ↔ qs ∈ s ∧ q ∈ f qs := by
  constructor
  · intro h
    obtain ⟨⟨rs, r⟩, hrs, heq⟩ := Finset.mem_map.mp h
    have heq' : r :: rs = q :: qs := heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq'
    exact Finset.mem_sigma.mp hrs
  · intro h
    exact Finset.mem_map.mpr ⟨⟨qs, q⟩, Finset.mem_sigma.mpr h, rfl⟩

private theorem nil_not_mem_extendSquare (s : Finset (List (Square dd))) (f : List (Square dd) → Finset (Square dd)) :
    [] ∉ extendSquareRuns s f := by
  rintro h
  obtain ⟨⟨qs, q⟩, -, he⟩ := Finset.mem_map.mp h
  cases he

private theorem card_extendSquare (s : Finset (List (Square dd))) (f : List (Square dd) → Finset (Square dd)) :
    (extendSquareRuns s f).card = ∑ qs ∈ s, (f qs).card := by simp [extendSquareRuns, Finset.card_sigma]

private def freeRuns (w : Site dd) : ℕ → Finset (List (Square dd))
  | 0 => {[]}
  | n + 1 => extendSquareRuns (freeRuns w n) (fun qs => extraSquares (followingSquare w qs))

private def allowedRuns (A : Site dd) (B : Option (Site dd)) (w : Site dd) : ℕ → Finset (List (Square dd))
  | 0 => {[]}
  | n + 1 => extendSquareRuns (freeRuns w n) (fun qs => firstSquares A B (followingSquare w qs))

private theorem mem_freeRuns {w : Site dd} {qs : List (Square dd)} {n : ℕ} :
    qs ∈ freeRuns w n ↔ qs.length = n ∧ FreeSquares w qs := by
  induction n generalizing qs with
  | zero => cases qs <;> simp [freeRuns, FreeSquares]
  | succ n ih =>
    cases qs <;> simp [freeRuns, mem_extendSquare_cons, nil_not_mem_extendSquare, ih, free_squares_cons,
      and_assoc, and_comm, and_left_comm]

private theorem mem_allowedRuns {A w : Site dd} {B : Option (Site dd)} {qs : List (Square dd)} {n : ℕ} :
    qs ∈ allowedRuns A B w n ↔ qs.length = n ∧ AllowedSquares A B w qs := by
  cases n with
  | zero => cases qs <;> simp [allowedRuns, AllowedSquares]
  | succ n =>
    cases qs <;> simp [allowedRuns, mem_extendSquare_cons, nil_not_mem_extendSquare, mem_freeRuns,
      allowed_squares_cons, and_assoc, and_comm, and_left_comm]

private theorem card_freeRuns {w : Site dd} (hw : UnitStep w) (n : ℕ) : (freeRuns w n).card = 342 ^ n := by
  induction n with
  | zero => simp [freeRuns]
  | succ n ih =>
    rw [freeRuns, card_extendSquare, pow_succ, ← ih]
    exact Finset.sum_const_nat fun qs hq => card_extraSquares (followingSquare_unit hw (mem_freeRuns.mp hq).2)

private theorem card_allowedRuns_bounds {A w : Site dd} (hA : UnitStep A) (hw : UnitStep w)
    (B : Option (Site dd)) (hB : ∀ b, B = some b → UnitStep b ∧ Perpendicular A b) (n : ℕ) :
    (if B.isSome then 290 else 306) * 342 ^ n ≤ (allowedRuns A B w (n + 1)).card ∧
      (allowedRuns A B w (n + 1)).card ≤ 342 ^ (n + 1) := by
  rw [allowedRuns, card_extendSquare, pow_succ, ← card_freeRuns hw, Nat.mul_comm (if B.isSome then 290 else 306)]
  constructor
  · rw [← Finset.sum_const_nat (f := fun _ => if B.isSome then 290 else 306) (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun qs hq => firstSquares_bound hA (followingSquare_unit hw (mem_freeRuns.mp hq).2) B hB
  · rw [← Finset.sum_const_nat (f := fun _ => 342) (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun qs hq => (Finset.card_filter_le _ _).trans_eq
      (card_extraSquares (followingSquare_unit hw (mem_freeRuns.mp hq).2))

private theorem insertionTerm_card (A : Site dd) (B : Option (Site dd)) (w : Site dd) (n : ℕ) :
    insertionTerm A B w n = ((allowedRuns A B w n).card : ℝ) * (1 / 19) ^ (4 * n) := by
  have h : {qs : List (Square dd) | qs.length = n ∧ AllowedSquares A B w qs} = ↑(allowedRuns A B w n) :=
    Set.ext fun _ => mem_allowedRuns.symm
  rw [insertionTerm, h, Set.ncard_coe_finset]
  norm_num [branching]

/-- [PROVED] Backward square choices give exactly 342 extensions and the two first-square
lower bounds, with the corresponding summable insertion series. -/
theorem square_choice_bounds_proved : SquareChoiceBounds dd 342 290 306 := by
  intro A w hA hw
  have he : {q | SquareAllowed w q} = ↑(extraSquares w) := Set.ext fun _ => mem_extraSquares.symm
  refine ⟨by rw [he, Set.ncard_coe_finset, card_extraSquares hw], fun B hB => ?_⟩
  let K := if B.isSome then 290 else 306
  have hf : {q | AllowedSquares A B w [q]} = ↑(firstSquares A B w) := Set.ext fun _ => mem_firstSquares.symm
  refine ⟨by rw [hf, Set.ncard_coe_finset]; exact firstSquares_bound hA hw B hB, ?_⟩
  let b : ℝ := (1 / 19) ^ 4
  let r : ℝ := 342 * b
  have hr₀ : 0 ≤ r := by norm_num [r, b]
  have hr₁ : r < 1 := by norm_num [r, b]
  have hgeom := summable_geometric_of_lt_one hr₀ hr₁
  have hpow (n : ℕ) : (1 / 19 : ℝ) ^ (4 * (n + 1)) = b * b ^ n := by
    rw [pow_mul, pow_succ']
  have hterm (n : ℕ) : (K : ℝ) * b * r ^ n ≤ insertionTerm A B w (n + 1) ∧
      insertionTerm A B w (n + 1) ≤ r * r ^ n := by
    rw [insertionTerm_card, hpow]
    obtain ⟨hlo, hhi⟩ := card_allowedRuns_bounds hA hw B hB n
    have hlo' : (K : ℝ) * (342 : ℝ)^n ≤ (allowedRuns A B w (n + 1)).card := by exact_mod_cast hlo
    have hhi' : ((allowedRuns A B w (n + 1)).card : ℝ) ≤ (342 : ℝ)^(n + 1) := by exact_mod_cast hhi
    have hb : 0 ≤ b * b ^ n := by dsimp [b]; positivity
    constructor
    · convert mul_le_mul_of_nonneg_right hlo' hb using 1
      dsimp [r]
      rw [mul_pow]
      ring
    · convert mul_le_mul_of_nonneg_right hhi' hb using 1
      dsimp [r]
      rw [mul_pow, pow_succ (342 : ℝ)]
      ring
  have htail : Summable (fun n => insertionTerm A B w (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by rw [insertionTerm_card]; positivity) (fun n => (hterm n).2)
      (hgeom.mul_left r)
  have htotal := (summable_nat_add_iff 1).mp htail
  refine ⟨htotal, ?_⟩
  have hle := (hgeom.mul_left ((K : ℝ) * b)).tsum_le_tsum (fun n => (hterm n).1) htail
  have hzero : insertionTerm A B w 0 = 1 := by simp [insertionTerm_card, allowedRuns]
  rw [htotal.tsum_eq_zero_add, hzero]
  apply add_le_add (le_refl _)
  apply le_trans _ hle
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁, mul_assoc]
  have hconst : b * (1 - r)⁻¹ = (branching dd ^ 4 - 342)⁻¹ := by norm_num [b, r, branching]
  rw [hconst, div_eq_mul_inv]
  norm_num [K]

end SquareCounts

/-- The two single-site insertion factors of Dec6, line 77. -/
def L₁ : ℝ := 1 + 290 / (19 ^ 4 - 342)

/-- The improved factor at sites without a forbidden direction `B`. -/
def L₂ : ℝ := 1 + 306 / (19 ^ 4 - 342)

private theorem preceding_next {d : ℕ} (w : List (Site d)) (i : ℕ) (hi : i < w.length) :
    preceding false w (i + 1) = w[i] :: preceding false w i := by
  simp only [preceding, Bool.false_eq_true, ite_false, List.nil_append, List.take_succ_eq_append_getElem hi,
    List.reverse_append, List.reverse_singleton, List.singleton_append]

private theorem thirdBack_unit {d : ℕ} {a b c : Site d} {tail : List (Site d)}
    (h : thirdBack (a :: b :: c :: tail) ≠ none) : UnitStep (a + b + c) := by
  have ht : UnitStep (-(a + (b + c))) := by
    by_contra ht
    apply h
    simp only [thirdBack, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      ht, and_false, ite_false]
  simpa [add_assoc] using unitStep_neg ht

private theorem thirdBack_absent_adjacent {d : ℕ} {w : List (Site d)} (hw : SimplePath w)
    (i : ℕ) (hi : i + 1 < w.length) :
    thirdBack (preceding false w i) = none ∨ thirdBack (preceding false w (i + 1)) = none := by
  by_contra! hb
  have hidx : i < w.length := by omega
  let e := w[i]
  have hnext : preceding false w (i + 1) = e :: preceding false w i := preceding_next w i hidx
  rcases hhist : preceding false w i with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · simp [hhist, thirdBack] at hb
  · simp [hhist, thirdBack] at hb
  · simp [hhist, thirdBack] at hb
  · rw [hhist] at hnext
    have hword : (w.take (i + 1)).reverse = e :: a :: b :: c :: tail := by
      simpa only [preceding, Bool.false_eq_true, ite_false, List.nil_append] using hnext
    have hnn : NearestNeighbour (e :: a :: b :: c :: tail) := by
      rw [← hword]
      exact fun _ hx => hw.1 _ (List.mem_of_mem_take (List.mem_reverse.mp hx))
    have hc : (e :: a :: b :: c :: tail).IsChain (fun a b => a ≠ -b) := by
      rw [← hword, List.isChain_reverse]
      exact ((avoidsReturn_two_iff.mp (hw.avoidsReturn (n := 2) (by decide))).take _).imp
        (fun _ _ h he => h (by simpa using congrArg Neg.neg he.symm))
    have hc' : c = -a := (unit_triple_iff (hnn _ (by simp)) (hnn _ (by simp))
      (hnn _ (by simp)) hc.tail.rel hc.tail.tail.rel).mp (thirdBack_unit (hhist ▸ hb.1))
    have hb' : b = -e := (unit_triple_iff (hnn _ (by simp)) (hnn _ (by simp))
      (hnn _ (by simp)) hc.rel hc.tail.rel).mp (thirdBack_unit (hnext ▸ hb.2))
    have hlen : 4 ≤ (w.take (i + 1)).length := by
      rw [← List.length_reverse, hword]
      simp
    have hsum : (((w.take (i + 1)).reverse).take 4).sum ≠ 0 := by
      rw [List.take_reverse, List.sum_reverse, List.length_take, Nat.min_eq_left hi.le, List.drop_take,
        show i + 1 - (i + 1 - 4) = 4 by simp only [List.length_take, Nat.min_eq_left hi.le] at hlen; omega]
      exact hw.avoidsReturn (n := 4) (by decide) (i + 1 - 4) (by
        simp only [List.length_take, Nat.min_eq_left hi.le] at hlen; omega)
    apply hsum
    rw [hword]
    simp [hc', hb']

/-- [PROVED] Sites with a third-predecessor exclusion are isolated, so at least half the sites
have the improved insertion factor. -/
theorem improved_factor_sites_proved {d : ℕ} (w : List (Site d)) (hw : SimplePath w) :
    (∀ i : ℕ, i + 1 < w.length →
      thirdBack (preceding false w i) = none ∨ thirdBack (preceding false w (i + 1)) = none) ∧
    w.length ≤ 2 * (Finset.univ.filter (fun i : Fin w.length => thirdBack (preceding false w i) = none)).card := by
  let isGood (i : Fin w.length) := thirdBack (preceding false w i) = none
  let good := Finset.univ.filter isGood
  let bad := Finset.univ.filter fun i => ¬isGood i
  have hcards : good.card + bad.card = w.length := by
    simpa [good, bad] using Finset.card_filter_add_card_filter_not isGood (s := Finset.univ)
  have hnonzero (i : Fin w.length) (hi : i ∈ bad) : i.val ≠ 0 := by
    intro he
    have hb := (Finset.mem_filter.mp hi).2
    exact hb (by simp [isGood, he, preceding, thirdBack])
  let predecessor (i : Fin w.length) : Fin w.length := ⟨i.val - 1, by omega⟩
  have hinj : bad.card ≤ good.card := by
    apply Finset.card_le_card_of_injOn predecessor
    · intro i hi
      have h := thirdBack_absent_adjacent hw (i.val - 1) (by have := hnonzero i hi; omega)
      rw [show i.val - 1 + 1 = i.val by have := hnonzero i hi; omega] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.resolve_right (Finset.mem_filter.mp hi).2⟩
    · intro i hi j hj heq
      have he := congrArg Fin.val heq
      change i.val - 1 = j.val - 1 at he
      have := hnonzero i hi
      have := hnonzero j hj
      exact Fin.ext (by omega)
  exact ⟨thirdBack_absent_adjacent hw, by change w.length ≤ 2 * good.card; omega⟩

section InsertionComparison

open scoped ENNReal

private def insertionFactor (w : List (Site dd)) (i : Fin w.length) : ℝ :=
  if thirdBack (preceding false w i) = none then L₂ else L₁

private abbrev SquareLists (A : Site dd) (B : Option (Site dd)) (u : Site dd) :=
  {qs : List (Square dd) // AllowedSquares A B u qs}

private abbrev SiteSquareLists (initial : Site dd) (w : List (Site dd)) (i : Fin w.length) :=
  {qs : List (Square dd) //
    let history := preceding false w i
    AllowedSquares (-history.headD (-initial)) (thirdBack history) (w.get i) qs}

private theorem history_directions {d : Nat} {initial : Site d} (hI : UnitStep initial)
    {history : List (Site d)} (hnn : NearestNeighbour history)
    (hc : history.IsChain (fun a b => a ≠ -b)) :
    UnitStep (-history.headD (-initial)) ∧
    ∀ b, thirdBack history = some b → UnitStep b ∧ Perpendicular (-history.headD (-initial)) b := by
  rcases history with _ | ⟨a, tail⟩
  · simp [thirdBack, hI]
  · refine ⟨unitStep_neg (hnn a (by simp)), fun y hy => ?_⟩
    rcases tail with _ | ⟨b, _ | ⟨c, tail⟩⟩
    · simp [thirdBack] at hy
    · simp [thirdBack] at hy
    · have htriple : UnitStep (a + b + c) := thirdBack_unit (hy.trans_ne (by simp))
      have ha := hnn a (by simp)
      have hb := hnn b (by simp)
      have hrev : c = -a := (unit_triple_iff ha hb (hnn c (by simp)) hc.rel hc.tail.rel).mp htriple
      have hne : a ≠ b := fun he => hc.tail.rel (by simp [hrev, he])
      have hp := ((unit_axis_cases ha hb).resolve_left hne).resolve_left hc.rel
      have hback : -(a + (b + c)) = -b := by rw [hrev]; abel
      have hby : -b = y := by
        simpa only [thirdBack, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
          hback, unitStep_neg hb, and_true, List.length_cons, show 3 ≤ tail.length + 1 + 1 + 1 by omega,
          ite_true, Option.some.injEq] using hy
      rw [← hby]
      exact ⟨unitStep_neg hb, by simpa [Perpendicular] using hp⟩

private theorem preceding_directions {initial : Site dd} (hI : UnitStep initial) {w : List (Site dd)}
    (hw : SimplePath w) (i : Fin w.length) :
    let history := preceding false w i
    let A := -history.headD (-initial)
    UnitStep A ∧ ∀ b, thirdBack history = some b → UnitStep b ∧ Perpendicular A b := by
  let history := preceding false w i
  have hnn : NearestNeighbour history := fun a ha =>
    hw.1 a (List.mem_of_mem_take (List.mem_reverse.mp ha))
  have hc : history.IsChain (fun a b => a ≠ -b) := by
    change ((w.take i).reverse).IsChain _
    rw [List.isChain_reverse]
    exact ((avoidsReturn_two_iff.mp (hw.avoidsReturn (n := 2) (by decide))).take _).imp
      (fun _ _ h he => h (by simpa using congrArg Neg.neg he.symm))
  exact history_directions hI hnn hc

private def qWeight : ℝ≥0∞ := ENNReal.ofReal (1 / 19 : ℝ)

private theorem square_lists_tsum (A : Site dd) (B : Option (Site dd)) (u : Site dd)
    (hs : Summable (insertionTerm A B u)) :
    (∑' qs : SquareLists A B u, qWeight ^ (4 * qs.1.length)) =
      ENNReal.ofReal (∑' n, insertionTerm A B u n) := by
  let e : SquareLists A B u ≃ Σ n : ℕ, {qs // qs ∈ allowedRuns A B u n} :=
    { toFun := fun qs => ⟨qs.1.length, qs.1, mem_allowedRuns.mpr ⟨rfl, qs.2⟩⟩
      invFun := fun v => ⟨v.2.1, (mem_allowedRuns.mp v.2.2).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨n, qs, hq⟩
        have h := (mem_allowedRuns.mp hq).1
        subst n
        rfl }
  let f (v : Σ n : ℕ, {qs // qs ∈ allowedRuns A B u n}) := qWeight ^ (4 * v.1)
  change (∑' qs, f (e qs)) = _
  rw [e.tsum_eq f, ENNReal.tsum_sigma' f,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by rw [insertionTerm_card]; positivity) hs]
  apply tsum_congr
  intro n
  rw [insertionTerm_card, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 19)]
  simp [f, qWeight, tsum_fintype]

private theorem insertionFactor_le (initial : Site dd) (hI : UnitStep initial) (w : List (Site dd))
    (hw : SimplePath w) (i : Fin w.length) :
    ENNReal.ofReal (insertionFactor w i) ≤ ∑' qs : SiteSquareLists initial w i, qWeight ^ (4 * qs.1.length) := by
  let A := -(preceding false w i).headD (-initial)
  let B := thirdBack (preceding false w i)
  let u := w.get i
  have hu : UnitStep u := hw.1 u (List.get_mem _ _)
  have hdirs := preceding_directions hI hw i
  have hseries := ((square_choice_bounds_proved A u hdirs.1 hu).2 B hdirs.2).2
  change _ ≤ ∑' qs : SquareLists A B u, qWeight ^ (4 * qs.1.length)
  rw [square_lists_tsum A B u hseries.1]
  apply ENNReal.ofReal_le_ofReal
  have hval : insertionFactor w i = 1 + (↑(if B.isSome then 290 else 306 : ℕ) : ℝ) /
      (branching dd ^ 4 - 342) := by
    change (if B = none then L₂ else L₁) = _
    cases B <;> norm_num [L₁, L₂, branching]
  rw [hval]
  exact hseries.2

private theorem tsum_fin_product {n : ℕ} {S : Fin n → Type} (f : ∀ i, S i → ℝ≥0∞) :
    (∑' v : ∀ i, S i, ∏ i, f i (v i)) = ∏ i, ∑' s : S i, f i s := by
  induction n with
  | zero =>
    let (i : Fin 0) : Fintype (S i) := i.elim0
    simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv S).tsum_eq (fun v => ∏ i, f i (v i)), ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

private theorem insertion_product (w : List (Site dd)) (hw : SimplePath w) :
    (19 * pTwo) ^ w.length ≤ ∏ i : Fin w.length, insertionFactor w i := by
  let good := Finset.univ.filter (fun i : Fin w.length => thirdBack (preceding false w i) = none)
  let bad := Finset.univ.filter (fun i : Fin w.length => thirdBack (preceding false w i) ≠ none)
  have hcount : good.card + bad.card = w.length := by
    simpa [good, bad] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i : Fin w.length => thirdBack (preceding false w i) = none)
  have hhalf : bad.card ≤ good.card := by have := (improved_factor_sites_proved w hw).2; change w.length ≤ 2 * good.card at this; omega
  have hprod : (∏ i : Fin w.length, insertionFactor w i) = L₂ ^ good.card * L₁ ^ bad.card := by
    simp [insertionFactor, Finset.prod_ite, good, bad]
  have hA : 0 ≤ 19 * pTwo := by norm_num [pTwo]
  have hB : (19 * pTwo)^2 ≤ L₁ * L₂ := by norm_num [pTwo, L₁, L₂]
  have hC : 19 * pTwo ≤ L₂ := by norm_num [pTwo, L₂]
  rw [hprod]
  calc
    _ = (19 * pTwo)^(2 * bad.card + (good.card - bad.card)) := congrArg (fun n => (19 * pTwo)^n) (by omega)
    _ = ((19 * pTwo)^2)^bad.card * (19 * pTwo)^(good.card - bad.card) := by rw [pow_add, pow_mul]
    _ ≤ (L₁ * L₂)^bad.card * L₂^(good.card - bad.card) :=
      mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hB _) (pow_le_pow_left₀ hA hC _) (pow_nonneg hA _)
        (pow_nonneg (by norm_num [L₁, L₂]) _)
    _ = _ := by
      rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hhalf]
      ring

private abbrev NBEndingIndex (x : Site dd) := Σ n : ℕ, {w // w ∈ nbEnding n x}

private def decoratedPath {x : Site dd} {initial : Site dd} (hI : UnitStep initial)
    (z : Σ w : SimpleEnding x, (i : Fin w.1.length) → SiteSquareLists initial w.1 i) : NBEndingIndex x := by
  let data : Decoration dd := ⟨z.1.1, fun i => (z.2 i).1⟩
  have had : AllowedDecoration initial false data := ⟨z.1.2.1, fun i => (z.2 i).2⟩
  have h := ((decoder_correct initial hI false).1 data had)
  exact ⟨(decorate data).length, decorate data, mem_nbEnding.mpr ⟨rfl, h.2.1.trans z.1.2.2, h.2.2.2⟩⟩

private theorem decoratedPath_injective {x : Site dd} {initial : Site dd} (hI : UnitStep initial) :
    Function.Injective (decoratedPath (x := x) hI) := by
  rintro ⟨w, a⟩ ⟨v, b⟩ he
  have heq : decorate (⟨w.1, fun i => (a i).1⟩ : Decoration dd) = decorate ⟨v.1, fun i => (b i).1⟩ :=
    congrArg (fun z : NBEndingIndex x => z.2.1) he
  have ha : AllowedDecoration initial false ⟨w.1, fun i => (a i).1⟩ := ⟨w.2.1, fun i => (a i).2⟩
  have hb : AllowedDecoration initial false ⟨v.1, fun i => (b i).1⟩ := ⟨v.2.1, fun i => (b i).2⟩
  have hd := (decoder_correct initial hI false).2 ha hb heq
  have hw : w = v := Subtype.ext (congrArg Sigma.fst hd)
  subst v
  congr
  funext i
  exact Subtype.ext (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hd).2) i)

private theorem decoration_mass {x : Site dd} {initial : Site dd} (hI : UnitStep initial) (w : SimpleEnding x) :
    (ENNReal.ofReal pTwo)^w.1.length ≤
      ∑' v : (i : Fin w.1.length) → SiteSquareLists initial w.1 i,
        qWeight ^ (decoratedPath hI ⟨w, v⟩).1 := by
  have hlen (v : (i : Fin w.1.length) → SiteSquareLists initial w.1 i) :
      (decoratedPath hI ⟨w, v⟩).1 = w.1.length + 4 * (∑ i, (v i).1.length) :=
    ((decoder_correct initial hI false).1 ⟨w.1, fun i => (v i).1⟩ ⟨w.2.1, fun i => (v i).2⟩).2.2.1
  have he (v : (i : Fin w.1.length) → SiteSquareLists initial w.1 i) :
      qWeight ^ (decoratedPath hI ⟨w, v⟩).1 = qWeight ^ w.1.length * ∏ i, qWeight ^ (4 * (v i).1.length) := by
    rw [hlen, pow_add, Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, tsum_fin_product
    (fun (i : Fin w.1.length) (qs : SiteSquareLists initial w.1 i) => qWeight ^ (4 * qs.1.length))]
  have hp : ENNReal.ofReal pTwo = qWeight * ENNReal.ofReal (19 * pTwo) := by
    rw [qWeight, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 19)]
    congr 1
    ring
  rw [hp, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  calc
    _ ≤ ENNReal.ofReal (∏ i : Fin w.1.length, insertionFactor w.1 i) := by
      rw [← ENNReal.ofReal_pow (by norm_num [pTwo] : (0 : ℝ) ≤ 19 * pTwo)]
      exact ENNReal.ofReal_le_ofReal (insertion_product w.1 w.2.1)
    _ = ∏ i : Fin w.1.length, ENNReal.ofReal (insertionFactor w.1 i) := by
      refine ENNReal.ofReal_prod_of_nonneg fun i _ => ?_
      unfold insertionFactor
      split <;> norm_num [L₁, L₂]
    _ ≤ _ := Finset.prod_le_prod' fun i _ => insertionFactor_le initial hI w.1 w.2.1 i

private theorem pTwo_walk_comparison (x : Site dd) : tau pTwo x ≤ (1 - 1 / 19) * G x := by
  let initial : Site dd := Pi.single 0 1
  have hI : UnitStep initial := unitStep_iff_signed.mpr ⟨0, 1, Or.inl rfl, rfl⟩
  let P : unitInterval := ⟨pTwo, by norm_num [pTwo]⟩
  have hm := measure_le_simple_walk_series P x
  have hbound : spreadLaw dd 1 {ω | x ∈ spreadCluster ω pTwo 0} ≤ ∑' j : NBEndingIndex x, qWeight ^ j.1 :=
    hm.trans (calc
      _ ≤ ∑' w : SimpleEnding x, ∑' v : (i : Fin w.1.length) → SiteSquareLists initial w.1 i,
          qWeight ^ (decoratedPath hI ⟨w, v⟩).1 := ENNReal.tsum_le_tsum (decoration_mass hI)
      _ = ∑' j : Σ w : SimpleEnding x, (i : Fin w.1.length) → SiteSquareLists initial w.1 i,
          qWeight ^ (decoratedPath hI j).1 := (ENNReal.tsum_sigma' (fun j :
            Σ w : SimpleEnding x, (i : Fin w.1.length) → SiteSquareLists initial w.1 i =>
              qWeight ^ (decoratedPath hI j).1)).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (decoratedPath_injective hI) (fun j => qWeight ^ j.1))
  have hsum : (∑' j : NBEndingIndex x, qWeight ^ j.1) = ENNReal.ofReal (nbSeries 0 (1 / 19) x) := by
    simp only [nbSeries, Nat.add_zero]
    rw [ENNReal.tsum_sigma' (fun j : NBEndingIndex x => qWeight ^ j.1),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (q_nb_summable x)]
    apply tsum_congr
    intro n
    rw [nbCount_eq_card, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 19)]
    simp [tsum_fintype, qWeight]
  rw [hsum, q_nb_sum] at hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (tsum_nonneg fun n => (Jpow_bounds n x).1)))

end InsertionComparison

/-- The number of oriented rooted simple polygons of length `n`. -/
def polygonCount (d n : ℕ) : ℕ :=
  {w : List (Site d) | w.length = n ∧ SimplePolygon w}.ncard

/-- The number of nonempty oriented rooted cyclically nonbacktracking closed walks. -/
def cyclicCount (d n : ℕ) : ℕ :=
  {w : List (Site d) | w.length = n ∧ 0 < n ∧ w.sum = 0 ∧ CyclicallyNonbacktracking w}.ncard

/-- The rejection charge per oriented polygon of length `n`. -/
def polygonWeight (p : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2 - p * ((n : ℝ) / 2 - 1)

/-- The term of degree `n` in the polygon budget `B(p)` of [8]. -/
def polygonTerm (d : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  polygonWeight p n * polygonCount d n * p ^ n

/-- The per-ancestor rejection budget. There are no simple polygons of length below four. -/
def polygonBudget (d : ℕ) (p : ℝ) : ℝ := ∑' n, polygonTerm d p n

/-- The susceptibility bound from the rejection budget, also with any upper estimate `B₀`. -/
def RejectionBound {d : ℕ} (twoPoint : ℝ → Site d → ℝ) (susceptibility : ℝ → ℝ) : Prop :=
  let D : ℝ := 2 * (d : ℝ)
  let s := branching d
  ∀ p ∈ Icc (0 : ℝ) 1, Summable (twoPoint p) → Summable (polygonTerm d p) →
    ∀ B₀ : ℝ, polygonBudget d p ≤ B₀ →
      let c₀ := (D - 2) * B₀ / D - (s * p - 1)
      D * p - B₀ ≤ c₀ * (susceptibility p - 1) ∧
      (0 < D * p - B₀ → 0 < c₀ → 1 + (D * p - B₀) / c₀ ≤ susceptibility p)

/-- The upper estimate for the polygon budget using cyclic walks and the four short lengths. -/
def PolygonSeriesBound (d : ℕ) (p B₀ : ℝ) : Prop :=
  let q := (branching d)⁻¹
  let cyclicTerm := fun n => polygonWeight p n * cyclicCount d n * q ^ n
  Summable (polygonTerm d p) ∧ Summable cyclicTerm ∧
  polygonBudget d p ≤ (∑' n, cyclicTerm n) +
    ∑ n ∈ ({4, 6, 8, 10} : Finset ℕ), (polygonTerm d p n - cyclicTerm n) ∧
  polygonBudget d p < B₀

/-- The ordinary nearest-neighbour percolation kernel in dimension nine. -/
def tauNine (p : ℝ) (x : Site 9) : ℝ :=
  (spreadLaw 9 1).real {ω | x ∈ spreadCluster ω p (0 : Site 9)}

/-- The susceptibility in dimension nine. -/
def chiNine (p : ℝ) : ℝ := ∑' x : Site 9, tauNine p x

/-- The percolation threshold in dimension nine. -/
def pcNine : ℝ := (spreadPc 9 1 : ℝ)

/-- The simple-random-walk convolution powers in dimension nine. -/
def walkPowerNine : ℕ → Site 9 → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => WP2.latticeConv (walkPowerNine n) (fun x => if UnitStep x then 1 / 18 else 0)

/-- The simple-random-walk Green function in dimension nine. -/
def greenNine (x : Site 9) : ℝ := ∑' n, walkPowerNine n x

section BreadthFirstSearch

open MSF.Highdim (SpreadBond SpreadWgt spreadGraph spreadOpened spreadWeight)
open Exploration Exploration.Search
open scoped ENNReal
open private measurable_reachable measurable_spreadOpened from MSF.Highdim.ProofForestLower

variable {d : ℕ}

/-- A tree coin is indexed by the nonempty nonbacktracking walk that it enters. We store the
steps in reverse order, so passage to the parent deletes the head. -/
abbrev Attempt (d : ℕ) := {w : List (Site d) // w ≠ [] ∧ Nonbacktracking w}

private theorem nb_cons_iff {a : Site d} {w : List (Site d)} :
    Nonbacktracking (a :: w) ↔ Nonbacktracking w ∧ a ∈ prependDirections w := by
  simp only [Nonbacktracking, nearest_cons, avoidsReturn_two_iff, List.isChain_cons, mem_prependDirections]
  tauto

private theorem nb_tail {w : List (Site d)} (h : Nonbacktracking w) : Nonbacktracking w.tail := by
  cases w with
  | nil => exact h
  | cons a w => exact (nb_cons_iff.mp h).1

private theorem nb_nil : Nonbacktracking ([] : List (Site d)) := by
  simp [Nonbacktracking, NearestNeighbour, AvoidsReturn]

private def vertexWord : Option (Attempt d) → List (Site d) := fun a => a.elim [] Subtype.val

private theorem vertexWord_injective : Function.Injective (vertexWord (d := d)) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (‹Attempt d›.2.1 h.symm).elim
  · exact (‹Attempt d›.2.1 h).elim
  · exact congrArg some (Subtype.ext h)

private theorem vertexWord_nb (v : Option (Attempt d)) : Nonbacktracking (vertexWord v) := by
  cases v with
  | none => exact nb_nil
  | some a => exact a.2.2

private def wordVertex (w : List (Site d)) (h : Nonbacktracking w) : Option (Attempt d) :=
  if hn : w = [] then none else some ⟨w, hn, h⟩

private theorem vertexWord_wordVertex (w : List (Site d)) (h : Nonbacktracking w) :
    vertexWord (wordVertex w h) = w := by
  unfold wordVertex
  split <;> simp_all [vertexWord]

private def walkParent (a : Attempt d) : Option (Attempt d) := wordVertex a.val.tail (nb_tail a.2.2)

private theorem walkParent_word (a : Attempt d) : vertexWord (walkParent a) = a.val.tail :=
  vertexWord_wordVertex ..

private theorem walkParent_cons {e : Site d} {w : List (Site d)} (h : Nonbacktracking (e :: w)) :
    vertexWord (walkParent ⟨e :: w, by simp, h⟩) = w := walkParent_word _

private theorem adj_iff_unit_sub {x y : Site d} : spreadAdj 1 x y ↔ UnitStep (y - x) := by
  simp only [UnitStep, spreadAdj, Pi.zero_apply, Pi.sub_apply, zero_sub, neg_sub]

private theorem walk_bond_adjacent (a : Attempt d) :
    spreadAdj 1 (vertexWord (walkParent a)).sum a.val.sum := by
  rw [walkParent_word, adj_iff_unit_sub]
  rcases List.exists_cons_of_ne_nil a.2.1 with ⟨e, w, hw⟩
  have he := a.2.2.1 e (hw.symm ▸ List.mem_cons_self)
  simpa [hw] using he

/-- The rooted tree of finite nonbacktracking walks, projected to their endpoints. -/
def walkSearch (d : ℕ) : Search (spreadGraph d 1) (Attempt d) where
  root := 0
  endpoint a := a.val.sum
  parent := walkParent
  adjacent a := by
    have h : (walkParent a).elim 0 (fun b => b.val.sum) = (vertexWord (walkParent a)).sum := by
      cases walkParent a <;> rfl
    change spreadAdj 1 ((walkParent a).elim 0 (fun b => b.val.sum)) a.val.sum
    rw [h]
    exact walk_bond_adjacent a
  child_unique a b hp he := by
    have ht := congrArg vertexWord hp
    change vertexWord (walkParent a) = vertexWord (walkParent b) at ht
    simp only [walkParent_word] at ht
    rcases List.exists_cons_of_ne_nil a.2.1 with ⟨e, w, hw⟩
    rcases List.exists_cons_of_ne_nil b.2.1 with ⟨f, v, hv⟩
    have htt : w = v := by simpa [hw, hv] using ht
    have hs : e + w.sum = f + w.sum := by simpa [hw, hv, ← htt] using he
    exact Subtype.ext (by rw [hw, hv, ← htt, add_right_cancel hs])

private theorem walk_site (v : Option (Attempt d)) : (walkSearch d).site v = (vertexWord v).sum := by
  cases v <;> rfl

private def walkLevel (d : ℕ) : ℕ → List (List (Site d))
  | 0 => [[]]
  | n + 1 => (walkLevel d n).flatMap fun w => (prependDirections w).toList.map (· :: w)

private theorem mem_walkLevel {w : List (Site d)} (n : ℕ) :
    w ∈ walkLevel d n ↔ w.length = n ∧ Nonbacktracking w := by
  induction n generalizing w with
  | zero => cases w <;> simp [walkLevel, nb_nil]
  | succ n ih =>
    cases w with
    | nil => simp [walkLevel]
    | cons a w =>
      simp [walkLevel, List.mem_flatMap, List.mem_map, ih, nb_cons_iff, and_left_comm, and_comm, and_assoc]

private theorem nodup_walkLevel (d n : ℕ) : (walkLevel d n).Nodup := by
  induction n with
  | zero => simp [walkLevel]
  | succ n ih =>
    rw [walkLevel, List.nodup_flatMap]
    refine ⟨fun w _ => (Finset.nodup_toList _).map (fun _ _ h => (List.cons.inj h).1), ih.imp ?_⟩
    intro w v hwv
    apply List.disjoint_left.mpr
    intro word hw hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hw
    obtain ⟨b, -, hb⟩ := List.mem_map.mp hv
    exact hwv (List.cons.inj hb).2.symm

private def walkLevelAttempt (d n : ℕ) : {w // w ∈ walkLevel d (n + 1)} → Attempt d :=
  fun w => ⟨w.val, List.ne_nil_of_length_pos (by rw [(mem_walkLevel _).mp w.2 |>.1]; omega),
    (mem_walkLevel _).mp w.2 |>.2⟩

/-- The tests are ordered by depth, then by the parent's order and a fixed direction order. -/
def walkSchedule (d : ℕ) : Schedule (Attempt d) where
  depth a := a.val.length - 1
  level n := (walkLevel d (n + 1)).attach.map (walkLevelAttempt d n)
  mem_level a n := by
    have hpos := List.length_pos_of_ne_nil a.2.1
    constructor
    · intro h
      obtain ⟨w, -, hw⟩ := List.mem_map.mp h
      have he : w.val = a.val := congrArg Subtype.val hw
      have hlen : a.val.length = n + 1 := he ▸ ((mem_walkLevel (n + 1)).mp w.2).1
      omega
    · intro h
      let w : {w // w ∈ walkLevel d (n + 1)} :=
        ⟨a.val, (mem_walkLevel _).mpr ⟨by omega, a.2.2⟩⟩
      exact List.mem_map.mpr ⟨w, List.mem_attach _ _, Subtype.ext rfl⟩
  nodup_level n := (List.Nodup.attach (nodup_walkLevel d (n + 1))).map
    (fun _ _ h => Subtype.ext (congrArg (fun a : Attempt d => a.val) h))

private theorem walkParent_depth_lt {a b : Attempt d} (h : (walkSearch d).parent a = some b) :
    (walkSchedule d).depth b < (walkSchedule d).depth a := by
  have hlen : b.val.length = a.val.length - 1 := by
    have hw := walkParent_word a
    change walkParent a = some b at h
    rw [h] at hw
    simpa [vertexWord] using congrArg List.length hw
  have := List.length_pos_of_ne_nil b.2.1
  change b.val.length - 1 < a.val.length - 1
  omega

private abbrev treeRead (p : unitInterval) (ω : Attempt d → unitInterval) := fun a => test p (ω a)

/-- A nonroot walk is accepted when its parent is present and an open coin discovers its site. -/
def coinAccepted (p : unitInterval) (ω : Attempt d → unitInterval) (a : Attempt d) : Prop :=
  (walkSearch d).Accepted (walkSchedule d) treeKey (treeRead p ω) a

/-- A coin is a rejection if the parent is present and the site already has a copy. -/
def coinRejected (p : unitInterval) (ω : Attempt d → unitInterval) (a : Attempt d) : Prop :=
  let S := walkSearch d
  let earlier := S.earlier (walkSchedule d) treeKey (treeRead p ω) a
  Present earlier (S.parent a) ∧ S.Discovered earlier (S.endpoint a) ∧ treeRead p ω a = true

/-- The sites reached in the breadth-first run on tree coins. -/
def coinReached (p : unitInterval) (ω : Attempt d → unitInterval) (x : Site d) : Prop :=
  (walkSearch d).Reached (walkSchedule d) treeKey (treeRead p ω) x

private abbrev LatticeLabels (d : ℕ) := (Attempt d ⊕ SpreadBond d 1) → unitInterval

private abbrev latticeWeights (η : LatticeLabels d) : SpreadWgt d 1 := fun e => η (.inr e)

private abbrev latticeRead (p : unitInterval) (η : LatticeLabels d) := fun e => test p (η e)

private theorem lattice_coin_open (p : unitInterval) (η : LatticeLabels d) (a : Attempt d) :
    latticeRead p η (.inr ((walkSearch d).bond a)) = true ↔
      spreadOpened (latticeWeights η) (p : ℝ) ((walkSearch d).site ((walkSearch d).parent a))
        ((walkSearch d).endpoint a) := by
  let S := walkSearch d
  have h : spreadAdj 1 (S.site (S.parent a)) (S.endpoint a) := S.adjacent a
  change test p (η (Sum.inr (S.bond a))) = true ↔
    spreadOpened (latticeWeights η) (p : ℝ) (S.site (S.parent a)) (S.endpoint a)
  rw [spreadOpened, and_iff_right h, spreadWeight, dite_eq_left h, test, decide_eq_true_eq]
  rfl

private theorem lattice_sound (p : unitInterval) (η : LatticeLabels d) (a : Attempt d)
    (ha : (walkSearch d).Accepted (walkSchedule d) (walkSearch d).latticeKey (latticeRead p η) a) :
    a.val.sum ∈ spreadCluster (latticeWeights η) (p : ℝ) (0 : Site d) := by
  let S := walkSearch d
  let Q := walkSchedule d
  generalize hn : Q.depth a = n
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    have htest := (S.accepted_iff Q S.latticeKey (latticeRead p η) a).mp ha
    have ho := htest.2
    rw [Search.latticeKey, ite_eq_left htest.1] at ho
    have hsrc : S.site (S.parent a) ∈ spreadCluster (latticeWeights η) (p : ℝ) (0 : Site d) := by
      have hp := S.retained_parent Q S.latticeKey (latticeRead p η) ha
      cases hpa : S.parent a with
      | none => exact Relation.ReflTransGen.refl
      | some b =>
        have hlt : Q.depth b < n := hn ▸ walkParent_depth_lt hpa
        exact ih (Q.depth b) hlt b (hp b hpa) rfl
    exact hsrc.tail ((lattice_coin_open p η a).mp ho)

private theorem lattice_reached_iff (p : unitInterval) (η : LatticeLabels d) (x : Site d) :
    (walkSearch d).Reached (walkSchedule d) (walkSearch d).latticeKey (latticeRead p η) x ↔
      x ∈ spreadCluster (latticeWeights η) (p : ℝ) (0 : Site d) := by
  let S := walkSearch d
  let Q := walkSchedule d
  let read := latticeRead p η
  constructor
  · rintro ⟨a, ha, rfl⟩
    cases a with
    | none => exact Relation.ReflTransGen.refl
    | some a => exact lattice_sound p η a (ha a rfl)
  · intro hx
    induction hx with
    | refl => exact S.reached_root Q S.latticeKey read
    | @tail x y _ hop ih =>
      obtain ⟨v, hv, hvx⟩ := ih
      let e := y - x
      have he := adj_iff_unit_sub.mp hop.1
      by_cases hback : ∃ f ∈ (vertexWord v).head?, e = -f
      · cases v with
        | none => simp [vertexWord] at hback
        | some a =>
          rcases List.exists_cons_of_ne_nil a.2.1 with ⟨f, w, hw⟩
          have he' : e = -f := by simpa [vertexWord, hw] using hback
          refine ⟨S.parent a, S.retained_parent Q S.latticeKey read (hv a rfl), ?_⟩
          have hv' : f + w.sum = x := by simpa [S, walk_site, vertexWord, hw] using hvx
          change S.site (walkParent a) = y
          rw [walk_site, walkParent_word, hw, List.tail_cons]
          dsimp only [e] at he'
          calc
            w.sum = -f + x := by rw [← hv']; abel
            _ = y := (sub_eq_iff_eq_add.mp he').symm
      · have hall : ∀ f ∈ (vertexWord v).head?, e ≠ -f := fun f hf h => hback ⟨f, hf, h⟩
        let a : Attempt d := ⟨e :: vertexWord v, by simp,
          nb_cons_iff.mpr ⟨vertexWord_nb v, mem_prependDirections.mpr ⟨he, hall⟩⟩⟩
        have hpa : S.parent a = v := vertexWord_injective (walkParent_cons a.2.2)
        have hsa : S.endpoint a = y := by
          change e + (vertexWord v).sum = y
          rw [← walk_site, hvx]
          exact sub_add_cancel y x
        let t := S.earlier Q S.latticeKey read a
        have hp : Present t (S.parent a) := S.earlier_present_of_retained Q S.latticeKey read
          (hpa ▸ hv) (fun _ => walkParent_depth_lt)
        by_cases hy : S.Discovered t y
        · obtain ⟨b, hb, rfl⟩ := hy
          exact ⟨b, fun c hc => (S.mem_earlier Q S.latticeKey read (hb c hc)).2, rfl⟩
        · have hn : S.New t a := ⟨hp, by rwa [hsa]⟩
          have hlo := (lattice_coin_open p η a).mpr (by rwa [hpa, hsa, hvx])
          have ha : S.Accepted Q S.latticeKey read a := (S.accepted_iff Q S.latticeKey read a).mpr
            ⟨hn, by
              change read (S.latticeKey t a) = true
              rwa [Search.latticeKey, ite_eq_left hn]⟩
          exact ⟨some a, fun b hb => (Option.some.inj hb) ▸ ha, hsa⟩

private theorem finite_level {V : Type*} (F : Finset V) {P : ℕ → V → Prop}
    (hm : ∀ {m n}, m ≤ n → ∀ x, P m x → P n x) :
    (∀ x ∈ F, ∃ n, P n x) ↔ ∃ n, ∀ x ∈ F, P n x := by
  refine ⟨?_, fun ⟨n, hn⟩ x hx => ⟨n, hn x hx⟩⟩
  induction F using Finset.induction_on with
  | empty => exact fun _ => ⟨0, by simp⟩
  | @insert a F han ih =>
    simp only [Finset.forall_mem_insert]
    rintro ⟨⟨m, hm'⟩, hF⟩
    obtain ⟨n, hn⟩ := ih hF
    exact ⟨max m n, hm (le_max_left _ _) a hm', fun x hx => hm (le_max_right _ _) x (hn x hx)⟩

private theorem measurableSet_site_tests {Ω V : Type*} [MeasurableSpace Ω]
    (F : Finset V) (E : V → Set Ω) (h : ∀ x ∈ F, MeasurableSet (E x)) :
    MeasurableSet {ω | ∀ x ∈ F, ω ∈ E x} := by
  rw [show {ω | ∀ x ∈ F, ω ∈ E x} = ⋂ x ∈ F, E x by ext ω; simp]
  exact F.measurableSet_biInter h

private theorem measurableSet_cluster_site (p : unitInterval) (x : Site d) :
    MeasurableSet {ω : SpreadWgt d 1 | x ∈ spreadCluster ω (p : ℝ) (0 : Site d)} :=
  measurableSet_setOfPred.mpr (measurable_reachable (measurable_spreadOpened (R := 1) (p : ℝ)) 0 x)

private theorem coin_reached_all_measure (p : unitInterval) (F : Finset (Site d)) :
    labelLaw (Attempt d) {ω | ∀ x ∈ F, coinReached p ω x} =
      spreadLaw d 1 {ω | ∀ x ∈ F, x ∈ spreadCluster ω (p : ℝ) 0} := by
  let S := walkSearch d
  let Q := walkSchedule d
  have hreach {κ : Type} (key : Finset (Attempt d) → Attempt d → κ) (read : κ → Bool) :
      (∀ x ∈ F, S.Reached Q key read x) ↔ ∃ n, ∀ x ∈ F, S.Discovered (S.explored Q key read n) x := by
    simp only [S.reached_iff]
    exact finite_level F (fun hmn _ hx => S.discovered_mono (S.explored_mono Q key read hmn) hx)
  have hmono {κ : Type} (key : Finset (Attempt d) → Attempt d → κ) :
      Monotone (fun n => {ω : κ → unitInterval | ∀ x ∈ F, S.Discovered
        (S.explored Q key (fun i => test p (ω i)) n) x}) :=
    fun _ _ hmn _ h x hx => S.discovered_mono (S.explored_mono Q key _ hmn) (h x hx)
  have hfinite n := S.finite_search_law p (Q.nodup_prefix n)
    (fun bs => ∀ x ∈ F, S.Discovered (replay S.advance ∅ (Q.through n) bs) x)
  have hc : labelLaw (Attempt d) {ω | ∀ x ∈ F, coinReached p ω x} =
      labelLaw (Attempt d ⊕ SpreadBond d 1) {η | ∀ x ∈ F, S.Reached Q S.latticeKey (latticeRead p η) x} := by
    change labelLaw (Attempt d) {ω | ∀ x ∈ F, S.Reached Q treeKey (treeRead p ω) x} = _
    simp_rw [hreach, Set.ofPred_exists, (hmono _).measure_iUnion]
    exact congrArg iSup (funext hfinite)
  let project : LatticeLabels d → SpreadWgt d 1 := latticeWeights
  have hmap : (labelLaw (Attempt d ⊕ SpreadBond d 1)).map project = spreadLaw d 1 :=
    labelLaw_map ⟨Sum.inr, Sum.inr_injective⟩
  have hm : Measurable project := Measurable.of_eval fun e =>
    measurable_pi_apply (X := fun _ : Attempt d ⊕ SpreadBond d 1 => unitInterval) (Sum.inr e)
  let E := {ω : SpreadWgt d 1 | ∀ x ∈ F, x ∈ spreadCluster ω (p : ℝ) 0}
  have hpre : project ⁻¹' E = {η | ∀ x ∈ F, S.Reached Q S.latticeKey (latticeRead p η) x} := by
    ext η
    exact ⟨fun h x hx => (lattice_reached_iff p η x).mpr (h x hx),
      fun h x hx => (lattice_reached_iff p η x).mp (h x hx)⟩
  have hE : MeasurableSet E := measurableSet_site_tests F _ fun x _ => measurableSet_cluster_site p x
  rw [hc, ← hpre, ← Measure.map_apply hm hE, hmap]

/-- [PROVED] Every finite presence and absence pattern of the projected accepted tree has the
law of the corresponding percolation cluster pattern. -/
theorem coin_reached_pattern_measure (p : unitInterval) (present absent : Finset (Site d)) :
    labelLaw (Attempt d) {ω | (∀ x ∈ present, coinReached p ω x) ∧ (∀ x ∈ absent, ¬ coinReached p ω x)} =
      spreadLaw d 1 {ω | (∀ x ∈ present, x ∈ spreadCluster ω (p : ℝ) 0) ∧
        (∀ x ∈ absent, x ∉ spreadCluster ω (p : ℝ) 0)} := by
  let μ := labelLaw (Attempt d)
  let ν := spreadLaw d 1
  let : IsProbabilityMeasure ν := by unfold ν spreadLaw; infer_instance
  let S := walkSearch d
  let Q := walkSchedule d
  have hmeas (x : Site d) : MeasurableSet {ω | coinReached p ω x} := by
    change MeasurableSet {ω | S.Reached Q treeKey (treeRead p ω) x}
    simp_rw [S.reached_iff, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => measurableSet_transcript_event S.advance treeKey p ∅ (Q.through n)
      (fun bs => S.Discovered (replay S.advance ∅ (Q.through n) bs) x)
  let pattern {Ω : Type} (reached : Ω → Site d → Prop) (A B : Finset (Site d)) : Set Ω :=
    {ω | (∀ x ∈ A, reached ω x) ∧ (∀ x ∈ B, ¬ reached ω x)}
  have hsplit {Ω : Type} (reached : Ω → Site d → Prop) (A B : Finset (Site d)) (b : Site d) :
      pattern reached A (insert b B) = pattern reached A B \ pattern reached (insert b A) B := by
    ext ω
    simp only [pattern, Set.mem_ofPred_eq, Set.mem_sdiff, Finset.forall_mem_insert]
    tauto
  have hsub {Ω : Type} (reached : Ω → Site d → Prop) (A B : Finset (Site d)) (b : Site d) :
      pattern reached (insert b A) B ⊆ pattern reached A B := fun ω h =>
    ⟨fun x hx => h.1 x (Finset.mem_insert_of_mem hx), h.2⟩
  have hpattern {Ω : Type} [MeasurableSpace Ω] (reached : Ω → Site d → Prop)
      (hR : ∀ x, MeasurableSet {ω | reached ω x}) (A B : Finset (Site d)) : MeasurableSet (pattern reached A B) := by
    exact (measurableSet_site_tests A _ fun x _ => hR x).inter
      (measurableSet_site_tests B (fun x => {ω | reached ω x}ᶜ) fun x _ => (hR x).compl)
  let cluster (ω : SpreadWgt d 1) (x : Site d) := x ∈ spreadCluster ω (p : ℝ) 0
  change μ (pattern (coinReached p) present absent) = ν (pattern cluster present absent)
  induction absent using Finset.induction_on generalizing present with
  | empty => simpa [pattern, μ, ν, cluster] using coin_reached_all_measure p present
  | @insert b B _ ih =>
    rw [hsplit, hsplit,
      measure_sdiff (hsub ..) (hpattern _ hmeas _ _).nullMeasurableSet (measure_ne_top μ _),
      measure_sdiff (hsub ..) (hpattern _ (measurableSet_cluster_site p) _ _).nullMeasurableSet (measure_ne_top ν _),
      ih, ih]

/-- [PROVED] The probability that the breadth-first exploration reaches a given site is its
ordinary percolation connection probability. -/
theorem coin_reached_measure (p : unitInterval) (x : Site d) :
    labelLaw (Attempt d) {ω | coinReached p ω x} =
      spreadLaw d 1 {ω | x ∈ spreadCluster ω (p : ℝ) 0} := by
  simpa using coin_reached_all_measure p {x}

/-- The retained copies, with `none` denoting the root. -/
def coinRetained (p : unitInterval) (ω : Attempt d → unitInterval) (v : Option (Attempt d)) : Prop :=
  (walkSearch d).Retained (walkSchedule d) treeKey (treeRead p ω) v

@[simp] private theorem coinRetained_none (p : unitInterval) (ω : Attempt d → unitInterval) :
    coinRetained p ω none := by simp [coinRetained, Retained]

@[simp] private theorem coinRetained_some (p : unitInterval) (ω : Attempt d → unitInterval) (a : Attempt d) :
    coinRetained p ω (some a) ↔ coinAccepted p ω a := by
  simp [coinRetained, Retained, coinAccepted]

/-- An open child attempt is a positive coin at a child of a retained copy. -/
def coinOpenAttempt (p : unitInterval) (ω : Attempt d → unitInterval) (a : Attempt d) : Prop :=
  coinRetained p ω ((walkSearch d).parent a) ∧ treeRead p ω a = true

private theorem coinOpenAttempt_partition (p : unitInterval) (a : Attempt d) :
    {ω | coinOpenAttempt p ω a} = {ω | coinAccepted p ω a} ∪ {ω | coinRejected p ω a} ∧
      Disjoint {ω | coinAccepted p ω a} {ω | coinRejected p ω a} := by
  let S := walkSearch d
  let Q := walkSchedule d
  have hpres (ω : Attempt d → unitInterval) :
      Present (S.earlier Q treeKey (treeRead p ω) a) (S.parent a) ↔ coinRetained p ω (S.parent a) :=
    ⟨fun h b hb => (S.mem_earlier Q treeKey _ (h b hb)).2,
      fun h => S.earlier_present_of_retained Q treeKey _ h (fun _ => walkParent_depth_lt)⟩
  have hacc (ω : Attempt d → unitInterval) := S.accepted_iff Q treeKey (treeRead p ω) a
  constructor
  · ext ω
    change (coinRetained p ω (S.parent a) ∧ treeRead p ω a = true) ↔
      S.Accepted Q treeKey (treeRead p ω) a ∨ coinRejected p ω a
    rw [← hpres ω, hacc ω]
    change (Present (S.earlier Q treeKey (treeRead p ω) a) (S.parent a) ∧ treeRead p ω a = true) ↔
      (S.New (S.earlier Q treeKey (treeRead p ω) a) a ∧ treeRead p ω a = true) ∨
        (Present (S.earlier Q treeKey (treeRead p ω) a) (S.parent a) ∧
          S.Discovered (S.earlier Q treeKey (treeRead p ω) a) (S.endpoint a) ∧ treeRead p ω a = true)
    unfold New
    tauto
  · refine Set.disjoint_left.mpr fun ω ha hr => ?_
    exact ((hacc ω).mp ha).1.2 hr.2.1

private theorem measurableSet_coinAccepted (p : unitInterval) (a : Attempt d) :
    MeasurableSet {ω | coinAccepted p ω a} := by
  let S := walkSearch d
  let tests := (walkSchedule d).through ((walkSchedule d).depth a + 1)
  exact measurableSet_transcript_event S.advance treeKey p ∅ tests (fun bs => a ∈ replay S.advance ∅ tests bs)

private theorem measurableSet_coinRetained (p : unitInterval) (a : Option (Attempt d)) :
    MeasurableSet {ω | coinRetained p ω a} := by
  cases a with
  | none => simp
  | some a => simpa only [coinRetained_some] using measurableSet_coinAccepted p a

private theorem retained_inter_cylinder (p : unitInterval) (v : Option (Attempt d))
    (rs : List (Attempt d × Bool)) (h : (rs.map Prod.fst).Nodup)
    (hdepth : ∀ a ∈ rs.map Prod.fst, ∀ b, v = some b → (walkSchedule d).depth b < (walkSchedule d).depth a) :
    labelLaw (Attempt d) ({ω | coinRetained p ω v} ∩ cylinder p rs) =
      labelLaw (Attempt d) {ω | coinRetained p ω v} * (rs.map (coinMass p ∘ Prod.snd)).prod := by
  cases v with
  | none =>
    have he : {ω | coinRetained p ω (none : Option (Attempt d))} = univ := by ext ω; simp
    rw [he, Set.univ_inter, measure_univ, one_mul, labelLaw_cylinder _ _ h]
  | some b =>
    let S := walkSearch d
    let Q := walkSchedule d
    let ts := Q.through (Q.depth b + 1)
    simp_rw [coinRetained_some]
    exact S.tree_history_inter_cylinder p ∅ (Q.nodup_prefix _)
      (fun bs => b ∈ replay S.advance ∅ ts bs) rs h
      (fun a ha hat => (not_lt_of_ge (Nat.succ_le_of_lt (hdepth a ha b rfl))) ((Q.mem_prefix _ _).mp hat))

private theorem coinOpenAttempt_event (p : unitInterval) (a : Attempt d) :
    {ω | coinOpenAttempt p ω a} = {ω | coinRetained p ω ((walkSearch d).parent a)} ∩ cylinder p [(a, true)] := by
  ext ω
  simp [coinOpenAttempt, Exploration.cylinder]

private theorem coinOpenAttempt_measure (p : unitInterval) (a : Attempt d) :
    labelLaw (Attempt d) {ω | coinOpenAttempt p ω a} =
      labelLaw (Attempt d) {ω | coinRetained p ω ((walkSearch d).parent a)} * ENNReal.ofReal (p : ℝ) := by
  rw [coinOpenAttempt_event, retained_inter_cylinder p _ _ (by simp)]
  · simp [coinMass]
  · simp only [List.map_cons, List.map_nil, List.mem_singleton]
    intro b hb c hc
    subst b
    exact walkParent_depth_lt hc

private theorem measurableSet_coinRejected (p : unitInterval) (a : Attempt d) :
    MeasurableSet {ω | coinRejected p ω a} := by
  have hp := coinOpenAttempt_partition p a
  have he : {ω | coinRejected p ω a} = {ω | coinOpenAttempt p ω a} \ {ω | coinAccepted p ω a} := by
    rw [hp.1, Set.union_sdiff_left, hp.2.symm.sdiff_eq_left]
  rw [he, coinOpenAttempt_event]
  exact ((measurableSet_coinRetained _ _).inter (measurableSet_cylinder _ _)).diff (measurableSet_coinAccepted _ _)

/-- The count of rejections in the completed exploration, with value `∞` when infinite. -/
def rejectionCount (p : unitInterval) (ω : Attempt d → unitInterval) : ℝ≥0∞ :=
  ∑' a : Attempt d, ({η | coinRejected p η a} : Set (Attempt d → unitInterval)).indicator 1 ω

/-- [PROVED] The expected rejection count is the sum of the rejection probabilities. -/
theorem lintegral_rejectionCount (p : unitInterval) :
    ∫⁻ ω, rejectionCount (d := d) p ω ∂labelLaw (Attempt d) =
      ∑' a : Attempt d, labelLaw (Attempt d) {ω | coinRejected p ω a} := by
  unfold rejectionCount
  let f (a : Attempt d) := ({η | coinRejected p η a} : Set (Attempt d → unitInterval)).indicator
    (1 : (Attempt d → unitInterval) → ℝ≥0∞)
  have hf (a : Attempt d) : AEMeasurable (f a) (labelLaw (Attempt d)) :=
    (measurable_const.indicator (measurableSet_coinRejected p a)).aemeasurable
  change (∫⁻ ω, ∑' a, f a ω ∂labelLaw (Attempt d)) = _
  rw [lintegral_tsum hf]
  exact tsum_congr fun a => lintegral_indicator_one (measurableSet_coinRejected p a)

private theorem tsum_option_ennreal {ι : Type*} (f : Option ι → ℝ≥0∞) :
    ∑' a, f a = f none + ∑' a : ι, f (some a) := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  let e : ι ≃ {a : Option ι // a ≠ none} :=
    ⟨fun a => ⟨some a, by simp⟩, fun a => a.val.get (Option.isSome_iff_ne_none.mpr a.2),
      fun _ => rfl, fun a => Subtype.ext (Option.some_get _)⟩
  calc
    _ = ∑' a : {b : Option ι // b ≠ none}, f a.val := by
      refine Eq.trans ?_ (tsum_subtype {b : Option ι | b ≠ none} f).symm
      apply tsum_congr
      intro a
      by_cases h : a = none <;> simp [h]
    _ = _ := (e.tsum_eq (fun a => f a.val)).symm

private theorem tsum_retained_measure (p : unitInterval) :
    ∑' v : Option (Attempt d), labelLaw (Attempt d) {ω | coinRetained p ω v} =
      ∑' x : Site d, spreadLaw d 1 {ω | x ∈ spreadCluster ω (p : ℝ) 0} := by
  let S := walkSearch d
  let Q := walkSchedule d
  let μ := labelLaw (Attempt d)
  let E (x : Site d) (v : Option (Attempt d)) := {ω | S.site v = x ∧ coinRetained p ω v}
  have he (x : Site d) : {ω | coinReached p ω x} = ⋃ v, E x v := by
    ext ω
    change (∃ v, coinRetained p ω v ∧ S.site v = x) ↔ ω ∈ ⋃ v, E x v
    simp [E, and_comm]
  have hm (x : Site d) (v : Option (Attempt d)) : MeasurableSet (E x v) := by
    by_cases h : S.site v = x
    · simpa only [E, h, true_and] using measurableSet_coinRetained p v
    · simp [E, h]
  have hd (x : Site d) : Pairwise (fun a b => Disjoint (E x a) (E x b)) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab
      (S.accepted_unique Q treeKey (treeRead p ω) ha.2 hb.2 (ha.1.trans hb.1.symm))
  change (∑' v, μ {ω | coinRetained p ω v}) = _
  calc
    _ = ∑' v, ∑' x, μ (E x v) := by
      apply tsum_congr
      intro v
      have hv (x : Site d) : μ (E x v) = if x = S.site v then μ {ω | coinRetained p ω v} else 0 := by
        by_cases h : S.site v = x
        · simp [E, h]
        · simp [E, h, Ne.symm h]
      simp_rw [hv, tsum_ite_eq]
    _ = ∑' x, ∑' v, μ (E x v) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro x
      rw [← coin_reached_measure p x, he, measure_iUnion (hd x) (hm x)]

private theorem nonroot_retained_mean (p : unitInterval) (hτ : Summable (tau (p : ℝ))) :
    let A := ∑' a : Attempt dd, labelLaw (Attempt dd) {ω | coinAccepted p ω a}
    A ≠ ∞ ∧ A.toReal = chi (p : ℝ) - 1 := by
  let A := ∑' a : Attempt dd, labelLaw (Attempt dd) {ω | coinAccepted p ω a}
  have hc : 1 + A = ENNReal.ofReal (chi (p : ℝ)) := by
    have h := tsum_retained_measure (d := dd) p
    rw [tsum_option_ennreal] at h
    simp only [coinRetained_none, Set.ofPred_true, measure_univ, coinRetained_some] at h
    rw [show 1 + A = _ from h, chi, ENNReal.ofReal_tsum_of_nonneg (f := tau (p : ℝ)) (fun _ => measureReal_nonneg) hτ]
    refine tsum_congr fun x => ?_
    let : IsProbabilityMeasure (spreadLaw dd 1) := by unfold spreadLaw; infer_instance
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hAn : A ≠ ∞ := by
    intro he
    exact (ENNReal.ofReal_ne_top (r := chi (p : ℝ))) (by simpa [he] using hc.symm)
  refine ⟨hAn, ?_⟩
  have h := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_add ENNReal.one_ne_top hAn, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (show 0 ≤ chi (p : ℝ) from tsum_nonneg fun _ => measureReal_nonneg)] at h
  linarith

private def childEquiv (v : Option (Attempt d)) :
    ↥(prependDirections (vertexWord v)) ≃ {a : Attempt d // (walkSearch d).parent a = v} where
  toFun e :=
    let ha := nb_cons_iff.mpr ⟨vertexWord_nb v, e.2⟩
    ⟨⟨e.val :: vertexWord v, by simp, ha⟩, vertexWord_injective (walkParent_cons ha)⟩
  invFun a := by
    have h := List.cons_head_tail a.val.2.1
    have ht : a.val.val.tail = vertexWord v := (walkParent_word a.val).symm.trans (congrArg vertexWord a.2)
    refine ⟨a.val.val.head a.val.2.1, ?_⟩
    rw [← ht]
    exact (nb_cons_iff.mp (h.symm ▸ a.val.2.2)).2
  left_inv := fun _ => rfl
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    have ht : a.val.val.tail = vertexWord v := (walkParent_word a.val).symm.trans (congrArg vertexWord a.2)
    change a.val.val.head a.val.2.1 :: vertexWord v = a.val.val
    rw [← ht, List.cons_head_tail]

private theorem tsum_coinOpenAttempt (p : unitInterval) :
    ∑' a : Attempt dd, labelLaw (Attempt dd) {ω | coinOpenAttempt p ω a} =
      20 * ENNReal.ofReal (p : ℝ) + 19 * ENNReal.ofReal (p : ℝ) *
        ∑' a : Attempt dd, labelLaw (Attempt dd) {ω | coinAccepted p ω a} := by
  let S := walkSearch dd
  let μ := labelLaw (Attempt dd)
  let P := ENNReal.ofReal (p : ℝ)
  let f (a : Attempt dd) := μ {ω | coinOpenAttempt p ω a}
  let mass (v : Option (Attempt dd)) := μ {ω | coinRetained p ω v}
  have hpart : (∑' a, f a) = ∑' v : Option (Attempt dd), ∑' a : {a // S.parent a = v}, f a.val := by
    exact ((Equiv.sigmaFiberEquiv S.parent).tsum_eq f).symm.trans
      (ENNReal.tsum_sigma fun (v : Option (Attempt dd)) (a : {a : Attempt dd // S.parent a = v}) => f a.val)
  have hfiber (v : Option (Attempt dd)) :
      (∑' a : {a // S.parent a = v}, f a.val) = (if v = none then 20 else 19) * (P * mass v) := by
    have he := (childEquiv v).tsum_eq (fun (a : {a : Attempt dd // S.parent a = v}) => f a.val)
    rw [← he]
    have h (e : ↥(prependDirections (vertexWord v))) : f ((childEquiv v) e).val = P * mass v := by
      dsimp only [f, mass]
      rw [coinOpenAttempt_measure, ((childEquiv v) e).2, mul_comm]
    simp_rw [h, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
      card_prependDirections (vertexWord_nb v).1]
    cases v with
    | none => norm_num [vertexWord, dd]
    | some a => simp [vertexWord, a.2.1, dd]
  change (∑' a, f a) = _
  simp_rw [hpart, hfiber, tsum_option_ennreal]
  simp only [mass, coinRetained_none, Set.ofPred_true, measure_univ, mul_one, ite_true, reduceCtorEq, ite_false,
    coinRetained_some, ← mul_assoc, ENNReal.tsum_mul_left, P, μ]

end BreadthFirstSearch

section RejectionAccounting

open Exploration Exploration.Search
open scoped ENNReal

/-- [PROVED] `eq:budget` for the breadth-first exploration of the Bernoulli tree. The finite
susceptibility assumption is the one in the statement of [8, §3]. -/
theorem coin_budget_identity (p : unitInterval) (hτ : Summable (tau (p : ℝ))) :
    let J := ∫⁻ ω, rejectionCount (d := dd) p ω ∂labelLaw (Attempt dd)
    J ≠ ∞ ∧ J.toReal = 20 * (p : ℝ) + (19 * (p : ℝ) - 1) * (chi (p : ℝ) - 1) := by
  let μ := labelLaw (Attempt dd)
  let A := ∑' a : Attempt dd, μ {ω | coinAccepted p ω a}
  let R := ∑' a : Attempt dd, μ {ω | coinRejected p ω a}
  let P := ENNReal.ofReal (p : ℝ)
  obtain ⟨hAn, hreal⟩ := nonroot_retained_mean p hτ
  change A ≠ ∞ at hAn
  change A.toReal = chi (p : ℝ) - 1 at hreal
  have hpartition : (∑' a : Attempt dd, μ {ω | coinOpenAttempt p ω a}) = A + R := by
    have he (a : Attempt dd) := coinOpenAttempt_partition p a
    simp_rw [(he _).1, measure_union (he _).2 (measurableSet_coinRejected _ _), ENNReal.tsum_add, A, R]
  have hmass : A + R = 20 * P + 19 * P * A := hpartition.symm.trans (tsum_coinOpenAttempt p)
  have hRn : R ≠ ∞ := by
    intro he
    exact (by finiteness : 20 * P + 19 * P * A ≠ ∞) (by simpa [he] using hmass.symm)
  dsimp only
  rw [lintegral_rejectionCount]
  refine ⟨hRn, ?_⟩
  have h := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add hAn hRn, ENNReal.toReal_add (by finiteness) (by finiteness)] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, P, ENNReal.toReal_ofReal p.2.1] at h
  rw [hreal] at h
  change R.toReal = _
  linarith

end RejectionAccounting

section RejectionGeometry

open Exploration Exploration.Search

variable {d : ℕ} {p : unitInterval} {ω : Attempt d → unitInterval}

private theorem coinRetained_parent {a : Attempt d} (ha : coinAccepted p ω a) :
    coinRetained p ω ((walkSearch d).parent a) :=
  (walkSearch d).retained_parent (walkSchedule d) treeKey (treeRead p ω) ha

private theorem coinRejected_parent {a : Attempt d} (ha : coinRejected p ω a) :
    coinRetained p ω ((walkSearch d).parent a) :=
  fun b hb => ((walkSearch d).mem_earlier (walkSchedule d) treeKey (treeRead p ω) (ha.1 b hb)).2

private theorem coinRetained_unique {u v : Option (Attempt d)}
    (hu : coinRetained p ω u) (hv : coinRetained p ω v) (he : (vertexWord u).sum = (vertexWord v).sum) :
    u = v := (walkSearch d).accepted_unique (walkSchedule d) treeKey (treeRead p ω) hu hv
  (by simpa only [walk_site] using he)

private theorem coinRetained_suffix {v : Option (Attempt d)} {w : List (Site d)}
    (hv : coinRetained p ω v) (hw : List.IsSuffix w (vertexWord v)) :
    ∃ b, coinRetained p ω b ∧ vertexWord b = w := by
  obtain ⟨pre, he⟩ := hw
  induction pre generalizing v with
  | nil => exact ⟨v, hv, he.symm⟩
  | cons e pre ih =>
    cases v with
    | none => simp [vertexWord] at he
    | some a =>
      refine ih (coinRetained_parent ((coinRetained_some ..).mp hv)) ?_
      change pre ++ w = vertexWord (walkParent a)
      rw [walkParent_word]
      exact congrArg List.tail he

private theorem coinRejected_proper_suffix {a : Attempt d} (ha : coinRejected p ω a) {w : List (Site d)}
    (hw : List.IsSuffix w a.val) (hne : w ≠ a.val) : ∃ b, coinRetained p ω b ∧ vertexWord b = w := by
  obtain ⟨pre, he⟩ := hw
  cases pre with
  | nil => exact (hne he).elim
  | cons e pre =>
    refine coinRetained_suffix (coinRejected_parent ha) ⟨pre, ?_⟩
    change pre ++ w = vertexWord (walkParent a)
    rw [walkParent_word, ← he]
    rfl

private theorem present_before_length {a : Attempt d} {v : Option (Attempt d)}
    (hv : Present ((walkSearch d).earlier (walkSchedule d) treeKey (treeRead p ω) a) v) :
    (vertexWord v).length ≤ a.val.length := by
  cases v with
  | none => exact Nat.zero_le _
  | some b =>
    have h := ((walkSearch d).mem_earlier (walkSchedule d) treeKey (treeRead p ω) (hv b rfl)).1
    have ha := List.length_pos_of_ne_nil a.2.1
    have hb := List.length_pos_of_ne_nil b.2.1
    change b.val.length - 1 ≤ a.val.length - 1 at h
    change b.val.length ≤ a.val.length
    omega

/-- [PROVED] If the depths of the rejected and accepted copies differ by at least four, the
reverse closing test from the accepted copy to the rejected copy's parent is closed. -/
theorem long_rejection_closed_coin {a : Attempt d} {v : Option (Attempt d)}
    (ha : coinRejected p ω a) (hv : coinRetained p ω v) (he : (vertexWord v).sum = a.val.sum)
    (hlen : (vertexWord v).length + 4 ≤ a.val.length) :
    ∃ b : Attempt d, b.val = -(a.val.head a.2.1) :: vertexWord v ∧ treeRead p ω b = false := by
  let S := walkSearch d
  let Q := walkSchedule d
  let read := treeRead p ω
  let f := a.val.head a.2.1
  have haform : f :: a.val.tail = a.val := List.cons_head_tail a.2.1
  have hf : UnitStep f := a.2.2.1 _ (haform ▸ List.mem_cons_self)
  have htarget : -f + (vertexWord v).sum = (vertexWord (S.parent a)).sum := by
    have hsum : f + a.val.tail.sum = a.val.sum := congrArg List.sum haform
    change -f + (vertexWord v).sum = (vertexWord (walkParent a)).sum
    rw [walkParent_word, he, ← hsum]
    abel
  have hpal : (vertexWord (S.parent a)).length = a.val.length - 1 := by
    change (vertexWord (walkParent a)).length = _
    rw [walkParent_word, List.length_tail]
  have hdir : ∀ g ∈ (vertexWord v).head?, -f ≠ -g := by
    intro g hg hfg
    have hfg' : f = g := neg_injective hfg
    cases v with
    | none => simp [vertexWord] at hg
    | some c =>
      have hcv : c.val.head? = some g := hg
      obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hcv
      have hc : coinAccepted p ω c := (coinRetained_some ..).mp hv
      have hcsite : (vertexWord (S.parent c)).sum = (vertexWord (S.parent a)).sum := by
        change (vertexWord (walkParent c)).sum = _
        rw [← htarget, walkParent_word, hw, List.tail_cons]
        change w.sum = -f + c.val.sum
        rw [hw, List.sum_cons, hfg']
        abel
      have hsame := coinRetained_unique (coinRetained_parent hc) (coinRejected_parent ha) hcsite
      have hls := congrArg (List.length ∘ vertexWord) hsame
      change (vertexWord (walkParent c)).length = (vertexWord (S.parent a)).length at hls
      rw [walkParent_word, List.length_tail, hpal] at hls
      change c.val.length + 4 ≤ a.val.length at hlen
      omega
  let b : Attempt d := ⟨-f :: vertexWord v, by simp,
    nb_cons_iff.mpr ⟨vertexWord_nb v, mem_prependDirections.mpr ⟨unitStep_neg hf, hdir⟩⟩⟩
  have hbpa : S.parent b = v := vertexWord_injective (walkParent_cons b.2.2)
  have hbsite : S.endpoint b = (vertexWord (S.parent a)).sum := htarget
  have hblen : b.val.length = (vertexWord v).length + 1 := rfl
  let s := S.earlier Q treeKey read b
  have hp : Present s (S.parent b) := S.earlier_present_of_retained Q treeKey read
    (hbpa ▸ hv) (fun _ => walkParent_depth_lt)
  have hn : ¬ S.Discovered s (S.endpoint b) := by
    rintro ⟨w, hw, heq⟩
    have hret : coinRetained p ω w := fun c hc => (S.mem_earlier Q treeKey read (hw c hc)).2
    rw [walk_site, hbsite] at heq
    have hsame := coinRetained_unique hret (coinRejected_parent ha) heq
    have hl := present_before_length (p := p) (ω := ω) hw
    rw [hsame, hpal, hblen] at hl
    omega
  refine ⟨b, rfl, Bool.eq_false_iff.mpr fun htrue => ?_⟩
  have hb : coinAccepted p ω b := (S.accepted_iff Q treeKey read b).mpr ⟨⟨hp, hn⟩, htrue⟩
  have hsame := coinRetained_unique ((coinRetained_some ..).mpr hb) (coinRejected_parent ha) hbsite
  have hls := congrArg (List.length ∘ vertexWord) hsame
  change b.val.length = (vertexWord (S.parent a)).length at hls
  rw [hblen, hpal] at hls
  omega

private theorem split_common_prefix {α : Type*} (xs ys : List α) :
    ∃ stem left right, xs = stem ++ left ∧ ys = stem ++ right ∧
      (left ≠ [] → right ≠ [] → left.head? ≠ right.head?) := by
  induction xs generalizing ys with
  | nil => exact ⟨[], [], ys, rfl, rfl, fun h => (h rfl).elim⟩
  | cons a xs ih =>
    cases ys with
    | nil => exact ⟨[], a :: xs, [], rfl, rfl, fun _ h => (h rfl).elim⟩
    | cons b ys =>
      by_cases h : a = b
      · subst b
        obtain ⟨stem, left, right, hl, hr, hfork⟩ := ih ys
        exact ⟨a :: stem, left, right, congrArg (a :: ·) hl, congrArg (a :: ·) hr, hfork⟩
      · exact ⟨[], a :: xs, b :: ys, rfl, rfl, fun _ _ he => h (Option.some.inj he)⟩

private theorem split_common_suffix {α : Type*} (xs ys : List α) :
    ∃ stem left right, xs = left ++ stem ∧ ys = right ++ stem ∧
      (left ≠ [] → right ≠ [] → left.getLast? ≠ right.getLast?) := by
  obtain ⟨s, l, r, hl, hr, hd⟩ := split_common_prefix xs.reverse ys.reverse
  refine ⟨s.reverse, l.reverse, r.reverse, ?_, ?_, ?_⟩
  · simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse hl
  · simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse hr
  · simpa using hd

private def joinedPolygon (left right : List (Site d)) : List (Site d) := left.reverse ++ right.map Neg.neg

private theorem sum_neg_steps (w : List (Site d)) : (w.map Neg.neg).sum = -w.sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, add_comm]

private theorem even_closed_word {w : List (Site d)} (hw : NearestNeighbour w) (hs : w.sum = 0) :
    Even w.length := by
  let parity (x : Site d) : ZMod 2 := ∑ i, (x i : ZMod 2)
  have ha (x y : Site d) : parity (x + y) = parity x + parity y := by
    simp [parity, Finset.sum_add_distrib, Int.cast_add]
  have hunit (x : Site d) (hx : UnitStep x) : parity x = 1 := by
    obtain ⟨i, e, (rfl | rfl), rfl⟩ := unitStep_iff_signed.mp hx
    · simp [parity, Pi.single_apply]
    · simp [parity, Pi.single_apply]
  have hlen (w : List (Site d)) (h : NearestNeighbour w) : parity w.sum = (w.length : ZMod 2) := by
    induction w with
    | nil => simp [parity]
    | cons a w ih =>
      rw [List.sum_cons, ha, hunit _ (h _ List.mem_cons_self), ih (nearest_cons.mp h).2]
      simp [add_comm]
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← hlen w hw, hs]
  simp [parity]

private theorem foldl_add_sum (w : List (Site d)) (z : Site d) :
    w.foldl (· + ·) z = z + w.sum := by
  induction w generalizing z with
  | nil => simp
  | cons a w ih => simp [ih, add_assoc]

private theorem scan_left_arm (w : List (Site d)) (z : Site d) :
    w.reverse.scanl (· + ·) z = w.tails.reverse.map (fun v => z + v.sum) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.reverse_cons, List.scanl_append, foldl_add_sum, List.sum_reverse, ih, List.tails_cons, List.reverse_cons]
    simp [add_left_comm, add_comm]

private theorem scan_right_arm (w : List (Site d)) (z : Site d) :
    (w.map Neg.neg).scanl (· + ·) (z + w.sum) = w.tails.map (fun v => z + v.sum) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h : (z + (a + w.sum)) + -a = z + w.sum := by abel
    simp only [List.map_cons, List.sum_cons, List.scanl_cons, List.tails_cons, h, ih]

private theorem scanl_dropLast (w : List (Site d)) (hn : w ≠ []) (z : Site d) :
    (w.scanl (· + ·) z).dropLast = w.dropLast.scanl (· + ·) z := by
  induction w generalizing z with
  | nil => simp at hn
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      have h : (a :: b :: w).scanl (· + ·) z = z :: (b :: w).scanl (· + ·) (z + a) := List.scanl_cons
      rw [h, List.dropLast_cons_of_ne_nil (by simp), ih (by simp) (z + a),
        List.dropLast_cons_of_ne_nil (show b :: w ≠ [] by simp), List.scanl_cons]

private theorem tails_ne_nil {α : Type*} (w : List α) : w.tails ≠ [] := by
  intro h
  have := List.length_tails w
  rw [h] at this
  simp at this

private theorem nodup_tails {α : Type*} (w : List α) : w.tails.Nodup := by
  induction w with
  | nil => simp
  | cons a w ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro h
    obtain ⟨pre, hp⟩ := (List.mem_tails _ _).mp h
    have := congrArg List.length hp
    simp at this
    omega

private theorem mem_tails_dropLast {α : Type*} {w v : List α} :
    v ∈ w.tails.dropLast ↔ v ≠ [] ∧ List.IsSuffix v w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.tails_cons, List.dropLast_cons_of_ne_nil (tails_ne_nil w), List.mem_cons, ih]
    constructor
    · rintro (rfl | h)
      · simp
      · obtain ⟨pre, hpre⟩ := h.2
        exact ⟨h.1, ⟨a :: pre, congrArg (a :: ·) hpre⟩⟩
    · rintro ⟨h, pre, hp⟩
      cases pre with
      | nil => exact Or.inl hp
      | cons b pre => exact Or.inr ⟨h, pre, (List.cons.inj hp).2⟩

private theorem scan_joinedPolygon {left right : List (Site d)} (hl : left ≠ []) (he : left.sum = right.sum)
    (z : Site d) : (joinedPolygon left right).dropLast.scanl (· + ·) z =
      (left.tails.tail.reverse ++ right.tails.dropLast).map (fun v => z + v.sum) := by
  rw [← scanl_dropLast _ (by simp [joinedPolygon, hl])]
  have hfull : (joinedPolygon left right).scanl (· + ·) z =
      (left.tails.tail.reverse ++ right.tails).map (fun v => z + v.sum) := by
    rw [joinedPolygon, List.scanl_append, foldl_add_sum, List.sum_reverse, he, scan_right_arm, scan_left_arm]
    cases left with
    | nil => simp at hl
    | cons a w =>
      cases right <;> simp [he, List.append_assoc]
  rw [hfull, ← List.map_dropLast, List.dropLast_append_of_ne_nil (tails_ne_nil right)]

private theorem rejection_fork_is_polygon {a : Attempt d} {v : Option (Attempt d)}
    (ha : coinRejected p ω a) (hv : coinRetained p ω v)
    (he : a.val.sum = (vertexWord v).sum) {left right stem : List (Site d)}
    (hal : a.val = left ++ stem) (hvr : vertexWord v = right ++ stem)
    (hleft : left ≠ []) (hle : right.length ≤ left.length)
    (hfork : right ≠ [] → left.getLast? ≠ right.getLast?) : SimplePolygon (joinedPolygon left right) := by
  have hsum : left.sum = right.sum := by
    rw [hal, hvr, List.sum_append, List.sum_append] at he
    exact add_right_cancel he
  have hnear : NearestNeighbour (joinedPolygon left right) := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact a.2.2.1 e (hal.symm ▸ List.mem_append_left _ (List.mem_reverse.mp h))
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact unitStep_neg ((vertexWord_nb v).1 f (hvr.symm ▸ List.mem_append_left _ hf))
  have hclosed : (joinedPolygon left right).sum = 0 := by
    simp [joinedPolygon, sum_neg_steps, hsum]
  have hlen : 4 ≤ (joinedPolygon left right).length := by
    by_contra! hbad
    obtain ⟨m, hm⟩ := even_closed_word hnear hclosed
    simp only [joinedPolygon, List.length_append, List.length_reverse, List.length_map] at hm hbad
    have hl := List.length_pos_of_ne_nil hleft
    have htwo : left.length + right.length = 2 := by omega
    by_cases hr : right = []
    · have hL : left.length = 2 := by simp [hr] at htwo; exact htwo
      have h := a.2.2.2 0 (by rw [hal, List.length_append, hL]; omega)
      rw [List.drop_zero, hal, List.take_left' hL] at h
      exact h (by simpa [hr] using hsum)
    · have hrp := List.length_pos_of_ne_nil hr
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show left.length = 1 by omega)
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (show right.length = 1 by omega)
      have he : a = b := by simpa [ha, hb] using hsum
      exact hfork hr (by simp [ha, hb, he])
  refine ⟨hlen, hnear, hclosed, ?_⟩
  rw [scan_joinedPolygon hleft hsum 0]
  let pool := left.tails.tail.reverse ++ right.tails.dropLast
  have hnodup : pool.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_reverse.mpr (nodup_tails left).tail, (nodup_tails right).sublist (List.dropLast_sublist _), ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨hne, hr⟩ := mem_tails_dropLast.mp hy
    obtain ⟨l, hl⟩ := (List.mem_tails _ _).mp (List.mem_of_mem_tail (List.mem_reverse.mp hx))
    obtain ⟨r, hr⟩ := hr
    apply hfork (by rintro rfl; simp at hy)
    rw [← hl, ← hr, List.getLast?_append_of_ne_nil _ hne, List.getLast?_append_of_ne_nil _ hne]
  have hret (w : List (Site d)) (hw : w ∈ pool) :
      ∃ u, coinRetained p ω u ∧ vertexWord u = w ++ stem := by
    rcases List.mem_append.mp hw with hw | hw
    · have hm := List.mem_reverse.mp hw
      obtain ⟨l, hl⟩ := (List.mem_tails _ _).mp (List.mem_of_mem_tail hm)
      apply coinRejected_proper_suffix ha ⟨l, by rw [← List.append_assoc, hl, hal]⟩
      intro ht
      have hed : w = left := (List.append_left_inj stem).mp (ht.trans hal)
      subst w
      cases left with
      | nil => simp at hleft
      | cons e l => exact (List.nodup_cons.mp (nodup_tails (e :: l))).1 hm
    · obtain ⟨_, pre, hpre⟩ := mem_tails_dropLast.mp hw
      exact coinRetained_suffix hv ⟨pre, by rw [← List.append_assoc, hpre, hvr]⟩
  refine hnodup.map_on fun x hx y hy hxy => ?_
  obtain ⟨u, hu, hw⟩ := hret x hx
  obtain ⟨t, ht, ht'⟩ := hret y hy
  have heq : (vertexWord u).sum = (vertexWord t).sum := by
    rw [hw, ht', List.sum_append, List.sum_append]
    exact congrArg (· + stem.sum) (by simpa using hxy)
  apply (List.append_left_inj stem).mp
  exact hw.symm.trans ((congrArg vertexWord (coinRetained_unique hu ht heq)).trans ht')

/-- [PROVED] The matched copies of a rejection split at a retained common ancestor. Their two
arms produce an oriented rooted simple polygon. -/
theorem rejection_polygon {a : Attempt d} (ha : coinRejected p ω a) :
    ∃ (u v : Option (Attempt d)) (left right : List (Site d)),
      coinRetained p ω u ∧ coinRetained p ω v ∧ a.val = left ++ vertexWord u ∧
      vertexWord v = right ++ vertexWord u ∧ right.length ≤ left.length ∧ SimplePolygon (joinedPolygon left right) := by
  let S := walkSearch d
  let Q := walkSchedule d
  let read := treeRead p ω
  obtain ⟨v, hbefore, he⟩ := ha.2.1
  have hv : coinRetained p ω v := fun b hb => (S.mem_earlier Q treeKey read (hbefore b hb)).2
  have hh : (vertexWord v).length ≤ a.val.length := present_before_length (p := p) (ω := ω) hbefore
  obtain ⟨stem, left, right, hal, hvr, hfork⟩ := split_common_suffix a.val (vertexWord v)
  have hle : right.length ≤ left.length := by
    rw [hal, hvr, List.length_append, List.length_append] at hh
    omega
  have hleft : left ≠ [] := by
    intro hl
    have hr : right = [] := by simpa [hl] using hle
    have heq : vertexWord (some a : Option (Attempt d)) = vertexWord v := by
      change a.val = vertexWord v
      rw [hvr, hal, hl, hr]
    have hv' : v = some a := (vertexWord_injective heq).symm
    have hsplit := coinOpenAttempt_partition p a
    exact Set.disjoint_left.mp hsplit.2 ((coinRetained_some ..).mp (hv' ▸ hv)) ha
  obtain ⟨u, hu, hstem⟩ := coinRetained_suffix hv ⟨right, hvr.symm⟩
  change (walkSearch d).site v = a.val.sum at he
  rw [walk_site] at he
  refine ⟨u, v, left, right, hu, hv, hal.trans (by rw [hstem]), hvr.trans (by rw [hstem]), hle, ?_⟩
  exact rejection_fork_is_polygon ha hv he.symm hal hvr hleft hle (hfork hleft)

end RejectionGeometry

section RejectionCharges

open Exploration Exploration.Search
open scoped ENNReal

variable {d : ℕ}

private abbrev CoinConfig (d : ℕ) := Attempt d → unitInterval

private theorem coinAccepted_open {p : unitInterval} {ω : CoinConfig d} {a : Attempt d}
    (ha : coinAccepted p ω a) : treeRead p ω a = true :=
  (((walkSearch d).accepted_iff (walkSchedule d) treeKey (treeRead p ω) a).mp ha).2

private def armCharge (p : unitInterval) (u : Option (Attempt d)) (left right : List (Site d)) :
    Set (CoinConfig d) :=
  {ω | coinRetained p ω u ∧ ∃ (a : Attempt d) (v : Option (Attempt d)),
    a.val = left ++ vertexWord u ∧ vertexWord v = right ++ vertexWord u ∧ coinRejected p ω a ∧ coinRetained p ω v}

private theorem measurableSet_armCharge (p : unitInterval) (u : Option (Attempt d)) (l r : List (Site d)) :
    MeasurableSet (armCharge p u l r) := by
  let E (a : Attempt d) (v : Option (Attempt d)) : Set (CoinConfig d) :=
    if a.val = l ++ vertexWord u ∧ vertexWord v = r ++ vertexWord u then
      {ω | coinRejected p ω a} ∩ {ω | coinRetained p ω v} else ∅
  have he : armCharge p u l r = {ω | coinRetained p ω u} ∩ ⋃ a, ⋃ v, E a v := by
    ext ω
    constructor
    · rintro ⟨hu, a, v, ha, hv, hra, hrv⟩
      exact ⟨hu, mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨v, by simp [E, ha, hv, hra, hrv]⟩⟩⟩
    · rintro ⟨hu, h⟩
      obtain ⟨a, ha⟩ := mem_iUnion.mp h
      obtain ⟨v, hv⟩ := mem_iUnion.mp ha
      by_cases hh : a.val = l ++ vertexWord u ∧ vertexWord v = r ++ vertexWord u
      · have hv' : coinRejected p ω a ∧ coinRetained p ω v := by simpa [E, hh] using hv
        exact ⟨hu, a, v, hh.1, hh.2, hv'.1, hv'.2⟩
      · simp [E, hh] at hv
  rw [he]
  refine (measurableSet_coinRetained ..).inter (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun v => ?_)
  unfold E
  split
  · exact (measurableSet_coinRejected ..).inter (measurableSet_coinRetained ..)
  · exact MeasurableSet.empty

private def openArmWords (u : Option (Attempt d)) (w : List (Site d)) : List (List (Site d) × Bool) :=
  w.tails.dropLast.map (fun v => (v ++ vertexWord u, true))

private theorem openArmWords_length (u : Option (Attempt d)) (w : List (Site d)) :
    (openArmWords u w).length = w.length := by simp [openArmWords]

private theorem openArmWords_nodup (u : Option (Attempt d)) {l r : List (Site d)}
    (hfork : l ≠ [] → r ≠ [] → l.getLast? ≠ r.getLast?) :
    ((openArmWords u l ++ openArmWords u r).map Prod.fst).Nodup := by
  simp only [openArmWords, List.map_append, List.map_map, Function.comp_def]
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact ((nodup_tails l).sublist (List.dropLast_sublist _)).map (List.append_left_injective _)
  · exact ((nodup_tails r).sublist (List.dropLast_sublist _)).map (List.append_left_injective _)
  · intro a ha b hb he
    obtain ⟨wl, hl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨wr, hr, rfl⟩ := List.mem_map.mp hb
    have hw := (List.append_left_inj (vertexWord u)).mp he
    subst wr
    obtain ⟨hne, ⟨left, hleft⟩⟩ := mem_tails_dropLast.mp hl
    obtain ⟨_, ⟨right, hright⟩⟩ := mem_tails_dropLast.mp hr
    apply hfork (by simp [← hleft, hne]) (by simp [← hright, hne])
    rw [← hleft, ← hright, List.getLast?_append_of_ne_nil _ hne, List.getLast?_append_of_ne_nil _ hne]

private theorem polygon_fork {l r : List (Site d)} (h : SimplePolygon (joinedPolygon l r))
    (hl : l ≠ []) (_hr : r ≠ []) : l.getLast? ≠ r.getLast? := by
  intro he
  let a := l.getLast hl
  have hp : l = l.dropLast ++ [a] := (List.dropLast_append_getLast hl).symm
  have he' : r.getLast? = some a := he.symm.trans (by rw [hp]; simp)
  have hfirst : (joinedPolygon l r).head? = some a := by rw [joinedPolygon, hp]; simp
  have hlast : (joinedPolygon l r).getLast? = some (-a) := by
    simp [joinedPolygon, he']
  exact polygon_join h hfirst hlast rfl

private def WordTest (p : unitInterval) (ω : CoinConfig d) (q : List (Site d) × Bool) : Prop :=
  ∃ a : Attempt d, a.val = q.1 ∧ treeRead p ω a = q.2

private theorem armCharge_open_words {p : unitInterval} {u : Option (Attempt d)} {l r : List (Site d)}
    {ω : CoinConfig d} (h : ω ∈ armCharge p u l r) :
    ∀ q ∈ openArmWords u l ++ openArmWords u r, WordTest p ω q := by
  rintro q hq
  obtain ⟨hu, a, v, ha, hv, hrej, hret⟩ := h
  have hOpen {b : Option (Attempt d)} {w : List (Site d)} (hb : coinRetained p ω b)
      (hw : vertexWord b = w) (hne : w ≠ []) : WordTest p ω (w, true) := by
    cases b with
    | none => exact (hne hw.symm).elim
    | some b => exact ⟨b, hw, coinAccepted_open ((coinRetained_some ..).mp hb)⟩
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hne, pre, hpre⟩ := mem_tails_dropLast.mp hw
    by_cases hw' : w ++ vertexWord u = a.val
    · exact ⟨a, hw'.symm, hrej.2.2⟩
    · have hpre' : pre ++ (w ++ vertexWord u) = a.val := by rw [← List.append_assoc, hpre, ha]
      obtain ⟨b, hb, hbw⟩ := coinRejected_proper_suffix hrej ⟨pre, hpre'⟩ hw'
      exact hOpen hb hbw (by simp [hne])
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hne, pre, hpre⟩ := mem_tails_dropLast.mp hw
    have hpre' : pre ++ (w ++ vertexWord u) = vertexWord v := by rw [← List.append_assoc, hpre, hv]
    obtain ⟨b, hb, hbw⟩ := coinRetained_suffix hret ⟨pre, hpre'⟩
    exact hOpen hb hbw (by simp [hne])

private theorem armCharge_closed_word {p : unitInterval} {u : Option (Attempt d)} {l r : List (Site d)}
    {ω : CoinConfig d} (h : ω ∈ armCharge p u l r) (hpoly : SimplePolygon (joinedPolygon l r))
    (hlen : r.length + 4 ≤ l.length) : WordTest p ω (-l.headD 0 :: (r ++ vertexWord u), false) := by
  obtain ⟨hu, a, v, ha, hv, hrej, hret⟩ := h
  have hls : l.sum = r.sum := by
    have h := hpoly.2.2.1
    simp only [joinedPolygon, List.sum_append, List.sum_reverse, sum_neg_steps, add_neg_eq_zero] at h
    exact h
  have he : (vertexWord v).sum = a.val.sum := by simp [ha, hv, hls]
  have hdepth : (vertexWord v).length + 4 ≤ a.val.length := by simp [ha, hv]; omega
  have hhead : a.val.head a.2.1 = l.headD 0 := by
    have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    cases l with
    | nil => simp at hl
    | cons e l => simp [ha]
  obtain ⟨b, hb, hc⟩ := long_rejection_closed_coin hrej hret he hdepth
  exact ⟨b, by simpa only [hv, hhead] using hb, hc⟩

private theorem wordTest_measure_le (p : unitInterval) (u : Option (Attempt d)) (E : Set (CoinConfig d))
    (rs : List (List (Site d) × Bool)) (h : (rs.map Prod.fst).Nodup)
    (hdepth : ∀ q ∈ rs, (vertexWord u).length < q.1.length)
    (hret : ∀ ω ∈ E, coinRetained p ω u) (htest : ∀ ω ∈ E, ∀ q ∈ rs, WordTest p ω q) :
    labelLaw (Attempt d) E ≤ labelLaw (Attempt d) {ω | coinRetained p ω u} *
      (rs.map (coinMass p ∘ Prod.snd)).prod := by
  rcases E.eq_empty_or_nonempty with hE | ⟨ω₀, h₀⟩
  · simp [hE]
  · have exists_key (q : {q // q ∈ rs}) : ∃ a : Attempt d, a.val = q.val.1 := by
      obtain ⟨a, ha, -⟩ := htest ω₀ h₀ q.val q.2
      exact ⟨a, ha⟩
    let key (q : {q // q ∈ rs}) := (exists_key q).choose
    have hkey (q : {q // q ∈ rs}) : (key q).val = q.val.1 := (exists_key q).choose_spec
    let reqs := rs.attach.map fun q => (key q, q.val.2)
    have hproj : (reqs.map Prod.fst).map (fun a : Attempt d => a.val) = rs.map Prod.fst := by
      calc
        _ = rs.attach.map (fun q => (key q).val) := by simp only [reqs, List.map_map, Function.comp_def]
        _ = rs.attach.map (fun q => q.val.1) := List.map_congr_left fun q _ => hkey q
        _ = _ := by
          change rs.attach.map (Prod.fst ∘ Subtype.val) = _
          rw [← List.map_map, List.attach_map_subtype_val]
    have hnd : (reqs.map Prod.fst).Nodup := List.Nodup.of_map _ (hproj.symm ▸ h)
    have hfresh : ∀ a ∈ reqs.map Prod.fst, ∀ b, u = some b → (walkSchedule d).depth b < (walkSchedule d).depth a := by
      intro a ha b hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq
      have h := hdepth t.val t.2
      rw [hb, ← hkey t] at h
      have hp := List.length_pos_of_ne_nil b.2.1
      change b.val.length < (key t).val.length at h
      change b.val.length - 1 < (key t).val.length - 1
      omega
    have hsub : E ⊆ {ω | coinRetained p ω u} ∩ Exploration.cylinder p reqs := by
      intro ω hw
      refine ⟨hret ω hw, ?_⟩
      intro q hq
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq
      obtain ⟨a, ha, hopen⟩ := htest ω hw t.val t.2
      have he : a = key t := Subtype.ext (ha.trans (hkey t).symm)
      exact he ▸ hopen
    have hprob := (measure_mono (μ := labelLaw (Attempt d)) hsub)
    rw [retained_inter_cylinder p u reqs hnd hfresh] at hprob
    have hmass : reqs.map (coinMass p ∘ Prod.snd) = rs.map (coinMass p ∘ Prod.snd) := by
      dsimp only [reqs]
      rw [List.map_map]
      change rs.attach.map ((coinMass p ∘ Prod.snd) ∘ Subtype.val) = _
      rw [← List.map_map, List.attach_map_subtype_val]
    rwa [hmass] at hprob

private theorem openArmWords_fresh (u : Option (Attempt d)) {l r : List (Site d)} :
    ∀ q ∈ openArmWords u l ++ openArmWords u r, (vertexWord u).length < q.1.length := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq <;>
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq <;>
    have hl := List.length_pos_of_ne_nil (mem_tails_dropLast.mp hw).1 <;>
    simp <;> omega

private theorem openArmWords_mass (p : unitInterval) (u : Option (Attempt d)) (l r : List (Site d)) :
    ((openArmWords u l ++ openArmWords u r).map (coinMass p ∘ Prod.snd)).prod =
      (ENNReal.ofReal (p : ℝ)) ^ (l.length + r.length) := by
  rw [← openArmWords_length u l, ← openArmWords_length u r, ← List.length_append]
  have he (q : List (Site d) × Bool) (hq : q ∈ openArmWords u l ++ openArmWords u r) :
      (coinMass p ∘ Prod.snd) q = ENNReal.ofReal (p : ℝ) := by
    rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨w, -, rfl⟩ := List.mem_map.mp hq <;> simp [coinMass]
  rw [List.map_congr_left he, List.map_const', List.prod_replicate]

/-- [PROVED] The charge for one oriented split requires its open arm coins. Splits whose
depths differ by at least four also require a distinct closed coin. -/
private theorem armCharge_measure_le (p : unitInterval) (u : Option (Attempt d))
    (l r : List (Site d)) (hpoly : SimplePolygon (joinedPolygon l r)) :
    labelLaw (Attempt d) (armCharge p u l r) ≤ labelLaw (Attempt d) {ω | coinRetained p ω u} *
      ((ENNReal.ofReal (p : ℝ)) ^ (l.length + r.length) *
        (if r.length + 4 ≤ l.length then 1 - ENNReal.ofReal (p : ℝ) else 1)) := by
  let E := armCharge p u l r
  let rs := openArmWords u l ++ openArmWords u r
  have hn := openArmWords_nodup u (polygon_fork hpoly)
  have hf := openArmWords_fresh u (l := l) (r := r)
  by_cases h : r.length + 4 ≤ l.length
  · rcases E.eq_empty_or_nonempty with hE | ⟨ω₀, h₀⟩
    · change labelLaw (Attempt d) E ≤ _
      simp [hE]
    · let q : List (Site d) × Bool := (-l.headD 0 :: (r ++ vertexWord u), false)
      have hnd : ((q :: rs).map Prod.fst).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, hn⟩
        intro hq
        obtain ⟨t, ht, he⟩ := List.mem_map.mp hq
        have htrue : t.2 = true := by
          rcases List.mem_append.mp ht with hh | hh <;> obtain ⟨w, -, rfl⟩ := List.mem_map.mp hh <;> rfl
        obtain ⟨a, ha, ha'⟩ := armCharge_open_words h₀ t ht
        obtain ⟨b, hb, hb'⟩ := armCharge_closed_word h₀ hpoly h
        have hab : a = b := Subtype.ext (ha.trans (he.trans hb.symm))
        rw [htrue, hab, hb'] at ha'
        contradiction
      have hbound := wordTest_measure_le p u E (q :: rs) hnd
        (fun a ha => (List.mem_cons.mp ha).elim (fun ha => by subst a; simp [q]) (hf a))
        (fun _ hw => hw.1)
        (fun ω hw t ht => (List.mem_cons.mp ht).elim
          (fun ht => ht ▸ armCharge_closed_word hw hpoly h) (armCharge_open_words hw t))
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, coinMass, q, reduceCtorEq, ite_false] at hbound
      change labelLaw (Attempt d) E ≤ _ at hbound
      rw [show (rs.map (coinMass p ∘ Prod.snd)).prod = _ from openArmWords_mass p u l r] at hbound
      simpa only [E, h, ite_true, mul_comm (1 - ENNReal.ofReal (p : ℝ))] using hbound
  · rw [ite_eq_right h, mul_one]
    rw [← openArmWords_mass p u l r]
    exact wordTest_measure_le p u E rs hn hf (fun _ hw => hw.1) (fun _ => armCharge_open_words)

private def avoidsDirection (w : List (Site d)) (e : Site d) : Prop :=
  w.head? ≠ some e ∧ w.getLast? ≠ some (-e)

private def allowedPolygon (u : Option (Attempt d)) (w : List (Site d)) : Prop :=
  ∀ e ∈ (vertexWord u).head?, avoidsDirection w (-e)

private theorem nb_suffix {w v : List (Site d)} (h : Nonbacktracking w) (hs : List.IsSuffix v w) :
    Nonbacktracking v := by
  obtain ⟨pre, rfl⟩ := hs
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (nb_tail h)

private theorem outgoing_at_fork {stem arm : List (Site d)} (h : Nonbacktracking (arm ++ stem))
    {e : Site d} (he : arm.getLast? = some e) : e ∈ prependDirections stem := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp he
  have hs : List.IsSuffix (e :: stem) ((pre ++ [e]) ++ stem) := ⟨pre, by simp [List.append_assoc]⟩
  exact (nb_cons_iff.mp (nb_suffix h hs)).2

private theorem armCharge_allowed {p : unitInterval} {u : Option (Attempt d)} {l r : List (Site d)}
    {ω : CoinConfig d} (h : ω ∈ armCharge p u l r) (hpoly : SimplePolygon (joinedPolygon l r))
    (hlen : r.length ≤ l.length) : allowedPolygon u (joinedPolygon l r) := by
  obtain ⟨hu, a, v, ha, hv, hrej, hret⟩ := h
  have hL : l ≠ [] := by
    intro he
    have hr : r = [] := by simpa [he] using hlen
    have := hpoly.1
    simp [joinedPolygon, he, hr] at this
  have ha_nb : Nonbacktracking (l ++ vertexWord u) := ha ▸ a.2.2
  intro f hf
  have hf' : (vertexWord u).head? = some f := hf
  refine ⟨?_, ?_⟩
  · intro hn
    have he : l.getLast? = some (-f) := by simpa [joinedPolygon, hL] using hn
    exact ((mem_prependDirections.mp (outgoing_at_fork ha_nb he)).2 f hf) rfl
  · intro hn
    by_cases hr : r = []
    · subst r
      cases u with
      | none => simp [vertexWord] at hf
      | some b =>
        have hlast : l.head? = some f := by simpa [joinedPolygon] using hn
        obtain ⟨l', hl'⟩ := List.head?_eq_some_iff.mp hlast
        obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hf'
        have hsum : l.sum = 0 := by simpa [joinedPolygon] using hpoly.2.2.1
        have hs : (vertexWord ((walkSearch d).parent a)).sum = (vertexWord ((walkSearch d).parent b)).sum := by
          change (vertexWord (walkParent a)).sum = (vertexWord (walkParent b)).sum
          rw [walkParent_word, walkParent_word, ha, hl', List.cons_append, List.tail_cons]
          change (l' ++ b.val).sum = b.val.tail.sum
          have hsum' : f + l'.sum = 0 := by simpa [hl'] using hsum
          have hw' : b.val = f :: w := hw
          rw [hw', List.tail_cons, List.sum_append, List.sum_cons]
          rw [← add_assoc, add_comm l'.sum f, hsum', zero_add]
        have hu' := coinRetained_parent ((coinRetained_some ..).mp hu)
        have he := coinRetained_unique (coinRejected_parent hrej) hu' hs
        have hl := congrArg (List.length ∘ vertexWord) he
        change (vertexWord (walkParent a)).length = (vertexWord (walkParent b)).length at hl
        rw [walkParent_word, walkParent_word, List.length_tail, List.length_tail, ha, List.length_append] at hl
        have hpos := List.length_pos_of_ne_nil b.2.1
        change l.length + b.val.length - 1 = b.val.length - 1 at hl
        have := List.length_pos_of_ne_nil hL
        omega
    · have hlast : r.getLast? = some (-f) := by
        have hh : (r.map Neg.neg).getLast? = some f := by
          simpa [joinedPolygon, hr] using hn
        simpa [List.getLast?_map] using congrArg (Option.map Neg.neg) hh
      have hv_nb : Nonbacktracking (r ++ vertexWord u) := hv ▸ vertexWord_nb v
      exact ((mem_prependDirections.mp (outgoing_at_fork hv_nb hlast)).2 f hf) rfl

private def polygons (d n : ℕ) : Finset (List (Site d)) :=
  (nnWords d n).filter SimplePolygon

private theorem mem_polygons {w : List (Site d)} {n : ℕ} :
    w ∈ polygons d n ↔ w.length = n ∧ SimplePolygon w := by
  simp only [polygons, Finset.mem_filter, mem_nnWords]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩

private theorem polygons_card (d n : ℕ) : (polygons d n).card = polygonCount d n := by
  have he : {w : List (Site d) | w.length = n ∧ SimplePolygon w} = ↑(polygons d n) :=
    Set.ext fun _ => mem_polygons.symm
  rw [polygonCount, he, Set.ncard_coe_finset]

private def signedSwap (i j : Fin d) (flip : Bool) : Site d ≃+ Site d where
  toFun x k := if flip then -x (Equiv.swap i j k) else x (Equiv.swap i j k)
  invFun x k := if flip then -x (Equiv.swap i j k) else x (Equiv.swap i j k)
  left_inv x := by cases flip <;> ext k <;> simp
  right_inv x := by cases flip <;> ext k <;> simp
  map_add' x y := by cases flip <;> ext k <;> simp [Pi.add_apply, add_comm]

private theorem signedSwap_unit (i j : Fin d) (flip : Bool) (x : Site d) :
    UnitStep (signedSwap i j flip x) ↔ UnitStep x := by
  have hsum : (∑ k : Fin d, (signedSwap i j flip x k).natAbs) = ∑ k : Fin d, (x k).natAbs := by
    cases flip <;>
      simpa [signedSwap] using (Equiv.sum_comp (Equiv.swap i j) (fun k => (x k).natAbs))
  simp only [UnitStep, spreadAdj, Pi.zero_apply, zero_sub, Int.natAbs_neg, hsum]

private theorem signedSwap_transitive {e f : Site d} (he : UnitStep e) (hf : UnitStep f) :
    ∃ (i j : Fin d) (flip : Bool), signedSwap i j flip e = f := by
  obtain ⟨i, a, ha, rfl⟩ := unitStep_iff_signed.mp he
  obtain ⟨j, b, hb, rfl⟩ := unitStep_iff_signed.mp hf
  have haxis (k : Fin d) : Equiv.swap i j k = i ↔ k = j := by
    calc
      Equiv.swap i j k = i ↔ Equiv.swap i j k = Equiv.swap i j j :=
        iff_of_eq (congrArg (fun t => Equiv.swap i j k = t) (Equiv.swap_apply_right i j).symm)
      _ ↔ k = j := (Equiv.swap i j).injective.eq_iff
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨i, j, false, by ext k; simp [signedSwap, Pi.single_apply, haxis]⟩
  · exact ⟨i, j, true, by ext k; by_cases h : k = j <;> simp [signedSwap, haxis, h]⟩
  · exact ⟨i, j, true, by ext k; by_cases h : k = j <;> simp [signedSwap, haxis, h]⟩
  · exact ⟨i, j, false, by ext k; simp [signedSwap, Pi.single_apply, haxis]⟩

private theorem scanl_map_addEquiv (e : Site d ≃+ Site d) (w : List (Site d)) (z : Site d) :
    (w.map e).scanl (· + ·) (e z) = (w.scanl (· + ·) z).map e := by
  induction w generalizing z with
  | nil => simp
  | cons a w ih => simp only [List.map_cons, List.scanl_cons, ← e.map_add, ih]

private theorem simplePolygon_map_iff (e : Site d ≃+ Site d)
    (he : ∀ a, UnitStep (e a) ↔ UnitStep a) (w : List (Site d)) :
    SimplePolygon (w.map e) ↔ SimplePolygon w := by
  have hn : NearestNeighbour (w.map e) ↔ NearestNeighbour w := by
    simp [NearestNeighbour, List.mem_map, he]
  have hs : (w.map e).sum = 0 ↔ w.sum = 0 := by
    rw [← map_list_sum]
    exact ⟨fun h => e.injective (h.trans e.map_zero.symm), fun h => h ▸ e.map_zero⟩
  have hp : ((w.map e).dropLast.scanl (· + ·) 0).Nodup ↔ (w.dropLast.scanl (· + ·) 0).Nodup := by
    rw [← List.map_dropLast, ← e.map_zero, scanl_map_addEquiv, List.nodup_map_iff e.injective, e.map_zero]
  simp only [SimplePolygon, List.length_map, hn, hs, hp]

private theorem avoidsDirection_map_iff (e : Site d ≃+ Site d) (w : List (Site d)) (a : Site d) :
    avoidsDirection (w.map e) (e a) ↔ avoidsDirection w a := by
  simp only [avoidsDirection, List.head?_map, List.getLast?_map, ← map_neg e a]
  cases w.head? <;> cases w.getLast? <;>
    simp only [Option.map_none, Option.map_some, ne_eq, reduceCtorEq, Option.some.injEq, e.injective.eq_iff]

private def excludedPolygons (d n : ℕ) (e : Site d) : Finset (List (Site d)) :=
  (polygons d n).filter (fun w => ¬ avoidsDirection w e)

private theorem excludedPolygons_card_eq (n : ℕ) {a b : Site d} (ha : UnitStep a) (hb : UnitStep b) :
    (excludedPolygons d n a).card = (excludedPolygons d n b).card := by
  obtain ⟨i, j, flip, h⟩ := signedSwap_transitive ha hb
  let e := signedSwap i j flip
  change e a = b at h
  have hu : ∀ x, UnitStep (e x) ↔ UnitStep x := signedSwap_unit i j flip
  have hiff (w : List (Site d)) : w.map e ∈ excludedPolygons d n b ↔ w ∈ excludedPolygons d n a := by
    rw [← h]
    simp only [excludedPolygons, Finset.mem_filter, mem_polygons, List.length_map,
      simplePolygon_map_iff e hu, avoidsDirection_map_iff]
  apply Finset.card_bij (fun w _ => w.map e)
  · exact fun w hw => (hiff w).mpr hw
  · intro v _ w _ hvw
    exact (List.map_injective_iff.mpr e.injective) hvw
  · intro w hw
    have hew : (w.map e.symm).map e = w := by simp [List.map_map, Function.comp_def]
    exact ⟨w.map e.symm, (hiff _).mp (hew.symm ▸ hw), hew⟩

private theorem forbidden_directions (w : List (Site d)) (hw : SimplePolygon w) :
    ((unitSteps d).filter (fun e => ¬ avoidsDirection w e)).card = 2 := by
  have hn : w ≠ [] := List.ne_nil_of_length_pos (by have := hw.1; omega)
  obtain ⟨a, pre, ha⟩ := List.exists_cons_of_ne_nil hn
  let b := w.getLast hn
  have hb : w = w.dropLast ++ [b] := (List.dropLast_append_getLast hn).symm
  have hhead : w.head? = some a := by simp [ha]
  have hlast : w.getLast? = some b := by rw [hb]; simp
  have hdist : a ≠ -b := fun h => polygon_join hw hhead hlast (by simp [h])
  have hs : (unitSteps d).filter (fun e => ¬ avoidsDirection w e) = {a, -b} := by
    have hau : UnitStep a := hw.2.1 _ (by simp [ha])
    have hbu : UnitStep (-b) := unitStep_neg (hw.2.1 _ (by rw [hb]; simp))
    ext e
    simp only [Finset.mem_filter, mem_unitSteps, avoidsDirection, hhead, hlast, Option.some.injEq,
      Finset.mem_insert, Finset.mem_singleton, not_and_or, not_ne_iff]
    have he : b = -e ↔ e = -b := by constructor <;> intro hh <;> simp [hh]
    rw [he]
    exact ⟨fun hh => hh.2.imp Eq.symm id,
      fun hh => ⟨hh.elim (fun h => h ▸ hau) (fun h => h ▸ hbu), hh.imp Eq.symm id⟩⟩
  rw [hs, Finset.card_insert_of_notMem (by simpa using hdist), Finset.card_singleton]

private theorem allowedPolygons_card (n : ℕ) (u : Option (Attempt dd)) :
    (((polygons dd n).filter (allowedPolygon u)).card : ℝ) =
      (if u = none then 1 else 18 / 20) * polygonCount dd n := by
  cases u with
  | none =>
    have hfilter : (polygons dd n).filter (allowedPolygon none) = polygons dd n :=
      Finset.filter_eq_self.mpr fun w _ e he => by simp [vertexWord] at he
    simp [hfilter, polygons_card]
  | some a =>
    let e := -(a.val.head a.2.1)
    have he : UnitStep e := unitStep_neg (a.2.2.1 _ (List.head_mem a.2.1))
    have href (w : List (Site dd)) : allowedPolygon (some a) w ↔ avoidsDirection w e := by
      have hh := List.head?_eq_some_head a.2.1
      simp [allowedPolygon, vertexWord, e, hh]
    have hcount : ∑ f ∈ unitSteps dd, (excludedPolygons dd n f).card = 2 * (polygons dd n).card := by
      trans ∑ w ∈ polygons dd n, ((unitSteps dd).filter (fun f => ¬ avoidsDirection w f)).card
      · simp only [excludedPolygons, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      · rw [Finset.sum_congr rfl (fun w hw => forbidden_directions w (mem_polygons.mp hw).2)]
        simp [Nat.mul_comm]
    have hex : 20 * (excludedPolygons dd n e).card = 2 * (polygons dd n).card := by
      rw [Finset.sum_congr rfl (fun f hf => excludedPolygons_card_eq n (mem_unitSteps.mp hf) he)] at hcount
      simpa [card_unitSteps, dd] using hcount
    have hcompl := Finset.card_filter_add_card_filter_not (s := polygons dd n) (p := fun w => avoidsDirection w e)
    change ((polygons dd n).filter (fun w => avoidsDirection w e)).card + (excludedPolygons dd n e).card = _ at hcompl
    have hcompl' := congrArg (fun t : ℕ => (t : ℝ)) hcompl
    have hex' := congrArg (fun t : ℕ => (t : ℝ)) hex
    push_cast at hcompl' hex'
    simp only [href, reduceCtorEq, ite_false, ← polygons_card]
    linarith

private def reversePolygon (w : List (Site d)) : List (Site d) := w.reverse.map Neg.neg

private theorem reversePolygon_involutive : Function.Involutive (reversePolygon (d := d)) := by
  intro w
  simp [reversePolygon, ← List.map_reverse, List.map_map]

private theorem reversePolygon_simple {w : List (Site d)} (h : SimplePolygon w) :
    SimplePolygon (reversePolygon w) := by
  refine ⟨by simpa [reversePolygon] using h.1, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact unitStep_neg (h.2.1 b (List.mem_reverse.mp hb))
  · simp [reversePolygon, sum_neg_steps, h.2.2.1]
  · let row := w.scanl (· + ·) 0
    have hn : w ≠ [] := List.ne_nil_of_length_pos (by have := h.1; omega)
    have hrev : (reversePolygon w).scanl (· + ·) 0 = row.reverse := by
      have hL := scan_left_arm w.reverse 0
      have hR := scan_right_arm w.reverse 0
      simp only [List.reverse_reverse] at hL
      rw [List.sum_reverse, h.2.2.1, add_zero] at hR
      change (w.reverse.map Neg.neg).scanl (· + ·) 0 = (w.scanl (· + ·) 0).reverse
      rw [hR, hL, ← List.map_reverse, List.reverse_reverse]
    have he : row[0]? = row.getLast? := by
      simp [row, List.getLast?_scanl, foldl_add_sum, h.2.2.1]
    have hnodup : row.dropLast.Nodup := by
      rw [scanl_dropLast w hn]
      exact h.2.2.2
    rw [← scanl_dropLast _ (by simpa [reversePolygon] using hn), hrev, List.dropLast_reverse, List.nodup_reverse]
    exact (List.nodup_tail_reverse row he).mp (by simpa using hnodup)

private theorem allowedPolygon_reverse (u : Option (Attempt d)) (w : List (Site d)) :
    allowedPolygon u (reversePolygon w) ↔ allowedPolygon u w := by
  have hr a : avoidsDirection (reversePolygon w) a ↔ avoidsDirection w a := by
    simp only [avoidsDirection, reversePolygon, List.head?_map, List.getLast?_map, List.head?_reverse,
      List.getLast?_reverse]
    cases w.head? <;> cases w.getLast? <;> simp [neg_eq_iff_eq_neg, and_comm]
  simp [allowedPolygon, hr]

private def splitLeft (w : List (Site d)) (j : ℕ) : List (Site d) := (w.take (w.length - j)).reverse

private def splitRight (w : List (Site d)) (j : ℕ) : List (Site d) := (w.drop (w.length - j)).map Neg.neg

private theorem joined_split (w : List (Site d)) (j : ℕ) : joinedPolygon (splitLeft w j) (splitRight w j) = w := by
  simp [joinedPolygon, splitLeft, splitRight, List.map_map]

private theorem split_joined (l r : List (Site d)) :
    splitLeft (joinedPolygon l r) r.length = l ∧ splitRight (joinedPolygon l r) r.length = r := by
  simp [joinedPolygon, splitLeft, splitRight, List.map_map]

private theorem split_lengths (w : List (Site d)) {j : ℕ} (hj : j ≤ w.length) :
    (splitLeft w j).length = w.length - j ∧ (splitRight w j).length = j := by
  simp [splitLeft, splitRight, Nat.sub_sub_self hj]

private theorem reverse_equal_split (w : List (Site d)) (m : ℕ) (h : w.length = m + m) :
    splitLeft (reversePolygon w) m = splitRight w m ∧ splitRight (reversePolygon w) m = splitLeft w m := by
  have he : w.length - m = m := by omega
  simp only [splitLeft, splitRight, reversePolygon, List.length_map, List.length_reverse, he,
    ← List.map_take, ← List.map_drop, List.take_reverse, List.drop_reverse, ← List.map_reverse,
    List.reverse_reverse, List.map_map, Function.comp_def, neg_neg, List.map_id', and_self]

private theorem swapped_charges_disjoint (p : unitInterval) (u : Option (Attempt d)) (l r : List (Site d)) :
    Disjoint (armCharge p u l r) (armCharge p u r l) := by
  refine Set.disjoint_left.mpr fun ω h h' => ?_
  obtain ⟨_, a, _, ha, _, hra, _⟩ := h
  obtain ⟨_, _, v, _, hv, _, hret⟩ := h'
  have he : v = some a := vertexWord_injective (hv.trans ha.symm)
  exact Set.disjoint_left.mp (coinOpenAttempt_partition p a).2 ((coinRetained_some ..).mp (he ▸ hret)) hra

private theorem swapped_charges_measure_le (p : unitInterval) (u : Option (Attempt d))
    (l r : List (Site d)) (h : SimplePolygon (joinedPolygon l r)) :
    labelLaw (Attempt d) (armCharge p u l r) + labelLaw (Attempt d) (armCharge p u r l) ≤
      labelLaw (Attempt d) {ω | coinRetained p ω u} * (ENNReal.ofReal (p : ℝ)) ^ (l.length + r.length) := by
  rw [← measure_union (swapped_charges_disjoint p u l r) (measurableSet_armCharge p u r l),
    ← openArmWords_mass p u l r]
  apply wordTest_measure_le p u _ _ (openArmWords_nodup u (polygon_fork h)) (openArmWords_fresh u)
  · rintro ω (hw | hw) <;> exact hw.1
  · intro ω hw q hq
    rcases hw with hw | hw
    · exact armCharge_open_words hw q hq
    · exact armCharge_open_words hw q (by simpa [List.mem_append, or_comm] using hq)

private abbrev AllowedWord (d : ℕ) (u : Option (Attempt d)) (n : ℕ) :=
  ↥((polygons d n).filter (allowedPolygon u))

private theorem allowedWord_info {u : Option (Attempt d)} {n : ℕ} (w : AllowedWord d u n) :
    w.val.length = n ∧ SimplePolygon w.val ∧ allowedPolygon u w.val :=
  ⟨(mem_polygons.mp (Finset.mem_filter.mp w.2).1).1, (mem_polygons.mp (Finset.mem_filter.mp w.2).1).2,
    (Finset.mem_filter.mp w.2).2⟩

private def reversalEquiv (u : Option (Attempt d)) (n : ℕ) : AllowedWord d u n ≃ AllowedWord d u n :=
  Function.Involutive.toPerm (fun w =>
    ⟨reversePolygon w.val, Finset.mem_filter.mpr ⟨mem_polygons.mpr
      ⟨by simpa [reversePolygon] using (allowedWord_info w).1, reversePolygon_simple (allowedWord_info w).2.1⟩,
      (allowedPolygon_reverse u w.val).mpr (allowedWord_info w).2.2⟩⟩)
    (fun w => Subtype.ext (reversePolygon_involutive w.val))

private abbrev SplitIndex (n : ℕ) := Fin (n / 2 + 1)

private def splitEvent (p : unitInterval) {u : Option (Attempt d)} {n : ℕ}
    (w : AllowedWord d u n) (j : SplitIndex n) : Set (CoinConfig d) :=
  armCharge p u (splitLeft w.val j.val) (splitRight w.val j.val)

private theorem middle_split_measure_le (p : unitInterval) (u : Option (Attempt d)) (n : ℕ)
    (h : n = n / 2 + n / 2) (j : SplitIndex n) (hj : j.val = n / 2) :
    (∑' w : AllowedWord d u n, labelLaw (Attempt d) (splitEvent p w j)) ≤
      labelLaw (Attempt d) {ω | coinRetained p ω u} * (Fintype.card (AllowedWord d u n) : ℝ≥0∞) *
        (ENNReal.ofReal (p : ℝ) ^ n * ENNReal.ofReal (1 / 2)) := by
  let μ := labelLaw (Attempt d)
  let f (w : AllowedWord d u n) := μ (splitEvent p w j)
  let mass := μ {ω | coinRetained p ω u}
  let P := ENNReal.ofReal (p : ℝ)
  have hp (w : AllowedWord d u n) : f w + f (reversalEquiv u n w) ≤ mass * P ^ n := by
    have hw := allowedWord_info w
    have hs := reverse_equal_split w.val j.val (by omega)
    have hl := split_lengths w.val (show j.val ≤ w.val.length by omega)
    have he : (splitLeft w.val j.val).length + (splitRight w.val j.val).length = n := by omega
    have hpoly : SimplePolygon (joinedPolygon (splitLeft w.val j.val) (splitRight w.val j.val)) :=
      (joined_split w.val j.val).symm ▸ hw.2.1
    change μ (armCharge p u (splitLeft w.val j.val) (splitRight w.val j.val)) +
      μ (armCharge p u (splitLeft (reversePolygon w.val) j.val) (splitRight (reversePolygon w.val) j.val)) ≤ _
    rw [hs.1, hs.2]
    exact (swapped_charges_measure_le p u _ _ hpoly).trans_eq (by rw [he])
  have ht := ENNReal.tsum_le_tsum hp
  rw [ENNReal.tsum_add, (reversalEquiv u n).tsum_eq f] at ht
  have hh : ENNReal.ofReal (1 / 2) * (2 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  change (∑' w, f w) ≤ mass * (Fintype.card (AllowedWord d u n) : ℝ≥0∞) * (P ^ n * ENNReal.ofReal (1 / 2))
  calc
    _ = ENNReal.ofReal (1 / 2) * ((∑' w, f w) + ∑' w, f w) := by rw [← two_mul, ← mul_assoc, hh, one_mul]
    _ ≤ ENNReal.ofReal (1 / 2) * (∑' _ : AllowedWord d u n, mass * P ^ n) := by gcongr
    _ = _ := by simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_left_comm, mul_assoc, mul_comm]

private def splitWeight (p : ℝ) (m j : ℕ) : ℝ :=
  if j = m then 1 / 2 else if j + 1 = m then 1 else 1 - p

private theorem splitWeight_nonneg (p : unitInterval) (m j : ℕ) : 0 ≤ splitWeight p m j := by
  have hp := p.2.2
  unfold splitWeight
  split_ifs <;> linarith

private theorem sum_splitWeight (p : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    ∑ j : Fin (m + 1), splitWeight p m j.val = polygonWeight p (m + m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + k = k + 2 by omega, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  have hs : ∑ j : Fin (k + 1), splitWeight p (k + 2) j.val = (k + 1 : ℝ) * (1 - p) := by
    rw [Finset.sum_congr rfl (fun (j : Fin (k + 1)) _ => show splitWeight p (k + 2) j.val = 1 - p by
      have h := j.isLt
      rw [splitWeight, ite_eq_right (show j.val ≠ k + 2 by omega),
        ite_eq_right (show j.val + 1 ≠ k + 2 by omega)])]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hs]
  simp [splitWeight, polygonWeight]
  ring

private theorem polygonWeight_nonneg (p : unitInterval) (n : ℕ) : 0 ≤ polygonWeight (p : ℝ) n := by
  have hp : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have h : polygonWeight (p : ℝ) n = (n : ℝ) / 2 * (1 - (p : ℝ)) + 1 / 2 + (p : ℝ) := by
    unfold polygonWeight
    ring
  rw [h]
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hp) (by norm_num)) p.2.1

private theorem split_measure_le (p : unitInterval) (u : Option (Attempt d)) (n : ℕ)
    (h : n = n / 2 + n / 2) (j : SplitIndex n) :
    (∑' w : AllowedWord d u n, labelLaw (Attempt d) (splitEvent p w j)) ≤
      labelLaw (Attempt d) {ω | coinRetained p ω u} * (Fintype.card (AllowedWord d u n) : ℝ≥0∞) *
        (ENNReal.ofReal (p : ℝ) ^ n * ENNReal.ofReal (splitWeight p (n / 2) j.val)) := by
  by_cases hj : j.val = n / 2
  · simpa [splitWeight, hj] using middle_split_measure_le p u n h j hj
  let μ := labelLaw (Attempt d)
  let mass := μ {ω | coinRetained p ω u}
  let P := ENNReal.ofReal (p : ℝ)
  have hJ := j.isLt
  have hp (w : AllowedWord d u n) : μ (splitEvent p w j) ≤
      mass * (P ^ n * ENNReal.ofReal (splitWeight p (n / 2) j.val)) := by
    have hw := allowedWord_info w
    have hl := split_lengths w.val (show j.val ≤ w.val.length by omega)
    have he : (splitLeft w.val j.val).length + (splitRight w.val j.val).length = n := by omega
    have hpoly : SimplePolygon (joinedPolygon (splitLeft w.val j.val) (splitRight w.val j.val)) :=
      (joined_split w.val j.val).symm ▸ hw.2.1
    have hbound := armCharge_measure_le p u _ _ hpoly
    rw [he, hl.1, hl.2, hw.1] at hbound
    change μ (splitEvent p w j) ≤ mass *
      (P ^ n * (if j.val + 4 ≤ n - j.val then 1 - P else 1)) at hbound
    by_cases hnear : j.val + 1 = n / 2
    · have hnot : ¬ j.val + 4 ≤ n - j.val := by omega
      simpa only [splitWeight, hj, hnear, ite_true, ite_false, hnot, ENNReal.ofReal_one] using hbound
    · have hlong : j.val + 4 ≤ n - j.val := by omega
      rw [splitWeight, ite_eq_right hj, ite_eq_right hnear, ENNReal.ofReal_sub 1 p.2.1, ENNReal.ofReal_one]
      simpa only [hlong, ite_true] using hbound
  refine (ENNReal.tsum_le_tsum hp).trans_eq ?_
  simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul, P, mass, μ, mul_comm, mul_left_comm, mul_assoc]

private theorem degree_charge_le (p : unitInterval) (u : Option (Attempt d)) (n : ℕ) :
    (∑' j : SplitIndex n, ∑' w : AllowedWord d u n, labelLaw (Attempt d) (splitEvent p w j)) ≤
      labelLaw (Attempt d) {ω | coinRetained p ω u} * (Fintype.card (AllowedWord d u n) : ℝ≥0∞) *
        (ENNReal.ofReal (p : ℝ) ^ n * ENNReal.ofReal (polygonWeight p n)) := by
  rcases isEmpty_or_nonempty (AllowedWord d u n) with hn | hw
  · let : IsEmpty (AllowedWord d u n) := hn
    simp [tsum_fintype]
  · obtain ⟨w⟩ := hw
    have hw := allowedWord_info w
    have h₄ : 4 ≤ n := hw.1 ▸ hw.2.1.1
    obtain ⟨m, hm⟩ := even_closed_word hw.2.1.2.1 hw.2.1.2.2.1
    have h : n = n / 2 + n / 2 := by omega
    refine (ENNReal.tsum_le_tsum (split_measure_le p u n h)).trans_eq ?_
    simp only [← mul_assoc, ENNReal.tsum_mul_left]
    rw [tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => splitWeight_nonneg p _ _),
      sum_splitWeight p (n / 2) (by omega), ← h]

private abbrev ChargeIndex (d : ℕ) := Σ u : Option (Attempt d), Σ n : ℕ, SplitIndex n × AllowedWord d u n

private def chargeLeftWord (t : ChargeIndex d) : List (Site d) :=
  splitLeft t.2.2.2.val t.2.2.1.val ++ vertexWord t.1

private def indexedCharge (p : unitInterval) (t : ChargeIndex d) : Set (CoinConfig d) :=
  splitEvent p t.2.2.2 t.2.2.1

private theorem rejection_sub_charge_union (p : unitInterval) (a : Attempt d) :
    {ω | coinRejected p ω a} ⊆ ⋃ t : {t : ChargeIndex d // chargeLeftWord t = a.val}, indexedCharge p t.val := by
  intro ω h
  obtain ⟨u, v, l, r, hu, hv, hl, hr, hle, hpoly⟩ := rejection_polygon h
  let w := joinedPolygon l r
  let n := w.length
  have hE : ω ∈ armCharge p u l r := ⟨hu, a, v, hl, hr, h, hv⟩
  let w' : AllowedWord d u n := ⟨w, Finset.mem_filter.mpr ⟨mem_polygons.mpr ⟨rfl, hpoly⟩,
    armCharge_allowed hE hpoly hle⟩⟩
  let j : SplitIndex n := ⟨r.length, by
    change r.length < (joinedPolygon l r).length / 2 + 1
    simp only [joinedPolygon, List.length_append, List.length_reverse, List.length_map]
    omega⟩
  refine mem_iUnion.mpr ⟨⟨⟨u, n, j, w'⟩, ?_⟩, ?_⟩
  · change splitLeft w r.length ++ vertexWord u = a.val
    exact (congrArg (· ++ vertexWord u) (split_joined l r).1).trans hl.symm
  · change ω ∈ armCharge p u (splitLeft w r.length) (splitRight w r.length)
    rwa [(split_joined l r).1, (split_joined l r).2]

private theorem rejection_sum_le_charges (p : unitInterval) :
    (∑' a : Attempt d, labelLaw (Attempt d) {ω | coinRejected p ω a}) ≤
      ∑' t : ChargeIndex d, labelLaw (Attempt d) (indexedCharge p t) := by
  let μ := labelLaw (Attempt d)
  let mass (t : ChargeIndex d) := μ (indexedCharge p t)
  let f (a : Attempt d) (t : ChargeIndex d) := if chargeLeftWord t = a.val then mass t else 0
  have hbound (a : Attempt d) : μ {ω | coinRejected p ω a} ≤ ∑' t, f a t := by
    have h := (measure_mono (μ := μ) (rejection_sub_charge_union p a)).trans (measure_iUnion_le _)
    refine h.trans_eq ?_
    exact (tsum_subtype {t | chargeLeftWord t = a.val} mass).trans (tsum_congr fun t => by
      by_cases ht : chargeLeftWord t = a.val <;> simp [f, ht])
  have hone (t : ChargeIndex d) : (∑' a, f a t) ≤ mass t := by
    by_cases ht : ∃ a : Attempt d, chargeLeftWord t = a.val
    · obtain ⟨a, ha⟩ := ht
      have he (b : Attempt d) : chargeLeftWord t = b.val ↔ b = a := by rw [ha, Subtype.ext_iff, eq_comm]
      simp [f, he]
    · have he (b : Attempt d) : chargeLeftWord t ≠ b.val := fun h => ht ⟨b, h⟩
      simp [f, he]
  exact (ENNReal.tsum_le_tsum hbound).trans (ENNReal.tsum_comm.trans_le (ENNReal.tsum_le_tsum hone))

/-- [PROVED] The rejection charge bound of [8, §3] for the actual tree-coin expectation. -/
theorem coin_charge_bound (p : unitInterval) (hτ : Summable (tau (p : ℝ)))
    (hpoly : Summable (polygonTerm dd (p : ℝ))) :
    (∫⁻ ω, rejectionCount (d := dd) p ω ∂labelLaw (Attempt dd)).toReal ≤
      polygonBudget dd (p : ℝ) + (18 / 20) * polygonBudget dd (p : ℝ) * (chi (p : ℝ) - 1) := by
  let μ := labelLaw (Attempt dd)
  let A := ∑' a : Attempt dd, μ {ω | coinAccepted p ω a}
  let M := ENNReal.ofReal (polygonBudget dd (p : ℝ))
  let ρ (u : Option (Attempt dd)) : ℝ := if u = none then 1 else 18 / 20
  let R := ∑' a : Attempt dd, μ {ω | coinRejected p ω a}
  have hρ (u : Option (Attempt dd)) : 0 ≤ ρ u := by cases u <;> norm_num [ρ]
  have hterm (n : ℕ) : 0 ≤ polygonTerm dd (p : ℝ) n := by
    exact mul_nonneg (mul_nonneg (polygonWeight_nonneg p n) (Nat.cast_nonneg _)) (pow_nonneg p.2.1 _)
  have hB : 0 ≤ polygonBudget dd (p : ℝ) := tsum_nonneg hterm
  have hseries : (∑' n, ENNReal.ofReal (polygonTerm dd (p : ℝ) n)) = M :=
    (ENNReal.ofReal_tsum_of_nonneg hterm hpoly).symm
  have hcount (u : Option (Attempt dd)) (n : ℕ) : (Fintype.card (AllowedWord dd u n) : ℝ≥0∞) =
      ENNReal.ofReal (ρ u) * ENNReal.ofReal (polygonCount dd n : ℝ) := by
    rw [← ENNReal.ofReal_mul (hρ u), ← allowedPolygons_card n u, ENNReal.ofReal_natCast, Fintype.card_coe]
  have hdegree (u : Option (Attempt dd)) (n : ℕ) :
      (∑' j : SplitIndex n, ∑' w : AllowedWord dd u n, μ (splitEvent p w j)) ≤
        μ {ω | coinRetained p ω u} * ENNReal.ofReal (ρ u) * ENNReal.ofReal (polygonTerm dd (p : ℝ) n) := by
    refine (degree_charge_le p u n).trans_eq ?_
    rw [hcount, polygonTerm, ENNReal.ofReal_mul (mul_nonneg (polygonWeight_nonneg p n) (Nat.cast_nonneg _)),
      ENNReal.ofReal_mul (polygonWeight_nonneg p n), ENNReal.ofReal_pow p.2.1]
    ac_rfl
  have hmain : R ≤ M + ENNReal.ofReal (18 / 20) * M * A := by
    refine (rejection_sum_le_charges p).trans ?_
    change (∑' t : ChargeIndex dd, μ (indexedCharge p t)) ≤ _
    rw [ENNReal.tsum_sigma (fun u t => μ (indexedCharge p ⟨u, t⟩))]
    have hs (u : Option (Attempt dd)) :
        (∑' t : Σ n : ℕ, SplitIndex n × AllowedWord dd u n, μ (indexedCharge p ⟨u, t⟩)) ≤
          μ {ω | coinRetained p ω u} * ENNReal.ofReal (ρ u) * M := by
      rw [ENNReal.tsum_sigma (fun n t => μ (indexedCharge p ⟨u, n, t⟩))]
      simp only [ENNReal.tsum_prod', indexedCharge]
      rw [← hseries, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum (hdegree u)
    refine (ENNReal.tsum_le_tsum hs).trans_eq ?_
    rw [tsum_option_ennreal]
    simp only [ρ, coinRetained_none, Set.ofPred_true, measure_univ, ite_true, reduceCtorEq, ite_false,
      ENNReal.ofReal_one, one_mul, coinRetained_some]
    simp_rw [mul_assoc, mul_comm _ (ENNReal.ofReal (18 / 20) * M), ENNReal.tsum_mul_left, A]
    ac_rfl
  obtain ⟨hA, hreal⟩ := nonroot_retained_mean p hτ
  change A ≠ ∞ at hA
  change A.toReal = chi (p : ℝ) - 1 at hreal
  rw [lintegral_rejectionCount]
  have hfin : M + ENNReal.ofReal (18 / 20) * M * A ≠ ∞ := by finiteness
  have hR := ENNReal.toReal_mono hfin hmain
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hR
  simp only [ENNReal.toReal_mul, M, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 18 / 20)] at hR
  rw [hreal] at hR
  exact hR

end RejectionCharges

section PolygonBudgetProof

open scoped ENNReal

private theorem polygon_cyclic {d : ℕ} {w : List (Site d)} (hw : SimplePolygon w) :
    CyclicallyNonbacktracking w :=
  ⟨⟨hw.2.1, SimplePolygon.avoidsReturn hw (by decide) (by have := hw.1; omega)⟩,
    fun _ _ ha hb he => polygon_join hw ha hb (by simpa using congrArg Neg.neg he.symm)⟩

private theorem polygon_preceding_directions {d : ℕ} {initial : Site d} (hI : UnitStep initial)
    {w : List (Site d)} (hw : SimplePolygon w) (i : Fin w.length) :
    let history := preceding true w i
    let A := -history.headD (-initial)
    UnitStep A ∧ ∀ b, thirdBack history = some b → UnitStep b ∧ Perpendicular A b := by
  let history := preceding true w i
  have hnn : NearestNeighbour history := by
    intro a ha
    change a ∈ (w ++ w.take i).reverse at ha
    rcases List.mem_append.mp (List.mem_reverse.mp ha) with h | h
    · exact hw.2.1 a h
    · exact hw.2.1 a (List.mem_of_mem_take h)
  have hc : history.IsChain (fun a b => a ≠ -b) := by
    change (w ++ w.take i).reverse.IsChain _
    rw [List.isChain_reverse]
    have h := avoidsReturn_two_iff.mp (polygon_cyclic hw).1.2
    have happ : (w ++ w.take i).IsChain (fun a b => a ≠ -b) := by
      refine List.isChain_append.mpr ⟨h, h.take _, ?_⟩
      intro a ha b hb
      change w.getLast? = some a at ha
      change (w.take i).head? = some b at hb
      rw [List.head?_take] at hb
      split at hb
      · simp at hb
      · exact polygon_join hw hb ha
    exact happ.imp (fun _ _ hab he => hab (by simpa using congrArg Neg.neg he.symm))
  exact history_directions hI hnn hc

private def cyclicWords (d n : ℕ) : Finset (List (Site d)) :=
  (nbEnding n (0 : Site d)).filter fun w => 0 < n ∧ CyclicallyNonbacktracking w

private theorem mem_cyclicWords {d n : ℕ} {w : List (Site d)} :
    w ∈ cyclicWords d n ↔ w.length = n ∧ 0 < n ∧ w.sum = 0 ∧ CyclicallyNonbacktracking w := by
  simp only [cyclicWords, Finset.mem_filter, mem_nbEnding]
  exact ⟨fun h => ⟨h.1.1, h.2.1, h.1.2.1, h.2.2⟩,
    fun h => ⟨⟨h.1, h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2⟩⟩

private theorem cyclicWords_card (d n : ℕ) : (cyclicWords d n).card = cyclicCount d n := by
  have h : {w : List (Site d) | w.length = n ∧ 0 < n ∧ w.sum = 0 ∧
      CyclicallyNonbacktracking w} = ↑(cyclicWords d n) := Set.ext fun _ => mem_cyclicWords.symm
  rw [cyclicCount, h, Set.ncard_coe_finset]

private theorem cyclicCount_le_nbCount (d n : ℕ) : cyclicCount d n ≤ nbCount n (0 : Site d) := by
  rw [← cyclicWords_card, nbCount_eq_card]
  exact Finset.card_filter_le _ _

private theorem polygonCount_eq_zero_of_short {d n : ℕ} (hn : n < 4) : polygonCount d n = 0 := by
  rw [← polygons_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hlen, h, _⟩ := mem_polygons.mp hw
  omega

private theorem polygonCount_eq_zero_of_odd {d n : ℕ} (hn : ¬ Even n) : polygonCount d n = 0 := by
  rw [← polygons_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨rfl, h⟩ := mem_polygons.mp hw
  exact hn (even_closed_word h.2.1 h.2.2.1)

private theorem cyclicCount_zero_of_odd {d n : ℕ} (hn : ¬ Even n) : cyclicCount d n = 0 := by
  rw [← cyclicWords_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨rfl, _, hs, hc⟩ := mem_cyclicWords.mp hw
  exact hn (even_closed_word hc.1.1 hs)

private def polygonInitial : Site dd := Pi.single 0 1

private theorem polygonInitial_unit : UnitStep polygonInitial :=
  unitStep_iff_signed.mpr ⟨0, 1, Or.inl rfl, rfl⟩

private abbrev PolygonSquares (w : List (Site dd)) (i : Fin w.length) :=
  let h := preceding true w i
  SquareLists (-h.headD (-polygonInitial)) (thirdBack h) (w.get i)

private abbrev LongPolygons := Σ n : ℕ, {w // w ∈ polygons dd (n + 11)}

private abbrev LongCyclicWords := Σ n : ℕ, {w // w ∈ cyclicWords dd (n + 11)}

private abbrev DecoratedPolygons := Σ w : LongPolygons, (i : Fin w.2.1.length) → PolygonSquares w.2.1 i

private def polygonData (z : DecoratedPolygons) : Decoration dd :=
  ⟨z.1.2.1, fun i => (z.2 i).1⟩

private theorem polygonData_allowed (z : DecoratedPolygons) : AllowedDecoration polygonInitial true (polygonData z) := by
  have hw := mem_polygons.mp z.1.2.2
  have hl : 6 ≤ z.1.2.1.length := by omega
  exact ⟨⟨hw.2, hl⟩, fun i => (z.2 i).2⟩

private theorem decorate_polygon_length (z : DecoratedPolygons) :
    (decorate (polygonData z)).length = z.1.1 + 11 + 4 * (∑ i, (z.2 i).1.length) := by
  rw [((decoder_correct polygonInitial polygonInitial_unit true).1 _ (polygonData_allowed z)).2.2.1]
  change z.1.2.1.length + 4 * (∑ i, (z.2 i).1.length) = _
  exact congrArg (fun n => n + 4 * (∑ i, (z.2 i).1.length)) (mem_polygons.mp z.1.2.2).1

private def decoratedPolygon (z : DecoratedPolygons) : LongCyclicWords := by
  let v := decorate (polygonData z)
  have hd := (decoder_correct polygonInitial polygonInitial_unit true).1 _ (polygonData_allowed z)
  have hw := mem_polygons.mp z.1.2.2
  have hl := decorate_polygon_length z
  exact ⟨v.length - 11, v, mem_cyclicWords.mpr ⟨by dsimp [v]; omega,
    by dsimp [v]; omega, hd.2.1.trans hw.2.2.2.1, hd.2.2.2⟩⟩

private theorem decoratedPolygon_injective : Function.Injective decoratedPolygon := by
  rintro ⟨⟨n, w⟩, a⟩ ⟨⟨m, v⟩, b⟩ he
  have heq : decorate (polygonData ⟨⟨n, w⟩, a⟩) = decorate (polygonData ⟨⟨m, v⟩, b⟩) :=
    congrArg (fun z : LongCyclicWords => z.2.1) he
  have hd := (decoder_correct polygonInitial polygonInitial_unit true).2
    (polygonData_allowed ⟨⟨n, w⟩, a⟩) (polygonData_allowed ⟨⟨m, v⟩, b⟩) heq
  have hw : w.1 = v.1 := congrArg Sigma.fst hd
  have hlen := congrArg List.length hw
  rw [(mem_polygons.mp w.2).1, (mem_polygons.mp v.2).1] at hlen
  have hnm : n = m := by omega
  subst m
  have hsub : w = v := Subtype.ext hw
  subst v
  congr
  funext i
  exact Subtype.ext (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp hd).2) i)

private theorem polygon_site_mass {w : List (Site dd)} (hw : SimplePolygon w) (i : Fin w.length) :
    ENNReal.ofReal (19 * pStar) ≤ ∑' qs : PolygonSquares w i, qWeight ^ (4 * qs.1.length) := by
  let A := -(preceding true w i).headD (-polygonInitial)
  let B := thirdBack (preceding true w i)
  let u := w.get i
  have hu : UnitStep u := hw.2.1 _ (List.get_mem _ _)
  have hd := polygon_preceding_directions polygonInitial_unit hw i
  have hb := ((square_choice_bounds_proved A u hd.1 hu).2 B hd.2).2
  change _ ≤ ∑' qs : SquareLists A B u, _
  rw [square_lists_tsum A B u hb.1]
  apply ENNReal.ofReal_le_ofReal (le_trans ?_ hb.2)
  cases B <;> norm_num [pStar, branching]

private theorem polygon_decoration_mass (g : ℕ → ℝ) (hm : Monotone g)
    (w : LongPolygons) :
    ENNReal.ofReal (g (w.1 + 11)) * (ENNReal.ofReal pStar) ^ (w.1 + 11) ≤
      ∑' v : (i : Fin w.2.1.length) → PolygonSquares w.2.1 i,
        ENNReal.ofReal (g ((decoratedPolygon ⟨w, v⟩).1 + 11)) *
          qWeight ^ ((decoratedPolygon ⟨w, v⟩).1 + 11) := by
  have hlen (v : (i : Fin w.2.1.length) → PolygonSquares w.2.1 i) :
      (decoratedPolygon ⟨w, v⟩).1 + 11 = w.1 + 11 + 4 * (∑ i, (v i).1.length) :=
    (mem_cyclicWords.mp (decoratedPolygon ⟨w, v⟩).2.2).1.symm.trans (decorate_polygon_length _)
  have hw := mem_polygons.mp w.2.2
  calc
    _ = ENNReal.ofReal (g (w.1 + 11)) * qWeight ^ (w.1 + 11) *
          ∏ i : Fin w.2.1.length, ENNReal.ofReal (19 * pStar) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hw.1, mul_assoc, ← mul_pow]
        congr 1
        rw [qWeight, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 19)]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (g (w.1 + 11)) * qWeight ^ (w.1 + 11) *
          ∏ i : Fin w.2.1.length, ∑' qs : PolygonSquares w.2.1 i, qWeight ^ (4 * qs.1.length) :=
        by gcongr; exact polygon_site_mass hw.2 _
    _ = ∑' v : (i : Fin w.2.1.length) → PolygonSquares w.2.1 i,
          ENNReal.ofReal (g (w.1 + 11)) * qWeight ^ ((decoratedPolygon ⟨w, v⟩).1 + 11) := by
        rw [← tsum_fin_product, ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro v
        rw [hlen v, pow_add _ (w.1 + 11), Finset.mul_sum, Finset.prod_pow_eq_pow_sum, mul_assoc]
    _ ≤ _ := ENNReal.tsum_le_tsum fun v => by
      gcongr
      apply hm
      rw [hlen]
      omega

private theorem long_polygon_comparison (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hm : Monotone g) :
    (∑' n : ℕ, ENNReal.ofReal (g (n + 11) * polygonCount dd (n + 11) * pStar ^ (n + 11))) ≤
      ∑' n : ℕ, ENNReal.ofReal (g (n + 11) * cyclicCount dd (n + 11) * (1 / 19) ^ (n + 11)) := by
  have h (n : ℕ) (c : ℕ) (p : ℝ) (hp : 0 ≤ p) :
      ENNReal.ofReal (g (n + 11) * c * p ^ (n + 11)) =
        c * (ENNReal.ofReal (g (n + 11)) * (ENNReal.ofReal p) ^ (n + 11)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (hg _) (Nat.cast_nonneg _)),
      ENNReal.ofReal_mul (hg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hp]
    ac_rfl
  calc
    _ = ∑' w : LongPolygons, ENNReal.ofReal (g (w.1 + 11)) *
          (ENNReal.ofReal pStar) ^ (w.1 + 11) := by
        rw [ENNReal.tsum_sigma']
        apply tsum_congr
        intro n
        rw [h n _ _ (by norm_num [pStar]), ← polygons_card]
        simp [tsum_fintype, nsmul_eq_mul]
    _ ≤ ∑' z : DecoratedPolygons, ENNReal.ofReal (g ((decoratedPolygon z).1 + 11)) *
          qWeight ^ ((decoratedPolygon z).1 + 11) := by
        rw [ENNReal.tsum_sigma' (fun z : DecoratedPolygons => ENNReal.ofReal (g ((decoratedPolygon z).1 + 11)) *
          qWeight ^ ((decoratedPolygon z).1 + 11))]
        exact ENNReal.tsum_le_tsum (polygon_decoration_mass g hm)
    _ ≤ ∑' z : LongCyclicWords, ENNReal.ofReal (g (z.1 + 11)) * qWeight ^ (z.1 + 11) :=
        ENNReal.tsum_comp_le_tsum_of_injective decoratedPolygon_injective
          (fun z => ENNReal.ofReal (g (z.1 + 11)) * qWeight ^ (z.1 + 11))
    _ = _ := by
        rw [ENNReal.tsum_sigma']
        apply tsum_congr
        intro n
        rw [h n _ _ (by norm_num), ← cyclicWords_card]
        simp [tsum_fintype, nsmul_eq_mul, qWeight]

private theorem summable_of_ennreal_bound {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hg : Summable g) (h : (∑' n, ENNReal.ofReal (f n)) ≤ ∑' n, ENNReal.ofReal (g n)) :
    Summable f := by
  have hs := ENNReal.summable_toNNReal_of_tsum_ne_top (ne_top_of_le_ne_top hg.tsum_ofReal_ne_top h)
  refine (NNReal.summable_coe.mpr hs).congr fun n => ?_
  change (ENNReal.ofReal (f n)).toReal = f n
  exact ENNReal.toReal_ofReal (hf n)

private theorem pStar_weight_nonneg (n : ℕ) : 0 ≤ polygonWeight pStar n :=
  polygonWeight_nonneg ⟨pStar, by norm_num [pStar]⟩ n

private theorem pStar_weight_mono : Monotone (polygonWeight pStar) := by
  intro m n h
  have hc : (m : ℝ) ≤ n := by exact_mod_cast h
  have hp : pStar ≤ 1 := by norm_num [pStar]
  unfold polygonWeight
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hc)]

/-- [PROVED] The insertion comparison gives convergence of the unweighted polygon series at the
dimension-ten parameter. -/
theorem pStar_polygon_mass_summable : Summable (fun n => (polygonCount dd n : ℝ) * pStar^n) := by
  apply (summable_nat_add_iff 11).mp
  have h := q_nb_summable (0 : Site dd)
  have hc : Summable (fun n => (cyclicCount dd (n + 11) : ℝ) * (1 / 19)^(n + 11)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_nat_add_iff 11).mpr h)
    intro n
    gcongr
    exact_mod_cast cyclicCount_le_nbCount dd (n + 11)
  refine summable_of_ennreal_bound (fun _ => mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (by norm_num [pStar]) _)) hc ?_
  simpa using long_polygon_comparison (fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => le_rfl)

/-- [PROVED] The weighted square-insertion majorant of [8, Section 4], with the four short
polygons replaced by their exact terms. -/
theorem polygon_series_comparison
    (hcyc : Summable (fun n => polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n)) :
    Summable (polygonTerm dd pStar) ∧
      polygonBudget dd pStar ≤
        (∑' n, polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n) +
        ∑ n ∈ ({4, 6, 8, 10} : Finset ℕ),
          (polygonTerm dd pStar n - polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n) := by
  let c (n : ℕ) := polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n
  have hp (n : ℕ) : 0 ≤ polygonTerm dd pStar n := by
    unfold polygonTerm
    exact mul_nonneg (mul_nonneg (pStar_weight_nonneg n) (Nat.cast_nonneg _))
      (pow_nonneg (by norm_num [pStar]) _)
  have hc (n : ℕ) : 0 ≤ c n := by
    exact mul_nonneg (mul_nonneg (pStar_weight_nonneg n) (Nat.cast_nonneg _)) (by positivity)
  have hc' : Summable fun n : ℕ => c (n + 11) := (summable_nat_add_iff 11).mpr hcyc
  have hb := long_polygon_comparison (polygonWeight pStar) pStar_weight_nonneg pStar_weight_mono
  have hs' : Summable fun n : ℕ => polygonTerm dd pStar (n + 11) :=
    summable_of_ennreal_bound (fun _ => hp _) hc' hb
  have hs := (summable_nat_add_iff 11).mp hs'
  change (∑' n : ℕ, ENNReal.ofReal (polygonTerm dd pStar (n + 11))) ≤
    ∑' n : ℕ, ENNReal.ofReal (c (n + 11)) at hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => hp _) hs',
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => hc _) hc'] at hb
  have htail := (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => hc _)).mp hb
  refine ⟨hs, ?_⟩
  change (∑' n, polygonTerm dd pStar n) ≤ (∑' n, c n) +
    ∑ n ∈ ({4, 6, 8, 10} : Finset ℕ), (polygonTerm dd pStar n - c n)
  rw [← hs.sum_add_tsum_nat_add 11, ← hcyc.sum_add_tsum_nat_add 11]
  have hsub : ({4, 6, 8, 10} : Finset ℕ) ⊆ Finset.range 11 := by decide
  have hsmall : ∑ n ∈ (Finset.range 11 \ ({4, 6, 8, 10} : Finset ℕ)),
      (polygonTerm dd pStar n - c n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_sdiff.mp hn
    have hn₃ := Finset.mem_range.mp hn₁
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn₂
    have hodd : n < 4 ∨ ¬ Even n := by
      rcases lt_or_ge n 4 with h | h
      · exact Or.inl h
      · right
        rintro ⟨m, hm⟩
        omega
    have hp0 : polygonCount dd n = 0 := hodd.elim polygonCount_eq_zero_of_short polygonCount_eq_zero_of_odd
    have hc0 : cyclicCount dd n = 0 := by
      rcases hodd with h | h
      · interval_cases n
        · simp [cyclicCount]
        · apply cyclicCount_zero_of_odd; decide
        · rw [← cyclicWords_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨hl, _, hsum, hcyc⟩ := mem_cyclicWords.mp hw
          obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
          exact (avoidsReturn_two_iff.mp hcyc.1.2).rel (add_eq_zero_iff_eq_neg.mp (by simpa using hsum))
        · apply cyclicCount_zero_of_odd; decide
      · exact cyclicCount_zero_of_odd h
    simp [polygonTerm, c, hp0, hc0]
  have hshort := Finset.sum_sdiff hsub (f := fun n => polygonTerm dd pStar n - c n)
  rw [hsmall, zero_add] at hshort
  change (∑ n ∈ Finset.range 11, polygonTerm dd pStar n) + (∑' n : ℕ, polygonTerm dd pStar (n + 11)) ≤
    (∑ n ∈ Finset.range 11, c n) + (∑' n : ℕ, c (n + 11)) +
      ∑ n ∈ ({4, 6, 8, 10} : Finset ℕ), (polygonTerm dd pStar n - c n)
  rw [hshort, Finset.sum_sub_distrib]
  linarith only [htail]

private def stemDirections (w : List (Site dd)) : Finset (Site dd) :=
  (prependDirections w).filter fun a => ∀ b ∈ w.getLast?, a ≠ b

private theorem stemDirections_card {w : List (Site dd)} (hw : Nonbacktracking w) (hne : w ≠ []) :
    (stemDirections w).card = if CyclicallyNonbacktracking w then 18 else 19 := by
  let a := w.head hne
  let b := w.getLast hne
  have ha : w.head? = some a := List.head?_eq_some_head hne
  have hb : w.getLast? = some b := List.getLast?_eq_some_getLast hne
  have hset : stemDirections w = ((unitSteps dd).erase (-a)).erase b := by
    ext c
    simp [stemDirections, mem_prependDirections, ha, hb, mem_unitSteps, and_assoc, and_left_comm, and_comm]
  have hcyc : CyclicallyNonbacktracking w ↔ b ≠ -a := by
    simp only [CyclicallyNonbacktracking, hw, true_and, ha, hb, Option.some.injEq]
    constructor
    · intro h he
      exact h a b rfl rfl (by simpa [he])
    · rintro h _ _ rfl rfl he
      exact h (by simpa using congrArg Neg.neg he.symm)
  have ha' := mem_unitSteps.mpr (unitStep_neg (hw.1 a (List.head_mem hne)))
  have hb' := mem_unitSteps.mpr (hw.1 b (List.getLast_mem hne))
  rw [hset, hcyc]
  by_cases h : b = -a
  · rw [h, Finset.erase_idem, Finset.card_erase_of_mem ha', card_unitSteps]
    simp [dd]
  · rw [if_pos h, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h, hb'⟩),
      Finset.card_erase_of_mem ha', card_unitSteps]
    decide

private theorem stem_word_nb {w : List (Site dd)} {a : Site dd} (hne : w ≠ []) :
    Nonbacktracking (a :: (w ++ [-a])) ↔ Nonbacktracking w ∧ a ∈ stemDirections w := by
  have hnn : NearestNeighbour (w ++ [-a]) ↔ NearestNeighbour w ∧ UnitStep a := by
    have hn : UnitStep (-a) ↔ UnitStep a := ⟨fun h => by simpa using unitStep_neg h, unitStep_neg⟩
    simp only [NearestNeighbour, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, hn]
  have hc : (w ++ [-a]).IsChain (fun b c => b ≠ -c) ↔
      w.IsChain (fun b c => b ≠ -c) ∧ ∀ b ∈ w.getLast?, a ≠ b := by
    simp only [List.isChain_append, List.isChain_singleton, true_and, List.head?_cons,
      Option.mem_some, forall_eq', neg_neg]
    exact and_congr_right (fun _ => forall₂_congr fun _ _ => ne_comm)
  have hh : (w ++ [-a]).head? = w.head? := by
    rw [List.head?_concat, List.head?_eq_some_head hne]
    rfl
  rw [nb_cons_iff, mem_prependDirections, hh]
  simp only [Nonbacktracking, avoidsReturn_two_iff, hnn, hc, stemDirections, Finset.mem_filter,
    mem_prependDirections]
  tauto

private theorem stem_count {n : ℕ} (hn : 0 < n) :
    ((nbEnding (n + 2) (0 : Site dd)).filter fun w => ¬CyclicallyNonbacktracking w).card =
      ∑ w ∈ nbEnding n (0 : Site dd), (stemDirections w).card := by
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun v _ => v.2 :: (v.1 ++ [-v.2]))
  · rintro ⟨w, a⟩ hw
    obtain ⟨hw, ha⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hl, hsum, hnb⟩ := mem_nbEnding.mp hw
    have hne : w ≠ [] := by rintro rfl; simp at hl; omega
    apply Finset.mem_filter.mpr
    refine ⟨mem_nbEnding.mpr ⟨by simp [hl], by simp [hsum], (stem_word_nb hne).mpr ⟨hnb, ha⟩⟩, ?_⟩
    intro hc
    exact hc.2 a (-a) rfl (by rw [List.getLast?_cons, List.getLast?_concat]; rfl) (by simp)
  · rintro ⟨w, a⟩ _ ⟨v, b⟩ _ he
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, he⟩ := he
    exact Sigma.ext (List.append_cancel_right he) (by rfl)
  · intro w hw
    obtain ⟨hw, hnot⟩ := Finset.mem_filter.mp hw
    obtain ⟨hl, hsum, hnb⟩ := mem_nbEnding.mp hw
    cases w with
    | nil => simp at hl
    | cons a tail =>
      have htl : tail ≠ [] := by rintro rfl; simp at hl
      obtain ⟨u, b, rfl⟩ := List.eq_nil_or_concat tail |>.resolve_left htl
      simp only [List.concat_eq_append] at hl hsum hnb hnot ⊢
      have hb : a = -b := by
        by_contra hb
        apply hnot
        refine ⟨hnb, ?_⟩
        simpa [List.getLast?_cons, List.getLast?_concat] using hb
      have hb' : b = -a := by rw [hb, neg_neg]
      subst b
      have hlen : u.length = n := by simp at hl; omega
      have hne : u ≠ [] := by rintro rfl; simp at hlen; omega
      obtain ⟨hu, ha⟩ := (stem_word_nb hne).mp hnb
      have hsum' : u.sum = 0 := by simpa [add_assoc, add_comm, add_left_comm] using hsum
      exact ⟨⟨u, a⟩, Finset.mem_sigma.mpr ⟨mem_nbEnding.mpr ⟨hlen, hsum', hu⟩, ha⟩, rfl⟩

/-- [PROVED] The coefficient form of the stem decomposition. The first added pair excludes two
directions when the interior is cyclically nonbacktracking and one direction otherwise. -/
theorem cyclic_stem_recurrence {n : ℕ} (hn : 0 < n) :
    nbCount (n + 2) (0 : Site dd) + cyclicCount dd n =
      cyclicCount dd (n + 2) + 19 * nbCount n (0 : Site dd) := by
  have hpart (m : ℕ) (hm : 0 < m) :
      (cyclicWords dd m).card +
        ((nbEnding m (0 : Site dd)).filter fun w => ¬CyclicallyNonbacktracking w).card =
          (nbEnding m (0 : Site dd)).card := by
    simpa [cyclicWords, hm] using (Finset.card_filter_add_card_filter_not
      (s := nbEnding m (0 : Site dd)) CyclicallyNonbacktracking)
  have hsum : (∑ w ∈ nbEnding n (0 : Site dd), (stemDirections w).card) +
        (cyclicWords dd n).card = 19 * (nbEnding n (0 : Site dd)).card := by
    have hc : (cyclicWords dd n).card =
        ∑ w ∈ nbEnding n (0 : Site dd), if CyclicallyNonbacktracking w then 1 else 0 := by
      simpa [cyclicWords, hn] using (Finset.sum_boole (R := ℕ) CyclicallyNonbacktracking
        (nbEnding n (0 : Site dd))).symm
    rw [hc, ← Finset.sum_add_distrib, Nat.mul_comm, ← Finset.sum_const_nat]
    intro w hw
    obtain ⟨hl, _, hnb⟩ := mem_nbEnding.mp hw
    have hne : w ≠ [] := by rintro rfl; simp at hl; omega
    rw [stemDirections_card hnb hne]
    split <;> simp_all
  rw [← cyclicWords_card, ← cyclicWords_card, nbCount_eq_card, nbCount_eq_card,
    ← hpart (n + 2) (by omega), stem_count hn, add_assoc, hsum]

private theorem nbCount_return_one : nbCount 1 (0 : Site dd) = 0 := by
  exact (nbCount_one (0 : Site dd)).trans (if_neg (fun h => unitStep_ne_neg h (by simp)))

private theorem nbCount_return_two : nbCount 2 (0 : Site dd) = 0 := by
  rw [nbCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hl, hsum, hnb⟩ := mem_nbEnding.mp hw
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  exact (avoidsReturn_two_iff.mp hnb.2).rel (add_eq_zero_iff_eq_neg.mp (by simpa using hsum))

private def positiveReturnCount (n : ℕ) : ℝ :=
  if n = 0 then 0 else nbCount n (0 : Site dd)

private theorem stem_difference (n : ℕ) :
    positiveReturnCount (n + 2) - cyclicCount dd (n + 2) =
      19 * positiveReturnCount n - cyclicCount dd n := by
  cases n with
  | zero =>
    have hc : cyclicCount dd 2 = 0 := Nat.eq_zero_of_le_zero ((cyclicCount_le_nbCount dd 2).trans_eq nbCount_return_two)
    have hc0 : cyclicCount dd 0 = 0 := by simp [cyclicCount]
    norm_num [positiveReturnCount, nbCount_return_two, hc, hc0]
  | succ n =>
    have hr := cyclic_stem_recurrence (Nat.succ_pos n)
    simp only [positiveReturnCount, Nat.succ_ne_zero, Nat.add_eq_zero_iff, and_false, not_false_eq_true,
      ite_eq_right, OfNat.ofNat_ne_zero]
    exact sub_eq_sub_iff_add_eq_add.mpr (by exact_mod_cast (hr.trans (Nat.add_comm _ _)))

private theorem cyclic_abs_summable {z : ℝ} (h : Summable (fun n => (nbCount n (0 : Site dd) : ℝ) * z^n)) :
    Summable (fun n => (cyclicCount dd n : ℝ) * z^n) := by
  apply Summable.of_abs
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) h.abs
  simp only [abs_mul, Nat.abs_cast]
  gcongr
  exact_mod_cast cyclicCount_le_nbCount dd n

/-- [PROVED] The stem generating function at every real argument where the nonbacktracking
return series converges absolutely. -/
theorem cyclic_series_stem {z : ℝ} (h : Summable (fun n => (nbCount n (0 : Site dd) : ℝ) * z^n)) :
    (1 - z^2) * (∑' n, (cyclicCount dd n : ℝ) * z^n) =
      (1 - 19*z^2) * ((∑' n, (nbCount n (0 : Site dd) : ℝ) * z^n) - 1) := by
  let c (n : ℕ) := (cyclicCount dd n : ℝ) * z^n
  let f (n : ℕ) := positiveReturnCount n * z^n
  have hf_eq (n : ℕ) : f n = (nbCount n (0 : Site dd) : ℝ) * z^n - if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst n
      simp [f, positiveReturnCount, nbCount_zero]
    · simp [f, positiveReturnCount, hn]
  have hfin : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
  have hf : Summable f := (h.sub hfin).congr (fun n => (hf_eq n).symm)
  have hc : Summable c := cyclic_abs_summable h
  have hshift (n : ℕ) : f (n + 2) - c (n + 2) = (19*f n - c n) * z^2 := by
    dsimp [f, c]
    rw [pow_add, ← sub_mul, stem_difference]
    ring
  have hc0 : c 0 = 0 := by simp [c, cyclicCount]
  have hc1 : c 1 = 0 := by
    have : cyclicCount dd 1 = 0 := Nat.eq_zero_of_le_zero
      ((cyclicCount_le_nbCount dd 1).trans_eq nbCount_return_one)
    simp [c, this]
  have hb := (hf.sub hc).sum_add_tsum_nat_add 2
  change (∑ n ∈ Finset.range 2, (f n - c n)) + (∑' n, (f (n + 2) - c (n + 2))) =
    (∑' n, (f n - c n)) at hb
  simp only [hshift, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1,
    show f 0 = 0 by simp [f, positiveReturnCount],
    show f 1 = 0 by simp [f, positiveReturnCount, nbCount_return_one], sub_self] at hb
  rw [tsum_mul_right, (hf.mul_left 19).tsum_sub hc, tsum_mul_left, hf.tsum_sub hc] at hb
  have hval : (∑' n, f n) = (∑' n, (nbCount n (0 : Site dd) : ℝ) * z^n) - 1 := by
    simp_rw [hf_eq, h.tsum_sub hfin, tsum_ite_eq]
  change (1 - z^2) * (∑' n, c n) = (1 - 19*z^2) * ((∑' n, (nbCount n (0 : Site dd) : ℝ) * z^n) - 1)
  rw [← hval]
  linear_combination hb

open MSF10.PolygonBudget (walkCoefficient walkCoefficient_zero walkCoefficient_succ walkCoefficient_origin
  walkMoment walkMoment_odd walkMoment_even evenReturn evenReturn_summable evenReturn_first_summable
  powerSeries_left_derivative powerSeries_moment_of_left_derivative)

private theorem Jpow_fourier (m : ℕ) (x : Site dd) :
    Jpow m x = (walkCoefficient m x).re / (20 : ℝ)^m := by
  induction m generalizing x with
  | zero =>
    rw [Jpow_zero_eq, originMass, walkCoefficient_zero]
    split <;> simp
  | succ m ih =>
    have hb (f : Bool → ℝ) : (∑ b, f b) = f true + f false := by
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Jpow_succ_eq, adjacency, unitSteps, Finset.sum_map, ← Finset.univ_product_univ, Finset.sum_product,
      walkCoefficient_succ, Complex.re_sum, pow_succ]
    simp only [hb, Function.Embedding.coeFn_mk, signedStep, Bool.false_eq_true, ite_false,
      Bool.true_eq, ite_true, ih, sub_eq_add_neg, ← Pi.single_neg, neg_neg, Complex.add_re]
    simp_rw [← add_div, ← Finset.sum_div]
    simp [add_comm, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv, mul_inv]

/-- [PROVED] The return probability at time `2 * n` is the normalized squared-multinomial count. -/
theorem simple_return_even (n : ℕ) : Jpow (2 * n) 0 = evenReturn n := by
  rw [Jpow_fourier, walkCoefficient_origin, evenReturn]

/-- [PROVED] The simple random walk has no odd returns. -/
theorem simple_return_odd (n : ℕ) : Jpow (2 * n + 1) 0 = 0 := by
  rw [Jpow_fourier, walkCoefficient_origin, walkMoment_odd _ _ (by omega), zero_div]

private theorem simple_return_first_summable : Summable (fun n : ℕ => (n : ℝ) * Jpow n 0) := by
  apply Summable.even_add_odd
  · simpa only [simple_return_even, Nat.cast_mul, Nat.cast_ofNat] using evenReturn_first_summable
  · simp [simple_return_odd]

private def returnMass : ℝ := ∑' n, Jpow n 0

private def returnFirstMoment : ℝ := ∑' n : ℕ, (n : ℝ) * Jpow n 0

private def nbScaled (n : ℕ) : ℝ := (nbCount n (0 : Site dd) : ℝ) * (1 / 19)^n

private def cyclicScaled (n : ℕ) : ℝ := (cyclicCount dd n : ℝ) * (1 / 19)^n

private def scaledRatio (t : ℝ) : ℝ := walkRatio ((1 / 19) * t)

private def scaledFactor (t : ℝ) : ℝ := walkFactor ((1 / 19) * t)

private def scaledStem (t : ℝ) : ℝ := (1 - 19 * ((1 / 19) * t)^2) / (1 - ((1 / 19) * t)^2)

private theorem ratio_eq (t : ℝ) : scaledRatio t = 20*t / (19 + t^2) := by
  unfold scaledRatio walkRatio
  field_simp
  <;> ring

private theorem factor_eq (t : ℝ) : scaledFactor t = (361 - t^2) / (19 * (19 + t^2)) := by
  unfold scaledFactor walkFactor
  field_simp
  <;> ring

private theorem stem_eq (t : ℝ) : scaledStem t = (361 - 19*t^2) / (361 - t^2) := by
  unfold scaledStem
  by_cases h : (361 : ℝ) - t^2 = 0
  · rw [h, div_zero, show (1 : ℝ) - (1 / 19 * t)^2 = 0 by nlinarith, div_zero]
  · have h' : (1 : ℝ) - (1 / 19 * t)^2 ≠ 0 := by
      intro he
      apply h
      nlinarith
    apply (div_eq_div_iff h' h).mpr
    ring

private theorem scaledRatio_one : scaledRatio 1 = 1 := by norm_num [ratio_eq]

private theorem scaledFactor_one : scaledFactor 1 = 18 / 19 := by norm_num [factor_eq]

private theorem scaledStem_one : scaledStem 1 = 19 / 20 := by norm_num [stem_eq]

private theorem ratio_derivative : HasDerivAt scaledRatio (9 / 10) 1 := by
  rw [funext ratio_eq]
  convert ((hasDerivAt_id (1 : ℝ)).const_mul 20).div
    (((hasDerivAt_id (1 : ℝ)).pow 2).const_add 19) (by norm_num) using 1 <;> norm_num <;> rfl

private theorem factor_derivative : HasDerivAt scaledFactor (-1 / 10) 1 := by
  rw [funext factor_eq]
  convert (((hasDerivAt_id (1 : ℝ)).pow 2).const_sub 361).div
    ((((hasDerivAt_id (1 : ℝ)).pow 2).const_add 19).const_mul 19) (by norm_num) using 1 <;> norm_num <;> rfl

private theorem stem_derivative : HasDerivAt scaledStem ((19 / 20) * (-2 / 18 + 2 / 360)) 1 := by
  rw [funext stem_eq]
  convert ((((hasDerivAt_id (1 : ℝ)).pow 2).const_mul 19).const_sub 361).div
    (((hasDerivAt_id (1 : ℝ)).pow 2).const_sub 361) (by norm_num) using 1 <;> norm_num <;> rfl

private theorem q_near : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t ∧ t < 1 :=
  ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

private theorem nbScaled_one : (∑' n, nbScaled n * (1 : ℝ)^n) = (18 / 19) * returnMass := by
  simp only [one_pow, mul_one, nbScaled]
  have h := q_nb_sum (0 : Site dd)
  rw [show (1 : ℝ) - 1 / 19 = 18 / 19 by norm_num] at h
  simpa only [nbSeries, Nat.add_zero, returnMass, G] using h

private theorem nbScaled_derivative :
    HasDerivWithinAt (fun t : ℝ => ∑' n, nbScaled n * t^n)
      (-returnMass / 10 + (81 / 95) * returnFirstMoment) (Iio 1) 1 := by
  have hr : MapsTo scaledRatio (Iio 1) (Iio 1) := by
    intro t ht
    rw [mem_Iio, ratio_eq, div_lt_one (by positivity)]
    have ht' : t < 1 := ht
    nlinarith [mul_pos (show 0 < 1 - t by linarith) (show 0 < 19 - t by linarith)]
  have hU := powerSeries_left_derivative (fun n => (Jpow_bounds n 0).1)
    (Jpow_summable 0) simple_return_first_summable
  have hcomp := hU.comp_of_eq 1 ratio_derivative.hasDerivWithinAt hr scaledRatio_one.symm
  have hprod := factor_derivative.hasDerivWithinAt.mul hcomp
  have hvalue : (∑' n, Jpow n 0 * scaledRatio 1 ^ n) = returnMass := by simp [scaledRatio_one, returnMass]
  simp only [Function.comp_apply, Pi.mul_apply, hvalue, scaledFactor_one] at hprod
  change HasDerivWithinAt _ (-1 / 10 * returnMass + 18 / 19 * (returnFirstMoment * (9 / 10))) _ _ at hprod
  have he : -1 / 10 * returnMass + 18 / 19 * (returnFirstMoment * (9 / 10)) =
      -returnMass / 10 + 81 / 95 * returnFirstMoment := by ring
  rw [he] at hprod
  refine hprod.congr_of_eventuallyEq ?_ ?_
  swap
  · rw [nbScaled_one]
    simp only [Pi.mul_apply, Function.comp_apply, scaledFactor_one, hvalue]
  filter_upwards [q_near] with t ht
  have hz : |(1 / 19 : ℝ) * t| < 1 / 19 := by
    rw [abs_of_pos (mul_pos (by norm_num) ht.1)]
    linarith [ht.2]
  simpa only [nbScaled, Pi.mul_apply, Function.comp_apply, scaledFactor, scaledRatio, srwSeries, nbSeries,
    Nat.add_zero, mul_pow, mul_assoc, mul_comm (walkRatio _ ^ _) (Jpow _ _)] using
    nbSeries_eq_srwSeries (x := (0 : Site dd)) hz

/-- [PROVED] The nonbacktracking series has a finite first moment at `q = 1/19`, with the
derivative specified in Section 4. -/
theorem nb_return_first_moment :
    Summable (fun n : ℕ => (n : ℝ) * nbScaled n) ∧
      (∑' n : ℕ, (n : ℝ) * nbScaled n) = -returnMass / 10 + (81 / 95) * returnFirstMoment :=
  powerSeries_moment_of_left_derivative (fun _ => by unfold nbScaled; positivity)
    (q_nb_summable _) nbScaled_derivative

private theorem cyclicScaled_eq (t : ℝ)
    (hnb : Summable (fun n => (nbCount n (0 : Site dd) : ℝ) * ((1 / 19) * t)^n))
    (ht : 1 - ((1 / 19 : ℝ) * t)^2 ≠ 0) :
    (∑' n, cyclicScaled n * t^n) = scaledStem t * ((∑' n, nbScaled n * t^n) - 1) := by
  have h := cyclic_series_stem hnb
  rw [scaledStem, div_mul_eq_mul_div]
  apply (eq_div_iff ht).mpr
  rw [mul_comm _ (1 - _)]
  simpa only [mul_pow, cyclicScaled, nbScaled, ← mul_assoc] using h

private theorem cyclicScaled_derivative :
    HasDerivWithinAt (fun t : ℝ => ∑' n, cyclicScaled n * t^n)
      ((19 / 20) * ((-2 / 18 + 2 / 360) * ((18 / 19) * returnMass - 1) +
        (-returnMass / 10 + (81 / 95) * returnFirstMoment))) (Iio 1) 1 := by
  have hprod := stem_derivative.hasDerivWithinAt.mul (nbScaled_derivative.sub_const 1)
  rw [nbScaled_one, scaledStem_one] at hprod
  have he (A B : ℝ) : 19 / 20 * (-2 / 18 + 2 / 360) * A + 19 / 20 * B =
      19 / 20 * ((-2 / 18 + 2 / 360) * A + B) := by ring
  rw [he] at hprod
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [q_near] with t ht
    have hz : |(1 / 19 : ℝ) * t| < 1 / 19 := by
      rw [abs_of_pos (mul_pos (by norm_num) ht.1)]
      linarith [ht.2]
    have h₁ : 0 < 1 - (1 / 19 : ℝ) * t := by linarith [ht.2]
    have h₂ : 0 < 1 + (1 / 19 : ℝ) * t := by linarith [ht.1]
    have hn : 1 - ((1 / 19 : ℝ) * t)^2 ≠ 0 := ne_of_gt (by nlinarith only [mul_pos h₁ h₂])
    exact cyclicScaled_eq t (by simpa using (nb_abs_summable 0 hz (0 : Site dd)).of_abs) hn
  · apply cyclicScaled_eq
    · simpa only [mul_one] using q_nb_summable (0 : Site dd)
    · norm_num

private theorem cyclicScaled_summable : Summable cyclicScaled := cyclic_abs_summable (q_nb_summable _)

private theorem cyclicScaled_first_moment :
    Summable (fun n : ℕ => (n : ℝ) * cyclicScaled n) ∧
      (∑' n : ℕ, (n : ℝ) * cyclicScaled n) =
        (19 / 20) * ((-2 / 18 + 2 / 360) * ((18 / 19) * returnMass - 1) +
          (-returnMass / 10 + (81 / 95) * returnFirstMoment)) :=
  powerSeries_moment_of_left_derivative (fun _ => by unfold cyclicScaled; positivity)
    cyclicScaled_summable cyclicScaled_derivative

/-- [PROVED] The weighted cyclic return series converges and equals the expression in the
zeroth and first simple-walk return moments from Section 4. -/
theorem weighted_cyclic_return :
    Summable (fun n => polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n) ∧
    (∑' n, polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n) =
      (19 / 40) * ((1 + 2*pStar + (1-pStar)*(-2/18 + 2/360)) * ((18 / 19) * returnMass - 1) +
        (1 - pStar) * (-returnMass / 10 + (81 / 95) * returnFirstMoment)) := by
  have he (n : ℕ) : polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n =
      (1/2+pStar) * cyclicScaled n + ((1-pStar)/2)*((n : ℝ) * cyclicScaled n) := by
    unfold polygonWeight cyclicScaled
    ring
  simp_rw [he]
  have h₀ := cyclicScaled_summable.mul_left (1/2+pStar)
  have h₁ := cyclicScaled_first_moment.1.mul_left ((1-pStar)/2)
  refine ⟨h₀.add h₁, ?_⟩
  have hmass := cyclicScaled_eq 1 (by simpa only [mul_one] using q_nb_summable (0 : Site dd)) (by norm_num)
  rw [scaledStem_one, nbScaled_one] at hmass
  simp only [one_pow, mul_one] at hmass
  rw [h₀.tsum_add h₁, tsum_mul_left, tsum_mul_left, hmass, cyclicScaled_first_moment.2]
  ring

/-- [PROVED] Both series in the polygon comparison converge at the dimension-ten parameter. -/
theorem pStar_polygon_series :
    Summable (polygonTerm dd pStar) ∧
      Summable (fun n => polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n) ∧
      polygonBudget dd pStar ≤
        (∑' n, polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n) +
        ∑ n ∈ ({4, 6, 8, 10} : Finset ℕ),
          (polygonTerm dd pStar n - polygonWeight pStar n * cyclicCount dd n * (1 / 19)^n) := by
  obtain ⟨hs, hc⟩ := polygon_series_comparison weighted_cyclic_return.1
  exact ⟨hs, weighted_cyclic_return.1, hc⟩

private def shortGeometry (simple : Bool) (w : List (Site dd)) : Prop :=
  if simple then (w.dropLast.scanl (· + ·) 0).Nodup
  else (w.getLast?.toList ++ w).IsChain (fun a b => a ≠ -b)

private def shortGeometryTest (simple : Bool) (w : List (Site dd)) : Bool :=
  if simple then decide (w.dropLast.scanl (· + ·) 0).Nodup
  else decide ((w.getLast?.toList ++ w).IsChain (fun a b => a ≠ -b))

private theorem shortGeometryTest_eq (simple : Bool) (w : List (Site dd)) :
    shortGeometryTest simple w = true ↔ shortGeometry simple w := by cases simple <;> simp [shortGeometryTest, shortGeometry]

private def shortPrefixTest (simple : Bool) (w : List (Site dd)) : Bool :=
  if simple then decide (w.scanl (· + ·) 0).Nodup
  else decide (w.IsChain (fun a b => a ≠ -b))

private theorem shortPrefix_of_geometry {simple : Bool} {p w : List (Site dd)} (hw : w ≠ [])
    (h : shortGeometry simple (p ++ w)) : shortPrefixTest simple p = true := by
  cases simple
  · have hc : ((p ++ w).getLast?.toList ++ (p ++ w)).IsChain (fun a b => a ≠ -b) := h
    simpa [shortPrefixTest] using hc.right_of_append.left_of_append
  · have hc : (((p ++ w).dropLast).scanl (· + ·) 0).Nodup := h
    rw [List.dropLast_append_of_ne_nil hw, List.scanl_append] at hc
    simpa [shortPrefixTest] using (List.nodup_append.mp hc).1

private def taxiNorm (x : Site dd) : ℕ := ((List.finRange dd).map fun i => (x i).natAbs).sum

private theorem taxiNorm_eq (x : Site dd) : taxiNorm x = ∑ i, (x i).natAbs := by
  exact (Fin.sum_univ_def _).symm

private theorem taxiNorm_add (x y : Site dd) : taxiNorm (x + y) ≤ taxiNorm x + taxiNorm y := by
  simp only [taxiNorm_eq, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

private theorem taxiNorm_signed (a : Fin dd × Bool) : taxiNorm (signedStep a) = 1 := by
  rcases a with ⟨i, b⟩
  rw [taxiNorm_eq, Finset.sum_eq_single i]
  · cases b <;> simp [signedStep]
  · intro j _ hj
    rw [signedStep, Pi.single_eq_of_ne hj]
    rfl
  · simp

private theorem taxiNorm_closure {p w : List (Site dd)} (hw : NearestNeighbour w)
    (hs : p.sum + w.sum = 0) : taxiNorm p.sum ≤ w.length := by
  have h (w : List (Site dd)) (hw : NearestNeighbour w) : taxiNorm w.sum ≤ w.length := by
    induction w with
    | nil => simp [taxiNorm_eq]
    | cons a w ih =>
      obtain ⟨step, _, rfl⟩ := Finset.mem_map.mp (mem_unitSteps.mpr (hw a (by simp)))
      change taxiNorm ((signedStep step :: w).sum) ≤ (signedStep step :: w).length
      simpa only [List.sum_cons, List.length_cons, Nat.add_comm 1] using
        (taxiNorm_add (signedStep step) w.sum).trans
          (add_le_add (taxiNorm_signed step).le (ih fun b hb => hw b (List.mem_cons_of_mem _ hb)))
  rw [add_eq_zero_iff_eq_neg.mp hs, taxiNorm_eq]
  simpa only [Pi.neg_apply, Int.natAbs_neg, ← taxiNorm_eq] using h w hw

open scoped Classical in
private def completions (simple : Bool) (n : ℕ) (p : List (Site dd)) : Finset (List (Site dd)) :=
  (nnWords dd n).filter fun w => p.sum + w.sum = 0 ∧ shortGeometry simple (p ++ w)

private theorem mem_completions {simple : Bool} {n : ℕ} {p w : List (Site dd)} :
    w ∈ completions simple n p ↔ w.length = n ∧ NearestNeighbour w ∧
      p.sum + w.sum = 0 ∧ shortGeometry simple (p ++ w) := by
  simp [completions, mem_nnWords, and_assoc]

private theorem completions_too_far {simple : Bool} {n : ℕ} {p : List (Site dd)}
    (h : n < taxiNorm p.sum) : (completions simple n p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hl, hnn, hs, _⟩ := mem_completions.mp hw
  exact (not_le_of_gt h) ((taxiNorm_closure hnn hs).trans_eq hl)

private theorem completions_step (simple : Bool) (n : ℕ) (p : List (Site dd)) :
    (completions simple (n + 1) p).card =
      ∑ a : Fin dd × Bool, (completions simple n (p ++ [signedStep a])).card := by
  classical
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun v _ => signedStep v.1 :: v.2)
  · intro ⟨step, w⟩ hw
    obtain ⟨hl, hw, hs, hg⟩ := mem_completions.mp (Finset.mem_sigma.mp hw).2
    refine mem_completions.mpr ⟨by simp [hl], ?_, ?_, by simpa using hg⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact mem_unitSteps.mp (Finset.mem_map.mpr ⟨step, Finset.mem_univ _, rfl⟩)
      · exact hw _ ha
    · simpa [add_assoc] using hs
  · intro ⟨step, w⟩ _ ⟨step', w'⟩ _ h
    obtain ⟨hs, rfl⟩ := List.cons.inj h
    cases signedStep_injective hs
    rfl
  · intro w hw
    obtain ⟨hl, hnn, hs, hg⟩ := mem_completions.mp hw
    rcases w with _ | ⟨a, w⟩
    · simp at hl
    · obtain ⟨step, _, rfl⟩ := Finset.mem_map.mp (mem_unitSteps.mpr (hnn a (by simp)))
      exact ⟨⟨step, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_completions.mpr
        ⟨by simpa using hl, fun b hb => hnn b (List.mem_cons_of_mem _ hb),
          by simpa [add_assoc] using hs, by simpa using hg⟩⟩, rfl⟩

private theorem shortGeometry_map (e : Site dd ≃+ Site dd) (simple : Bool) (w : List (Site dd)) :
    shortGeometry simple (w.map e) ↔ shortGeometry simple w := by
  cases simple
  · change ((w.map e).getLast?.toList ++ w.map e).IsChain (fun a b => a ≠ -b) ↔
      (w.getLast?.toList ++ w).IsChain (fun a b => a ≠ -b)
    rw [List.getLast?_map, Option.toList_map, ← List.map_append, List.isChain_map]
    simp only [← e.map_neg]
    exact ⟨fun h => h.imp (fun _ _ h' he => h' (congrArg e he)),
      fun h => h.imp (fun _ _ h' he => h' (e.injective he))⟩
  · change ((w.map e).dropLast.scanl (· + ·) 0).Nodup ↔ (w.dropLast.scanl (· + ·) 0).Nodup
    rw [← List.map_dropLast, ← e.map_zero, scanl_map_addEquiv, List.nodup_map_iff e.injective, e.map_zero]

private theorem completions_map (e : Site dd ≃+ Site dd) (he : ∀ a, UnitStep (e a) ↔ UnitStep a)
    (simple : Bool) (n : ℕ) (p : List (Site dd)) :
    (completions simple n (p.map e)).card = (completions simple n p).card := by
  classical
  have hm (w) : w.map e ∈ completions simple n (p.map e) ↔ w ∈ completions simple n p := by
    rw [mem_completions, mem_completions, List.length_map, ← List.map_append, shortGeometry_map,
      ← map_list_sum e, ← map_list_sum e, ← map_add, map_eq_zero_iff _ e.injective]
    congr 1
    simp [NearestNeighbour, List.mem_map, he]
  symm
  apply Finset.card_bij (fun w _ => w.map e)
  · exact fun w hw => (hm w).mpr hw
  · exact fun _ _ _ _ h => List.map_injective_iff.mpr e.injective h
  · intro w hw
    use w.map e.symm
    have h : (w.map e.symm).map e = w := by simp [List.map_map, Function.comp_def]
    exact ⟨(hm _).mp (by rwa [h]), h⟩

private def relabelAxis (i j : Fin dd) (positive : Bool) : Site dd ≃+ Site dd where
  toFun x k := if k = j ∧ positive = false then -(x (Equiv.swap i j k)) else x (Equiv.swap i j k)
  invFun x k := if k = i ∧ positive = false then -(x (Equiv.swap i j k)) else x (Equiv.swap i j k)
  left_inv x := by
    ext k
    have he : Equiv.swap i j k = j ↔ k = i := by
      exact (congrArg (fun x => Equiv.swap i j k = x) (Equiv.swap_apply_left i j).symm).to_iff.trans
        (Equiv.apply_eq_iff_eq _)
    simp only [he, Equiv.swap_apply_self]
    split <;> simp_all
  right_inv x := by
    ext k
    have he : Equiv.swap i j k = i ↔ k = j := by
      exact (congrArg (fun x => Equiv.swap i j k = x) (Equiv.swap_apply_right i j).symm).to_iff.trans
        (Equiv.apply_eq_iff_eq _)
    simp only [he, Equiv.swap_apply_self]
    split <;> simp_all
  map_add' x y := by
    ext k
    by_cases h : k = j ∧ positive = false <;> simp [Pi.add_apply, h, neg_add, add_comm]

private theorem relabelAxis_step (i j k : Fin dd) (b c : Bool) :
    relabelAxis i j b (signedStep (k, c)) =
      signedStep (Equiv.swap i j k, if k = i ∧ b = false then !c else c) := by
  ext l
  have he : Equiv.swap i j l = k ↔ l = Equiv.swap i j k := by
    exact ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
  simp only [relabelAxis, AddEquiv.coe_mk, Equiv.coe_fn_mk, signedStep, Pi.single_apply, he]
  by_cases hl : l = Equiv.swap i j k
  · subst l
    have he' : Equiv.swap i j k = j ↔ k = i := by
      exact (congrArg (fun x => Equiv.swap i j k = x) (Equiv.swap_apply_left i j).symm).to_iff.trans
        (Equiv.apply_eq_iff_eq _)
    by_cases hki : k = i <;> cases b <;> cases c <;> simp_all
  · simp [hl]

private theorem relabelAxis_unit (i j : Fin dd) (b : Bool) (a : Site dd) :
    UnitStep (relabelAxis i j b a) ↔ UnitStep a := by
  have hp (x : Site dd) (hx : UnitStep x) : UnitStep (relabelAxis i j b x) := by
    obtain ⟨⟨k, c⟩, _, rfl⟩ := Finset.mem_map.mp (mem_unitSteps.mpr hx)
    change UnitStep (relabelAxis i j b (signedStep (k, c)))
    rw [relabelAxis_step]
    exact mem_unitSteps.mp (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  refine ⟨fun h => ?_, hp a⟩
  have he : relabelAxis j i b (relabelAxis i j b a) = a := by
    rw [show relabelAxis j i b = (relabelAxis i j b).symm by
      ext k l
      simp [relabelAxis, Equiv.swap_comm]]
    exact (relabelAxis i j b).symm_apply_apply a
  rw [← he]
  obtain ⟨⟨k, c⟩, _, hk⟩ := Finset.mem_map.mp (mem_unitSteps.mpr h)
  change signedStep (k, c) = _ at hk
  rw [← hk, relabelAxis_step]
  exact mem_unitSteps.mp (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)

private def usesAxes (u : ℕ) (p : List (Site dd)) : Prop :=
  ∀ a ∈ p, ∀ i : Fin dd, u ≤ i.val → a i = 0

private theorem relabelAxis_fixes {p : List (Site dd)} {u : ℕ} (hp : usesAxes u p)
    (i j : Fin dd) (hi : u ≤ i.val) (hj : u ≤ j.val) (b : Bool) :
    p.map (relabelAxis i j b) = p := by
  have h (a : Site dd) (ha : a ∈ p) : relabelAxis i j b a = a := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [relabelAxis, hp a ha i hi, hp a ha j hj]
    by_cases hkj : k = j
    · subst k
      simp [relabelAxis, hp a ha i hi, hp a ha j hj]
    simp [relabelAxis, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  conv_rhs => rw [← List.map_id p]
  exact List.map_congr_left (fun a ha => h a ha)

private theorem completions_fresh (simple : Bool) (n : ℕ) {p : List (Site dd)} {u : ℕ}
    (hp : usesAxes u p) (i j : Fin dd) (hi : u ≤ i.val) (hj : u ≤ j.val) (b : Bool) :
    (completions simple n (p ++ [signedStep (j, b)])).card =
      (completions simple n (p ++ [signedStep (i, true)])).card := by
  have h := completions_map (relabelAxis i j b) (relabelAxis_unit i j b)
    simple n (p ++ [signedStep (i, true)])
  rw [List.map_append, relabelAxis_fixes hp i j hi hj, List.map_singleton, relabelAxis_step, Equiv.swap_apply_left] at h
  cases b <;> simpa using h

private def countShort (simple : Bool) : ℕ → ℕ → List (Site dd) → ℕ
  | 0, _, p => if taxiNorm p.sum == 0 && shortGeometryTest simple p then 1 else 0
  | n + 1, u, p =>
    if shortPrefixTest simple p = false ∨ n + 1 < taxiNorm p.sum then 0 else
      ((List.finRange dd).map fun i => if i.val < u then
          countShort simple n u (p ++ [signedStep (i, true)]) +
            countShort simple n u (p ++ [signedStep (i, false)])
        else 0).sum +
      if h : u < dd then
        2 * (dd - u) * countShort simple n (u + 1) (p ++ [signedStep (⟨u, h⟩, true)])
      else 0

private theorem taxa_zero {x : Site dd} : taxiNorm x = 0 ↔ x = 0 := by
  rw [taxiNorm_eq]
  refine ⟨fun h => funext fun i => ?_, fun h => by simp [h]⟩
  have hi := Finset.single_le_sum (f := fun i : Fin dd => (x i).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at hi
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)

private theorem usesAxes_append {p : List (Site dd)} {u v : ℕ} (h : usesAxes u p)
    (huv : u ≤ v) (i : Fin dd) (hi : i.val < v) (b : Bool) : usesAxes v (p ++ [signedStep (i, b)]) := by
  intro a ha j hj
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha j (huv.trans hj)
  · obtain rfl := List.mem_singleton.mp ha
    rw [signedStep, Pi.single_eq_of_ne (show j ≠ i by
      intro he
      have := congrArg Fin.val he
      omega)]

private theorem axes_complement_card (u : ℕ) (hu : u ≤ dd) :
    ((Finset.univ : Finset (Fin dd)).filter fun i => ¬ i.val < u).card = dd - u := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_fin (dd - u)]
  apply Fintype.card_congr
  exact
    { toFun := fun i => ⟨i.1.val - u, by
        have h₁ := i.1.isLt
        have h₂ := (Finset.mem_filter.mp i.2).2
        omega⟩
      invFun := fun j => ⟨⟨j.val + u, by have := j.isLt; omega⟩, by simp⟩
      left_inv := fun i => Subtype.ext (Fin.ext (by have := (Finset.mem_filter.mp i.2).2; dsimp; omega))
      right_inv := fun j => Fin.ext (by simp) }

private theorem sum_short_bool (f : Bool → ℕ) : (∑ b, f b) = f true + f false := by
  have h : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem countShort_correct (simple : Bool) (n u : ℕ) (p : List (Site dd))
    (hu : u ≤ dd) (hp : usesAxes u p) :
    countShort simple n u p = (completions simple n p).card := by
  classical
  induction n generalizing u p with
  | zero =>
    have he : completions simple 0 p =
        if p.sum = 0 ∧ shortGeometry simple p then {[]} else ∅ := by
      ext w
      rw [mem_completions]
      by_cases hw : w = []
      · subst w
        split <;> simp_all [NearestNeighbour]
      · split <;> simp_all
    rw [countShort, he]
    split_ifs with h h' h'
    · simp
    · simp only [Bool.and_eq_true, beq_iff_eq, taxa_zero, shortGeometryTest_eq] at h
      contradiction
    · have h'' : (taxiNorm p.sum == 0 && shortGeometryTest simple p) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, taxa_zero, shortGeometryTest_eq]; exact h'
      contradiction
    · simp
  | succ n ih =>
    rw [countShort]
    by_cases hdist : shortPrefixTest simple p = false ∨ n + 1 < taxiNorm p.sum
    · rw [if_pos hdist]
      rcases hdist with hpre | hd
      · symm
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hl, _, _, hg⟩ := mem_completions.mp hw
        have hne : w ≠ [] := by rintro rfl; simp at hl
        have hbad := shortPrefix_of_geometry hne hg
        simp [hpre] at hbad
      · exact (completions_too_far hd).symm
    rw [if_neg hdist, completions_step, ← Finset.univ_product_univ, Finset.sum_product]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin dd => i.val < u)]
    congr 1
    · rw [← Fin.sum_univ_def, ← Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      rw [ih u _ hu (usesAxes_append hp le_rfl _ h true),
        ih u _ hu (usesAxes_append hp le_rfl _ h false), sum_short_bool]
    · by_cases h : u < dd
      · rw [dif_pos h, ih (u+1) _ (by omega) (usesAxes_append hp (by omega) _ (by simp) true)]
        have hf (i : Fin dd) (hi : i ∈ (Finset.univ : Finset (Fin dd)).filter (fun i => ¬ i.val < u)) :
            (∑ b : Bool, (completions simple n (p ++ [signedStep (i, b)])).card) =
              2 * (completions simple n (p ++ [signedStep (⟨u, h⟩, true)])).card := by
          have hi' : u ≤ i.val := Nat.le_of_not_gt (Finset.mem_filter.mp hi).2
          rw [sum_short_bool, completions_fresh simple n hp ⟨u, h⟩ i le_rfl hi' true,
            completions_fresh simple n hp ⟨u, h⟩ i le_rfl hi' false, two_mul]
        rw [Finset.sum_const_nat hf, axes_complement_card u hu]
        ring
      · rw [dif_neg h, Finset.sum_eq_zero]
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have := i.isLt
        omega

private theorem countShort_polygon (n : ℕ) (hn : 4 ≤ n) :
    countShort true n 0 [] = polygonCount dd n := by
  rw [countShort_correct _ _ _ _ (by omega) (by simp [usesAxes]), ← polygons_card]
  congr 1
  ext w
  have h : n = w.length → 4 ≤ w.length := by intro he; omega
  rw [mem_completions, mem_polygons]
  simp [SimplePolygon, shortGeometry]
  exact fun hl _ _ _ => h hl.symm

open MSF10.PolygonBudget.ShortWalks (StepCode moveList fastGeometry fastPrefix moveNorm countShortFast shortCount)

private def pointList (x : Site dd) : List ℤ := List.ofFn x

private theorem pointList_injective : Function.Injective pointList := by
  intro x y he
  funext i
  have hl (x : Site dd) : i.val < (pointList x).length := by simp [pointList]
  have h := congrArg (fun l : List ℤ => l[i.val]!) he
  change (pointList x)[i.val]! = (pointList y)[i.val]! at h
  rw [getElem!_pos (pointList x) i.val (hl x), getElem!_pos (pointList y) i.val (hl y)] at h
  simpa only [pointList, List.getElem_ofFn, Fin.eta] using h

private theorem moveList_eq (p : Site dd) (s : StepCode) :
    moveList (pointList p) s = pointList (p + signedStep s) := by
  apply List.ext_getElem
  · simp [moveList, pointList]
  · intro j h₁ h₂
    have hfin (hj : j < dd) : (⟨j, hj⟩ : Fin dd) = s.1 ↔ s.1.val = j :=
      ⟨fun h => congrArg Fin.val h.symm, fun h => Fin.ext h.symm⟩
    simp only [moveList, List.getElem_modify, pointList, List.getElem_ofFn, Pi.add_apply, signedStep,
      Pi.single_apply, hfin]
    split <;> simp_all

private theorem pointNorm_eq (x : Site dd) :
    ((pointList x).map Int.natAbs).sum = taxiNorm x := by
  rw [pointList, taxiNorm, List.ofFn_eq_map, List.map_map]
  rfl

private theorem scan_moves (w : List StepCode) (p : Site dd) :
    w.scanl moveList (pointList p) = ((w.map signedStep).scanl (· + ·) p).map pointList := by
  induction w generalizing p with
  | nil => simp
  | cons s w ih => simp only [List.scanl_cons, List.map_cons, moveList_eq, ih]

private theorem signedStep_reverse (b : StepCode) : signedStep (b.1, !b.2) = -signedStep b := by
  rcases b with ⟨i, b⟩
  cases b <;> simp [signedStep, ← Pi.single_neg]

private theorem chain_step_codes (w : List StepCode) :
    w.IsChain (fun a b => a ≠ (b.1, !b.2)) ↔ (w.map signedStep).IsChain (fun a b => a ≠ -b) := by
  rw [List.isChain_map]
  simp only [← signedStep_reverse]
  exact ⟨fun h => h.imp (fun _ _ h' he => h' (signedStep_injective he)),
    fun h => h.imp (fun _ _ h' he => h' (congrArg signedStep he))⟩

private theorem fastGeometry_eq (simple : Bool) (w : List StepCode) :
    fastGeometry simple w = shortGeometryTest simple (w.map signedStep) := by
  apply Bool.eq_iff_iff.mpr
  rw [shortGeometryTest_eq]
  cases simple
  · simp only [fastGeometry, shortGeometry, Bool.false_eq_true, if_false, decide_eq_true_eq,
      List.getLast?_map, Option.toList_map, ← List.map_append, chain_step_codes]
  · have h0 : List.replicate dd 0 = pointList 0 := by
      rfl
    simp only [fastGeometry, shortGeometry, Bool.true_eq, if_true, decide_eq_true_eq, h0,
      scan_moves, List.map_dropLast, List.nodup_map_iff pointList_injective]

private theorem fastPrefix_eq (simple : Bool) (w : List StepCode) :
    fastPrefix simple w = shortPrefixTest simple (w.map signedStep) := by
  apply Bool.eq_iff_iff.mpr
  cases simple
  · simp [fastPrefix, shortPrefixTest, chain_step_codes]
  · have h0 : List.replicate dd 0 = pointList 0 := rfl
    simp [fastPrefix, shortPrefixTest, h0, scan_moves, List.nodup_map_iff pointList_injective]

private theorem sum_modify_abs (p : List ℤ) (i : ℕ) (h : i < p.length) (b : ℤ) :
    ((p.modify i (· + b)).map Int.natAbs).sum + p[i]!.natAbs =
      (p.map Int.natAbs).sum + (p[i]! + b).natAbs := by
  induction p generalizing i with
  | nil => simp at h
  | cons a p ih =>
    cases i with
    | zero => simp [List.modify]; omega
    | succ i =>
      have h' := ih i (by simpa using h)
      simp only [List.modify_succ_cons, List.map_cons, List.sum_cons, List.getElem!_cons_succ]
      omega

private theorem moveNorm_eq (x : Site dd) (s : StepCode) :
    moveNorm (pointList x) s (taxiNorm x) = taxiNorm (x + signedStep s) := by
  have hi : s.1.val < (pointList x).length := by simp [pointList]
  have h := sum_modify_abs (pointList x) s.1.val hi (if s.2 then 1 else -1)
  change ((moveList (pointList x) s).map Int.natAbs).sum + (pointList x)[s.1.val]!.natAbs =
    ((pointList x).map Int.natAbs).sum + ((pointList x)[s.1.val]! + (if s.2 then 1 else -1)).natAbs at h
  rw [moveList_eq, pointNorm_eq, pointNorm_eq] at h
  have hle : (pointList x)[s.1.val]!.natAbs ≤ taxiNorm x := by
    rw [getElem!_pos (pointList x) s.1.val hi, taxiNorm_eq]
    simp only [pointList, List.getElem_ofFn, Fin.eta]
    exact Finset.single_le_sum (f := fun i : Fin dd => (x i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s.1)
  dsimp only [moveNorm]
  omega

private theorem countShortFast_eq (simple : Bool) (n u : ℕ) (w : List StepCode) :
    countShortFast simple n u w (pointList (w.map signedStep).sum) (taxiNorm (w.map signedStep).sum) =
      countShort simple n u (w.map signedStep) := by
  induction n generalizing u w with
  | zero => rw [countShortFast, countShort, fastGeometry_eq]
  | succ n ih =>
    rw [countShortFast, countShort, fastPrefix_eq]
    have h (s : StepCode) (k : ℕ) :
        countShortFast simple n k (w ++ [s]) (moveList (pointList (w.map signedStep).sum) s)
          (moveNorm (pointList (w.map signedStep).sum) s (taxiNorm (w.map signedStep).sum)) =
          countShort simple n k (w.map signedStep ++ [signedStep s]) := by
      simpa only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, moveList_eq, moveNorm_eq]
        using ih k (w ++ [s])
    simp only [h]

private theorem shortCount_eq (simple : Bool) (n : ℕ) : shortCount simple n = countShort simple n 0 [] := by
  have h0 : List.replicate dd 0 = pointList 0 := by
    rfl
  have hnorm : taxiNorm 0 = 0 := rfl
  simpa only [shortCount, h0, List.map_nil, List.sum_nil, hnorm] using countShortFast_eq simple n 0 []

/-- [PROVED] The signed coordinate choices multiply to the orbit size used in Section 4. -/
theorem signed_first_use_count (d j : ℕ) (hj : j ≤ d) :
    (∏ i ∈ Finset.range j, 2 * (d-i)) = 2^j * (d.factorial / (d-j).factorial) := by
  have h (k : ℕ) : (∏ i ∈ Finset.range k, 2 * (d-i)) = 2^k * d.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, pow_succ]; ring
  rw [h, ← Nat.factorial_mul_descFactorial hj, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

/-- [PROVED] The four oriented rooted simple polygon counts used in the short-length corrections. -/
theorem short_polygon_counts :
    polygonCount dd 4 = 360 ∧
    polygonCount dd 6 = 24120 ∧
    polygonCount dd 8 = 2539440 ∧
    polygonCount dd 10 = 342768240 := by
  have h (n : Nat) (hn : 4 ≤ n) :=
    (shortCount_eq true n).trans (countShort_polygon n hn)
  obtain ⟨v4, v6, v8, v10⟩ := MSF10.PolygonBudget.ShortWalks.simple_values
  exact ⟨(h 4 (by decide)).symm.trans v4,
    (h 6 (by decide)).symm.trans v6,
    (h 8 (by decide)).symm.trans v8,
    (h 10 (by decide)).symm.trans v10⟩

private theorem adjacency_add (f g : Site dd → ℝ) (x : Site dd) :
    adjacency (fun y => f y + g y) x = adjacency f x + adjacency g x := by
  simp [adjacency, Finset.sum_add_distrib]

private def walkMonomial (n : Nat) (x : Site dd) : ℝ := (20 : ℝ)^n * Jpow n x

private theorem adjacency_walkMonomial (n : Nat) (x : Site dd) :
    adjacency (walkMonomial n) x = walkMonomial (n+1) x := by
  unfold walkMonomial
  rw [adjacency_mul, Jpow_succ_eq, pow_succ]
  ring

private theorem nb_walkTerm0 (x : Site dd) :
    (nbCount 0 x : ℝ) = walkMonomial 0 x := by
  simp [nbCount_zero, walkMonomial, Jpow_zero_eq, originMass]

private theorem nb_walkTerm1 (x : Site dd) :
    (nbCount 1 x : ℝ) = walkMonomial 1 x := by
  rw [walkMonomial, Jpow_succ_eq, Jpow_zero_eq, adjacency_origin]
  ring

private theorem nb_walkTerm2 (x : Site dd) :
    (nbCount 2 x : ℝ) = (1 : ℝ) * walkMonomial 2 x + (-20 : ℝ) * walkMonomial 0 x := by
  have h := nb_recurrence_real 0 x
  norm_num at h
  rw [h]
  simp only [nb_walkTerm1, nb_walkTerm0, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  rw [show originMass x = walkMonomial 0 x by simp [walkMonomial, Jpow_zero_eq]]
  ring

private theorem nb_walkTerm3 (x : Site dd) :
    (nbCount 3 x : ℝ) = (1 : ℝ) * walkMonomial 3 x + (-39 : ℝ) * walkMonomial 1 x := by
  have h := nb_recurrence_real 1 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm2, nb_walkTerm1, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem nb_walkTerm4 (x : Site dd) :
    (nbCount 4 x : ℝ) = (1 : ℝ) * walkMonomial 4 x + (-58 : ℝ) * walkMonomial 2 x + (380 : ℝ) * walkMonomial 0 x := by
  have h := nb_recurrence_real 2 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm3, nb_walkTerm2, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem nb_walkTerm5 (x : Site dd) :
    (nbCount 5 x : ℝ) = (1 : ℝ) * walkMonomial 5 x + (-77 : ℝ) * walkMonomial 3 x + (1121 : ℝ) * walkMonomial 1 x := by
  have h := nb_recurrence_real 3 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm4, nb_walkTerm3, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem nb_walkTerm6 (x : Site dd) :
    (nbCount 6 x : ℝ) = (1 : ℝ) * walkMonomial 6 x + (-96 : ℝ) * walkMonomial 4 x + (2223 : ℝ) * walkMonomial 2 x + (-7220 : ℝ) * walkMonomial 0 x := by
  have h := nb_recurrence_real 4 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm5, nb_walkTerm4, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem nb_walkTerm7 (x : Site dd) :
    (nbCount 7 x : ℝ) = (1 : ℝ) * walkMonomial 7 x + (-115 : ℝ) * walkMonomial 5 x + (3686 : ℝ) * walkMonomial 3 x + (-28519 : ℝ) * walkMonomial 1 x := by
  have h := nb_recurrence_real 5 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm6, nb_walkTerm5, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem nb_walkTerm8 (x : Site dd) :
    (nbCount 8 x : ℝ) = (1 : ℝ) * walkMonomial 8 x + (-134 : ℝ) * walkMonomial 6 x + (5510 : ℝ) * walkMonomial 4 x + (-70756 : ℝ) * walkMonomial 2 x + (137180 : ℝ) * walkMonomial 0 x := by
  have h := nb_recurrence_real 6 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm7, nb_walkTerm6, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem nb_walkTerm9 (x : Site dd) :
    (nbCount 9 x : ℝ) = (1 : ℝ) * walkMonomial 9 x + (-153 : ℝ) * walkMonomial 7 x + (7695 : ℝ) * walkMonomial 5 x + (-140790 : ℝ) * walkMonomial 3 x + (679041 : ℝ) * walkMonomial 1 x := by
  have h := nb_recurrence_real 7 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm8, nb_walkTerm7, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem nb_walkTerm10 (x : Site dd) :
    (nbCount 10 x : ℝ) = (1 : ℝ) * walkMonomial 10 x + (-172 : ℝ) * walkMonomial 8 x + (10241 : ℝ) * walkMonomial 6 x + (-245480 : ℝ) * walkMonomial 4 x + (2023405 : ℝ) * walkMonomial 2 x + (-2606420 : ℝ) * walkMonomial 0 x := by
  have h := nb_recurrence_real 8 x
  norm_num at h
  rw [h]
  simp_rw [nb_walkTerm9, nb_walkTerm8, adjacency_add, adjacency_mul, adjacency_walkMonomial]
  ring

private theorem raw_return_even (n : Nat) :
    walkMonomial (2 * n) 0 = ((2*n).choose n * MSF10.PolygonBudget.returnMultinomial 10 n : Nat) := by
  rw [walkMonomial, simple_return_even, evenReturn, walkMoment_even]
  field_simp

private theorem raw_return_0 : walkMonomial 0 0 = 1 := by
  rw [show 0 = 2 * 0 by decide, raw_return_even]
  exact_mod_cast (show (2*0).choose 0 * MSF10.PolygonBudget.returnMultinomial 10 0 = 1 by decide +kernel)

private theorem raw_return_2 : walkMonomial 2 0 = 20 := by
  rw [show 2 = 2 * 1 by decide, raw_return_even]
  exact_mod_cast (show (2*1).choose 1 * MSF10.PolygonBudget.returnMultinomial 10 1 = 20 by decide +kernel)

private theorem raw_return_4 : walkMonomial 4 0 = 1140 := by
  rw [show 4 = 2 * 2 by decide, raw_return_even]
  exact_mod_cast (show (2*2).choose 2 * MSF10.PolygonBudget.returnMultinomial 10 2 = 1140 by decide +kernel)

private theorem raw_return_6 : walkMonomial 6 0 = 102800 := by
  rw [show 6 = 2 * 3 by decide, raw_return_even]
  exact_mod_cast (show (2*3).choose 3 * MSF10.PolygonBudget.returnMultinomial 10 3 = 102800 by decide +kernel)

private theorem raw_return_8 : walkMonomial 8 0 = 12310900 := by
  rw [show 8 = 2 * 4 by decide, raw_return_even]
  exact_mod_cast (show (2*4).choose 4 * MSF10.PolygonBudget.returnMultinomial 10 4 = 12310900 by decide +kernel)

private theorem raw_return_10 : walkMonomial 10 0 = 1797279120 := by
  rw [show 10 = 2 * 5 by decide, raw_return_even]
  exact_mod_cast (show (2*5).choose 5 * MSF10.PolygonBudget.returnMultinomial 10 5 = 1797279120 by decide +kernel)

private theorem nb_loop_4 : nbCount 4 (0 : Site dd) = 360 := by
  have h := nb_walkTerm4 (0 : Site dd)
  norm_num only [raw_return_0, raw_return_2, raw_return_4, raw_return_6, raw_return_8, raw_return_10] at h
  exact_mod_cast h

private theorem nb_loop_6 : nbCount 6 (0 : Site dd) = 30600 := by
  have h := nb_walkTerm6 (0 : Site dd)
  norm_num only [raw_return_0, raw_return_2, raw_return_4, raw_return_6, raw_return_8, raw_return_10] at h
  exact_mod_cast h

private theorem nb_loop_8 : nbCount 8 (0 : Site dd) = 3539160 := by
  have h := nb_walkTerm8 (0 : Site dd)
  norm_num only [raw_return_0, raw_return_2, raw_return_4, raw_return_6, raw_return_8, raw_return_10] at h
  exact_mod_cast h

private theorem nb_loop_10 : nbCount 10 (0 : Site dd) = 490593600 := by
  have h := nb_walkTerm10 (0 : Site dd)
  norm_num only [raw_return_0, raw_return_2, raw_return_4, raw_return_6, raw_return_8, raw_return_10] at h
  exact_mod_cast h

/-- [PROVED] The four rooted cyclically nonbacktracking counts in the short-length corrections. -/
theorem short_cyclic_counts :
    cyclicCount dd 4 = 360 ∧ cyclicCount dd 6 = 24120 ∧
    cyclicCount dd 8 = 2981880 ∧ cyclicCount dd 10 = 426331440 := by
  have hc2 : cyclicCount dd 2 = 0 := Nat.eq_zero_of_le_zero ((cyclicCount_le_nbCount dd 2).trans_eq nbCount_return_two)
  have hc4 : cyclicCount dd 4 = 360 := by
    have h := cyclic_stem_recurrence (n := 2) (by decide)
    change nbCount 4 (0 : Site dd) + cyclicCount dd 2 = cyclicCount dd 4 + 19 * nbCount 2 (0 : Site dd) at h
    rw [nb_loop_4, hc2, nbCount_return_two] at h
    omega
  have hc6 : cyclicCount dd 6 = 24120 := by
    have h := cyclic_stem_recurrence (n := 4) (by decide)
    change nbCount 6 (0 : Site dd) + cyclicCount dd 4 = cyclicCount dd 6 + 19 * nbCount 4 (0 : Site dd) at h
    rw [nb_loop_6, hc4, nb_loop_4] at h
    omega
  have hc8 : cyclicCount dd 8 = 2981880 := by
    have h := cyclic_stem_recurrence (n := 6) (by decide)
    change nbCount 8 (0 : Site dd) + cyclicCount dd 6 = cyclicCount dd 8 + 19 * nbCount 6 (0 : Site dd) at h
    rw [nb_loop_8, hc6, nb_loop_6] at h
    omega
  have hc10 : cyclicCount dd 10 = 426331440 := by
    have h := cyclic_stem_recurrence (n := 8) (by decide)
    change nbCount 10 (0 : Site dd) + cyclicCount dd 8 = cyclicCount dd 10 + 19 * nbCount 8 (0 : Site dd) at h
    rw [nb_loop_10, hc8, nb_loop_8] at h
    omega
  exact ⟨hc4, hc6, hc8, hc10⟩

private theorem return_mass_eq_even : returnMass = ∑' n, evenReturn n := by
  let f (n : ℕ) := Jpow n 0
  have heq : (fun n : ℕ => f (2 * n)) = evenReturn := funext simple_return_even
  have hoq : (fun n : ℕ => f (2 * n + 1)) = fun _ => 0 := funext simple_return_odd
  have he : Summable (fun n : ℕ => f (2 * n)) := heq ▸ evenReturn_summable
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) := hoq ▸ summable_zero
  change (∑' n, f n) = _
  rw [← tsum_even_add_odd he ho, heq, hoq, tsum_zero, add_zero]

private theorem return_first_eq_even :
    returnFirstMoment = ∑' n : ℕ, (2 * (n : ℝ)) * evenReturn n := by
  let f (n : ℕ) := (n : ℝ) * Jpow n 0
  have he : Summable (fun n : ℕ => f (2 * n)) := by
    simpa [f, simple_return_even] using evenReturn_first_summable
  have ho : Summable (fun n : ℕ => f (2 * n + 1)) := by simp [f, simple_return_odd]
  simpa [returnFirstMoment, f, simple_return_even, simple_return_odd] using (tsum_even_add_odd he ho).symm

/-- [PROVED] The return-walk interval and short counts give the outward-rounded strict budget
endpoint in dimension ten. -/
theorem pStar_polygon_budget_lt : polygonBudget dd pStar < 10087186 / 10^9 := by
  have hr := MSF10.PolygonBudget.returnMoment_bounds
  rw [← return_mass_eq_even, ← return_first_eq_even] at hr
  obtain ⟨_, _, hUlo, hUhi, hVhi⟩ := hr
  let Ulo : ℝ := 10595437476492 / 10^13
  let Uhi : ℝ := 10595437476493 / 10^13 + 59 / (4 * 160^4)
  let Vhi : ℝ := 1460636320326 / 10^13 + 118 / (3 * 160^3)
  let k : ℝ := 1 + 2*pStar + (1-pStar)*(-2/18 + 2/360)
  have hmass : 18/19 * returnMass - 1 ≤ 18/19 * Uhi - 1 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left hUhi (by norm_num)) _
  have hder : -returnMass / 10 + 81/95 * returnFirstMoment ≤ -Ulo/10 + 81/95 * Vhi := by
    exact add_le_add (by linarith only [hUlo]) (mul_le_mul_of_nonneg_left hVhi (by norm_num))
  have hw : (19/40 : ℝ) * (k * (18/19 * returnMass - 1) +
        (1-pStar)*(-returnMass/10 + 81/95*returnFirstMoment)) ≤
      19/40 * (k * (18/19 * Uhi - 1) + (1-pStar)*(-Ulo/10 + 81/95*Vhi)) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmass (by norm_num [k, pStar]))
      (mul_le_mul_of_nonneg_left hder (by norm_num [pStar]))) (by norm_num)
  have hp := pStar_polygon_series.2.2
  rw [weighted_cyclic_return.2] at hp
  refine (hp.trans (add_le_add_left hw _)).trans_lt ?_
  obtain ⟨ha4, ha6, ha8, ha10⟩ := short_polygon_counts
  obtain ⟨hc4, hc6, hc8, hc10⟩ := short_cyclic_counts
  norm_num [k, Ulo, Uhi, Vhi, Finset.sum_insert, polygonTerm, polygonWeight, pStar,
    ha4, ha6, ha8, ha10, hc4, hc6, hc8, hc10]

end PolygonBudgetProof

end Subcritical

open Subcritical

/-- [PROVED] [8], lines 88–114. The decoder recovers each genuine path or polygon and
the decoration is an injection into the corresponding nonbacktracking walks. -/
theorem subcrit01_proved : DecoderStatement dd := by
  exact decoder_correct

/-- [PROVED] [8], lines 78–86. The nonbacktracking resolvent has the walk-series form
and its pointwise limit at `q = 1/19` is `alpha * G`. -/
theorem subcrit02_proved : WalkResolvent Jpow G := by
  exact walk_resolvent_dd

/-- [PROVED] [8], lines 129–146. The three-state resolvent gives summability of the
restricted path count and the susceptibility bound whenever `Delta(p) > 0`. -/
theorem subcrit03_proved : delta dd = subcriticalPolynomial ∧ RestrictedWalkBound tau chi := by
  refine ⟨?_, restricted_count_proved, ?_⟩
  · funext p
    norm_num [delta, branching, dd, subcriticalPolynomial]
    ring
  · intro p hp
    refine ⟨(restricted_matrix_identity dd p).1, ?_, fun hΔ => ?_⟩
    · simpa only [mul_one] using (restricted_matrix_identity dd p).2
    · have hM := restricted_matrix_series (d := dd) (by decide) hp.1 hΔ
      have hpath := restricted_path_series_proved hp.1 hΔ
      have hτ := percolation_restricted_bound hp hpath.1
      exact ⟨hM.1, hM.2.1, hpath.1, hpath.2, hτ.1, hτ.2.trans_eq hpath.2⟩

/-- [PROVED] [8], lines 116–125, and Dec6 `claim:p2-comparison`, lines 77–80.
The square counts give the insertion factors, and at least half the steps use the improved factor. -/
theorem subcrit04_proved :
    SquareChoiceBounds dd 342 290 306 ∧ L₁ = 130269 / 129979 ∧ L₂ = 130285 / 129979 ∧
    ∀ w : List (Site dd), SimplePath w →
      (∀ i : ℕ, i + 1 < w.length →
        thirdBack (preceding false w i) = none ∨ thirdBack (preceding false w (i + 1)) = none) ∧
      w.length ≤ 2 * (Finset.univ.filter (fun i : Fin w.length =>
        thirdBack (preceding false w i) = none)).card := by
  exact ⟨square_choice_bounds_proved, by norm_num [L₁], by norm_num [L₂], improved_factor_sites_proved⟩

/-- [PROVED] Dec6 `claim:p2-comparison`, lines 60 and 76–80. The starting parameter
is the displayed harmonic-mean expression and its exact rational value. -/
theorem subcrit05_proved :
    pTwo = 2 * L₁ * L₂ / (19 * (L₁ + L₂)) ∧ pTwo = 16972096665 / 321732209477 := by
  norm_num [pTwo, L₁, L₂]

/-- [PROVED] The insertion factors and the strict comparison of the two rational parameters. -/
theorem subcritical_parameters_proved :
    L₁ = 130269 / 129979 ∧ L₂ = 130285 / 129979 ∧
    pStar = starParameter dd ∧ pStar = 130269 / 2469601 ∧ pStar < pTwo := by
  norm_num [L₁, L₂, pStar, pTwo, starParameter, branching, dd]

/-- [PROVED] The determinant margin and the strict positive-vector inequality at `pTwo`. -/
theorem subcritical_matrix_at_pTwo_proved :
    222 / 10^6 < subcriticalPolynomial pTwo ∧
    ∀ i, 0 < restrictedNumerator pTwo i ∧
      (pTwo • restrictedMatrix dd).mulVec (restrictedNumerator pTwo) i < restrictedNumerator pTwo i := by
  have hmargin : 222 / 10^6 < subcriticalPolynomial pTwo := by norm_num [subcriticalPolynomial, pTwo]
  have hΔ : 0 < delta dd pTwo := by norm_num [delta, branching, dd, pTwo]
  refine ⟨hmargin, fun i => ⟨?_, ?_⟩⟩
  · fin_cases i <;> norm_num [restrictedNumerator, pTwo]
  · have h := congrFun (restricted_matrix_identity dd pTwo).2 i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
    change restrictedNumerator pTwo i - (pTwo • restrictedMatrix dd).mulVec (restrictedNumerator pTwo) i =
      delta dd pTwo at h
    linarith

private theorem summable_tau_at_det {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hΔ : 0 < delta dd p) :
    Summable (tau p) := ((subcrit03_proved.2.2 p hp).2.2 hΔ).2.2.2.2.1

private theorem no_infinite_cluster {p : ℝ} (h : Summable (tau p)) :
    spreadLaw dd 1 {ω | (spreadCluster ω p (0 : Site dd)).Infinite} = 0 := by
  open scoped ENNReal in
  have : IsProbabilityMeasure (spreadLaw dd 1) := by unfold spreadLaw; infer_instance
  let event (x : Site dd) := {ω | x ∈ spreadCluster (R := 1) ω p 0}
  have hsum : (∑' x, spreadLaw dd 1 (event x)) ≠ ∞ := by
    have he (x : Site dd) : spreadLaw dd 1 (event x) = ENNReal.ofReal (tau p x) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := tau p) (fun _ => measureReal_nonneg) h]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_finite_setOfPred_mem (μ := spreadLaw dd 1) hsum
  exact ae_iff.mp hfin

private theorem lt_pc_of_delta_pos {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (hΔ : 0 < delta dd p) : p < pc := by
  have hc : Continuous (delta dd) := by unfold delta; fun_prop
  have hpos : ∀ᶠ q in 𝓝[>] p, 0 < delta dd q :=
    (hc.continuousAt.eventually (eventually_gt_nhds hΔ)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ q in 𝓝[>] p, q < 1 := (eventually_lt_nhds hp.2).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ q in 𝓝[>] p, q ∈ Ioi p := self_mem_nhdsWithin
  obtain ⟨q, hqp, hq1, hqΔ⟩ := (hgt.and (hlt.and hpos)).exists
  have hpq : p < q := hqp
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hpq.le, hq1.le⟩
  have hzero := no_infinite_cluster (summable_tau_at_det hq hqΔ)
  have hle : (⟨q, hq⟩ : unitInterval) ≤ spreadPc dd 1 := by
    apply le_sInf
    intro p' hp'
    by_contra! hbad
    have hsub : {ω | (spreadCluster (R := 1) ω (p' : ℝ) (0 : Site dd)).Infinite} ⊆
        {ω | (spreadCluster ω q (0 : Site dd)).Infinite} := by
      intro ω hω
      refine hω.mono ?_
      intro x hx
      exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.trans hbad.le⟩) _ _ hx
    exact (not_lt_of_ge ((measure_mono hsub).trans_eq hzero)) hp'
  exact hpq.trans_le hle

/-- [PROVED] The positive determinant yields finite susceptibility and strict subcriticality at `pTwo`. -/
theorem pTwo_subcritical_proved : Summable (tau pTwo) ∧ pTwo < pc := by
  have hp : pTwo ∈ Ico (0 : ℝ) 1 := by norm_num [pTwo]
  have hΔ : 0 < delta dd pTwo := by norm_num [pTwo, delta, branching]
  exact ⟨summable_tau_at_det ⟨hp.1, hp.2.le⟩ hΔ, lt_pc_of_delta_pos hp hΔ⟩

/-- [PROVED] Dec6 `claim:p2-comparison` and `claim:p2-subcritical`, lines 76–81.
The sharpened Green bound holds at the strictly subcritical starting parameter. -/
theorem subcrit06_proved :
    (∀ x, tau pTwo x ≤ alpha * G x) ∧
    222 / 10^6 < subcriticalPolynomial pTwo ∧ Summable (tau pTwo) ∧ pTwo < pc := by
  refine ⟨fun x => ?_, subcritical_matrix_at_pTwo_proved.1, pTwo_subcritical_proved⟩
  exact (pTwo_walk_comparison x).trans_eq (by norm_num [alpha])

/-- [PROPOSITION] [8], §3. The rejection charges bound susceptibility from below in dimension ten. -/
def subcrit07 : Prop := RejectionBound tau chi

/-- [PROPOSITION] [8], `eq:series`, lines 208–265. The exact evaluation bounds the
dimension-ten polygon budget at `pStar`. -/
def subcrit08 : Prop := PolygonSeriesBound dd pStar (10087186 / 10^9)

/-- [PROVED] The polygon-series estimate of Section 4 in dimension ten. -/
theorem subcrit08_proved : subcrit08 := by
  have hq : (branching dd)⁻¹ = (1 / 19 : ℝ) := by norm_num [branching]
  simp only [subcrit08, PolygonSeriesBound, hq]
  exact ⟨pStar_polygon_series.1, pStar_polygon_series.2.1, pStar_polygon_series.2.2,
    pStar_polygon_budget_lt⟩

/-- [PROVED] The polygon enclosure used in the numerical certificate is unconditional. -/
theorem pStarPolygonBudget_lt : pStarPolygonBudget < 10087186 / 10^9 :=
  pStar_polygon_budget_lt

private theorem tau_nonneg (p : ℝ) (x : Site dd) : 0 ≤ tau p x := measureReal_nonneg

private theorem tau_param_mono {p q : ℝ} (hpq : p ≤ q) (x : Site dd) : tau p x ≤ tau q x := by
  let : IsProbabilityMeasure (spreadLaw dd 1) := by unfold spreadLaw; infer_instance
  unfold tau Measure.real
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.trans hpq⟩) _ _ hω

private theorem tau_root (p : ℝ) : tau p 0 = 1 := by
  let : IsProbabilityMeasure (spreadLaw dd 1) := by unfold spreadLaw; infer_instance
  have hset : {ω | (0 : Site dd) ∈ spreadCluster (R := 1) ω p 0} = univ := by
    ext ω
    exact iff_of_true Relation.ReflTransGen.refl (mem_univ _)
  simp [tau, hset]

private theorem chi_one_le {p : ℝ} (hp : Summable (tau p)) : 1 ≤ chi p := by
  rw [← tau_root p]
  exact hp.le_tsum 0 fun x _ => tau_nonneg p x

/-- [PROVED] Expected open attempts at the root and at the accepted nonroot sites, together
with the accepted/rejected partition, give the identity `eq:budget` of [8]. -/
theorem rejection_budget_identity_proved {p : ℝ} (hτ : Summable (tau p))
    (openAttempts : Site dd → ℝ) (expectedRejections : ℝ)
    (hroot : openAttempts 0 = 20 * p)
    (hother : ∀ x ≠ 0, openAttempts x = 19 * p * tau p x)
    (hpartition : (∑' x, openAttempts x) = chi p - 1 + expectedRejections) :
    expectedRejections = 20 * p + (19 * p - 1) * (chi p - 1) := by
  have he (x : Site dd) : openAttempts x = 19 * p * tau p x + (if x = 0 then p else 0) := by
    by_cases hx : x = 0
    · subst x
      simp [hroot, tau_root]
      ring
    · simp [hx, hother x hx]
  have hfin : Summable (fun x : Site dd => if x = 0 then p else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun x hx => by simp_all
  simp_rw [he] at hpartition
  rw [(hτ.mul_left (19 * p)).tsum_add hfin, tsum_mul_left, tsum_ite_eq] at hpartition
  change 19 * p * chi p + p = _ at hpartition
  linarith

/-- [PROVED] Section 3's rejection accounting and per-ancestor charge imply the budget inequality. -/
private theorem rejectionBound_of_accounting (expectedRejections : ℝ → ℝ)
    (haccount : ∀ p ∈ Icc (0 : ℝ) 1, Summable (tau p) →
      expectedRejections p = 20 * p + (19 * p - 1) * (chi p - 1))
    (hcharge : ∀ p ∈ Icc (0 : ℝ) 1, Summable (tau p) → Summable (polygonTerm dd p) →
      expectedRejections p ≤ polygonBudget dd p + (18 / 20) * polygonBudget dd p * (chi p - 1)) :
    subcrit07 := by
  intro p hp hτ hpoly B₀ hB
  have hχ := chi_one_le hτ
  have hcompare := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 18 / 20)) (sub_nonneg.mpr hχ)
  have hbudget := (hcharge p hp hτ hpoly).trans (add_le_add hB hcompare)
  rw [haccount p hp hτ] at hbudget
  have hD : 2 * (dd : ℝ) = 20 := by norm_num
  have hs : branching dd = 19 := by norm_num [branching]
  simp only [hD, hs, show (20 : ℝ) - 2 = 18 by norm_num]
  change 20 * p - B₀ ≤ (18 * B₀ / 20 - (19 * p - 1)) * (chi p - 1) ∧
    (0 < 20 * p - B₀ → 0 < 18 * B₀ / 20 - (19 * p - 1) →
      1 + (20 * p - B₀) / (18 * B₀ / 20 - (19 * p - 1)) ≤ chi p)
  have hle : 20 * p - B₀ ≤ (18 * B₀ / 20 - (19 * p - 1)) * (chi p - 1) := by
    nlinarith only [hbudget]
  refine ⟨hle, fun _ hc => ?_⟩
  have hquot : (20 * p - B₀) / (18 * B₀ / 20 - (19 * p - 1)) ≤ chi p - 1 :=
    (div_le_iff₀ hc).mpr (by simpa only [mul_comm (chi p - 1)] using hle)
  linarith

/-- [PROVED] The breadth-first tree-coin exploration proves the rejection bound of [8, §3]. -/
theorem subcrit07_proved : subcrit07 := by
  let expectation (p : ℝ) :=
    if hp : p ∈ Icc (0 : ℝ) 1 then
      (∫⁻ ω, rejectionCount (d := dd) ⟨p, hp⟩ ω ∂Exploration.labelLaw (Attempt dd)).toReal
    else 0
  apply rejectionBound_of_accounting expectation
  · intro p hp hτ
    dsimp only [expectation]
    rw [dite_eq_left hp]
    exact (coin_budget_identity ⟨p, hp⟩ hτ).2
  · intro p hp hτ hpoly
    dsimp only [expectation]
    rw [dite_eq_left hp]
    exact coin_charge_bound ⟨p, hp⟩ hτ hpoly

/-- [PROVED] The rational Section 3 bound and its strict endpoint follow from the budget inequality
and the dimension-ten polygon enclosure. -/
theorem subcritical_chi_lower_proved :
    12986894337683607 / 84550960847537 ≤ chi pStar ∧ 15359 / 100 < chi pStar := by
  have hpoly := subcrit08_proved
  have hp : pStar ∈ Icc (0 : ℝ) 1 := by norm_num [pStar]
  have hτ := summable_tau_at_det hp (by norm_num [pStar, delta, branching])
  have h := (subcrit07_proved pStar hp hτ hpoly.1 (10087186 / 10^9) hpoly.2.2.2.le).2
  have hD : 2 * (dd : ℝ) = 20 := by norm_num
  have hs : branching dd = 19 := by norm_num [branching]
  simp only [hD, hs, show (20 : ℝ) - 2 = 18 by norm_num] at h
  change (0 < 20 * pStar - 10087186 / 10^9 →
    0 < 18 * (10087186 / 10^9) / 20 - (19 * pStar - 1) →
    1 + (20 * pStar - 10087186 / 10^9) /
      (18 * (10087186 / 10^9) / 20 - (19 * pStar - 1)) ≤ chi pStar) at h
  have hlo := h (by norm_num [pStar]) (by norm_num [pStar])
  have heq : 1 + (20 * pStar - 10087186 / 10^9) / (18 * (10087186 / 10^9) / 20 - (19 * pStar - 1)) =
      12986894337683607 / 84550960847537 := by norm_num [pStar]
  rw [heq] at hlo
  exact ⟨hlo, (by norm_num : (15359 : ℝ) / 100 < 12986894337683607 / 84550960847537).trans_le hlo⟩

/-- [PROPOSITION] [8], Theorem 1 and `eq:green`, lines 32–55, 143–146 and 253–265. The exact
dimension-ten parameter has the Green bound, finite susceptibility and both susceptibility endpoints. -/
def subcrit09 : Prop :=
  pStar = starParameter dd ∧ pStar = 130269 / 2469601 ∧ 0 < delta dd pStar ∧ pStar < pc ∧
  Summable (tau pStar) ∧
  (∀ x, tau pStar x ≤ alpha * G x) ∧
  12986894337683607 / 84550960847537 ≤ chi pStar ∧
  15359 / 100 < chi pStar ∧ chi pStar < 388283 / 100

/-- [PROVED] The rejection inequality and polygon enclosure give the dimension-ten endpoints at `pStar`. -/
theorem subcrit09_proved : subcrit09 := by
  have hp : pStar ∈ Ico (0 : ℝ) 1 := by norm_num [pStar]
  have hp' : pStar ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hΔ : 0 < delta dd pStar := by norm_num [pStar, delta, branching]
  have hτ := summable_tau_at_det hp' hΔ
  have hlo := subcritical_chi_lower_proved
  refine ⟨subcritical_parameters_proved.2.2.1, subcritical_parameters_proved.2.2.2.1,
    hΔ, lt_pc_of_delta_pos hp hΔ, hτ, ?_, hlo.1, hlo.2, ?_⟩
  · intro x
    exact (tau_param_mono subcritical_parameters_proved.2.2.2.2.le x).trans (subcrit06_proved.1 x)
  · have hχ := ((subcrit03_proved.2.2 pStar hp').2.2 hΔ).2.2.2.2.2
    exact hχ.trans_lt (by norm_num [pStar, restrictedNumerator, delta, branching])

/-- [PROPOSITION] [8], Theorem 1, lines 44–55 and 259–264, and Dec6
`claim:p2-comparison`, lines 76–80. Monotonicity transfers the strict lower endpoint to `pTwo`. -/
def subcrit10 : Prop := pStar < pTwo ∧ chi pStar ≤ chi pTwo ∧ 15359 / 100 < chi pStar

/-- [PROVED] The rejection estimate transfers to the larger parameter. -/
theorem subcrit10_proved : subcrit10 := by
  have hτ := pTwo_subcritical_proved.1
  have hp := subcritical_parameters_proved.2.2.2.2
  have hmono := tau_param_mono hp.le
  have hstar := Summable.of_nonneg_of_le (tau_nonneg _) hmono hτ
  exact ⟨hp, hstar.tsum_le_tsum hmono hτ, (subcritical_chi_lower_proved).2⟩

/-- [PROPOSITION] [8], lines 78–146. The decoder, walk resolvent, square choices and three-state
bound specialize to dimension nine.
-- unused by the dimension-ten theorem -/
def subcrit11 : Prop :=
  DecoderStatement 9 ∧ WalkResolvent walkPowerNine greenNine ∧
  SquareChoiceBounds 9 272 226 240 ∧ RestrictedWalkBound tauNine chiNine

/-- [PROPOSITION] [8], `eq:budget` and `eq:series`, lines 158–265. The rejection-budget
lower bound and the polygon budget evaluation specialize to dimension nine.
-- unused by the dimension-ten theorem -/
def subcrit12 : Prop :=
  RejectionBound tauNine chiNine ∧ PolygonSeriesBound 9 (starParameter 9) (13515186 / 10^9)

/-- [PROPOSITION] [8], Theorem 1 and `eq:green`, lines 32–55, 143–146 and 253–265. The exact
dimension-nine parameter has the Green bound, finite susceptibility and both susceptibility endpoints.
-- unused by the dimension-ten theorem -/
def subcrit13 : Prop :=
  let p := starParameter 9
  p = 83475 / 1415233 ∧ 0 < delta 9 p ∧ p < pcNine ∧ Summable (tauNine p) ∧
  (∀ x, tauNine p x ≤ (1 - 1 / 17) * greenNine x) ∧
  2244874143795277 / 19739849637784 ≤ chiNine p ∧
  11372 / 100 < chiNine p ∧ chiNine p < 282850 / 100

end MSF10
