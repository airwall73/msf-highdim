import Insertion.Bridge

/-! B05 and BUDGET, lines 938–951. Sum the actual tree coin events by generation.
Attempt words are nonempty, so index zero denotes a child of the root. -/
noncomputable section
namespace C710.Search

open MeasureTheory Numeric StartingPoint Punctured
open MSF10.Subcritical MSF10.Exploration
open scoped Classical ENNReal
open private nonroot_retained_mean vertexWord childEquiv prependDirections
  coinOpenAttempt_measure card_prependDirections vertexWord_nb coinRetained_none
  coinRetained_some tsum_option_ennreal coinOpenAttempt_partition measurableSet_coinRejected
  from MSF10.Subcritical

abbrev Word := Attempt 10
abbrev μ := labelLaw Word

def acceptance (a : Word) := μ {ω | coinAccepted earlier ω a}
def rejection (a : Word) := μ {ω | coinRejected earlier ω a}
def success (a : Word) := μ {ω | coinOpenAttempt earlier ω a}

def layer (f : Word → ℝ≥0∞) (n : ℕ) := ∑' a : Word, if a.val.length = n+1 then f a else 0

def mean (f : Word → ℝ≥0∞) (n : ℕ) := (layer f n).toReal

theorem layers (f : Word → ℝ≥0∞) : ∑' n, layer f n = ∑' a, f a := by
  unfold layer
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  have h := List.length_pos_iff.mpr a.2.1
  have he (n : ℕ) : a.val.length = n+1 ↔ a.val.length-1 = n := by omega
  simp_rw [he]
  simp

theorem finite_layer {f : Word → ℝ≥0∞} (h : ∑' a, f a ≠ ⊤) (n : ℕ) : layer f n ≠ ⊤ := by
  rw [← layers] at h
  exact ne_top_of_le_ne_top h (ENNReal.le_tsum n)

theorem sum_finite {f : ℕ → ℝ≥0∞} (h : ∑' n, f n ≠ ⊤) :
    HasSum (fun n => (f n).toReal) (∑' n, f n).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top h (ENNReal.le_tsum n))]
  exact (ENNReal.summable_toReal h).hasSum

theorem summable_tau : Summable (MSF10.tau (earlier : ℝ)) := by
  have hp : earlier < start := by change pStar < pTwo; norm_num [pStar, pTwo]
  exact (Bootstrap.nn_sum (hp.trans NoSquare.start_below)).congr fun x =>
    (Transfer.tau_eq earlier x).symm

theorem accepted_total : (∑' a, acceptance a) ≠ ⊤ ∧
    (∑' a, acceptance a).toReal = (susceptibility earlier).toReal - 1 := by
  have hp : earlier < start := by change pStar < pTwo; norm_num [pStar, pTwo]
  have hs := hp.trans NoSquare.start_below
  rw [susceptibility_eq hs, ENNReal.toReal_ofReal (chi_pos hs).le, ← Transfer.chi_eq]
  exact nonroot_retained_mean earlier summable_tau

theorem rejected_finite : (∑' a, rejection a) ≠ ⊤ := by
  have h := (coin_budget_identity earlier summable_tau).1
  rw [lintegral_rejectionCount] at h
  exact h

private theorem partition (n : ℕ) :
    layer success n = layer rejection n + layer acceptance n := by
  unfold layer
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun a => ?_
  by_cases ha : a.val.length = n+1
  · simp only [ha, ite_true, success, rejection, acceptance, (coinOpenAttempt_partition earlier a).1,
      measure_union (coinOpenAttempt_partition earlier a).2 (measurableSet_coinRejected _ _),
      add_comm]
  · simp [ha]

def depth (u : Option Word) := (vertexWord u).length

theorem depth_some (a : Word) : depth (some a) = a.val.length := rfl

theorem depth_pos (a : Word) : depth (some a) ≠ 0 := (List.length_pos_iff.mpr a.2.1).ne'

private theorem step (n : ℕ) :
    layer success n = (if n = 0 then 20 * ENNReal.ofReal pStar else 0) +
      19 * ENNReal.ofReal pStar * ∑' a : Word, if a.val.length = n then acceptance a else 0 := by
  let f := fun a : Word => if a.val.length = n+1 then success a else 0
  let mass (v : Option Word) := μ {ω | coinRetained earlier ω v}
  let par := (walkSearch 10).parent
  have hfiber (v : Option Word) :
      (∑' a : {a // par a = v}, f a.val) = if depth v = n then
        (if v = none then 20 else 19) * (ENNReal.ofReal pStar * mass v) else 0 := by
    rw [← (childEquiv v).tsum_eq (fun a : {a // par a = v} => f a.val)]
    have he (e : ↥(prependDirections (vertexWord v))) :
        f ((childEquiv v) e).val =
          if depth v = n then ENNReal.ofReal pStar * mass v else 0 := by
      have hl : ((childEquiv v) e).val.val.length = depth v + 1 := rfl
      dsimp only [f, mass, success]
      simp only [hl, Nat.succ.injEq, coinOpenAttempt_measure, ((childEquiv v) e).2]
      rw [mul_comm]
      rfl
    simp_rw [he, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
      card_prependDirections (vertexWord_nb v).1]
    cases v with
    | none => simp [vertexWord, mul_ite]
    | some a => simp [vertexWord, a.2.1, mul_ite]
  change (∑' a, f a) = _
  have split : (∑' a, f a) = ∑' v : Option Word, ∑' a : {a // par a = v}, f a.val :=
    ((Equiv.sigmaFiberEquiv par).tsum_eq f).symm.trans
      (ENNReal.tsum_sigma fun v (a : {a // par a = v}) => f a.val)
  rw [split]
  simp_rw [hfiber, tsum_option_ennreal]
  simp only [mass, coinRetained_none, Set.ofPred_true, measure_univ, mul_one, ite_true,
    reduceCtorEq, ite_false, coinRetained_some, depth_some, acceptance,
    show depth none = 0 from rfl, eq_comm (a := 0) (b := n), ← mul_assoc,
    ← ENNReal.tsum_mul_left, mul_ite, mul_zero]

/-- B05, lines 938–946. The three expectations come from the search with
fresh coins, at each actual word length. -/
theorem exploration : Charges.Exploration pStar (susceptibility earlier).toReal
    (mean acceptance) (mean success) (mean rejection) := by
  have hn := accepted_total.1
  refine ⟨?_, fun _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · rw [← accepted_total.2, ← layers]
    exact sum_finite (by rwa [layers])
  · have h (a : Word) : a.val.length ≠ 0 := depth_pos a
    simp [mean, step, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ pStar by
      norm_num [pStar])]
  · intro n
    rw [mean, step]
    simp [mean, layer, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ pStar by
      norm_num [pStar])]
  · intro n
    exact (congrArg ENNReal.toReal (partition n)).trans
      (ENNReal.toReal_add (finite_layer rejected_finite n) (finite_layer hn n))

end C710.Search
