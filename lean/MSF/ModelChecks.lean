import Mathlib

/-! The two private selectors are copied verbatim. This module path lets
`MSF.Highdim.StatementsB` resolve its `open private` command. -/

noncomputable section
namespace WP2.ModelChecks
open MeasureTheory Set
open scoped Classical NNReal BigOperators

/-- This is the same choice on predicates that occurs in `nextEdge`. -/
private def chooseEdge {α : Type*} (fallback : α) (A : Set α) : α :=
  if h : ∃ a, a ∈ A then h.choose else fallback

/-- The set of minimizers is finite even on ties. Passing through finite
subsets makes the *original* classical selector a measurable function. -/
private theorem measurable_chooseEdge {α Ω : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSpace Ω] {A : Ω → Set α} (fallback : α)
    (hm : Measurable A) (hf : ∀ ω, (A ω).Finite) :
    Measurable (fun ω => chooseEdge fallback (A ω)) := by
  let F (ω : Ω) := (hf ω).toFinset
  have hF : Measurable F := measurable_finset_iff.2 fun a => by
    simpa [F] using (measurable_set_iff.1 hm a)
  have hselect := measurable_of_countable (fun s : Finset α => chooseEdge fallback (s : Set α))
  simpa [Function.comp_def, F] using hselect.comp hF

end WP2.ModelChecks
