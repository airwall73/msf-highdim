module

public import C710.Proofs.PlacementData

@[expose] public section


/-! Ordinary and exceptional pairs on both sides of a given mark. -/

noncomputable section
namespace C710.Isolation

open Blocks Marks Routes
open scoped ENNReal

variable {d n : ℕ} {S : Set (Site d)} {p : unitInterval} {a b : ℝ} {e f : Tag}
  {W : PositiveKernel d} {r M : ℝ≥0∞}

local notation "K" => placed S p n a b e f

/-- L10, lines 214–218. All first blocks away from the chosen layers are intact. -/
theorem ordinary_P (i : ℕ) (he : 2*i+1 ≠ e.1) (hf : 2*i+1 ≠ f.1) :
    (K).P i = (original S p).P i := by
  funext u v
  simp [placed,insertions,both,singleMark,he,hf]

/-- L10, lines 214–218. The same assertion for Q+H. -/
theorem ordinary_Q (i : ℕ) (he : 2*i+2 ≠ e.1) (hf : 2*i+2 ≠ f.1) :
    (K).Q i = (original S p).Q i := by
  funext u v
  simp [placed,insertions,both,singleMark,he,hf]

/-- L10, lines 214–218. On the left, both tag indices 2j+1 and 2j+2
give the same exceptional index (f.1-1)/2. -/
theorem placed_front (h : Admissible S) (hb : blockBound S p r) (hM : 1 ≤ M) (hr : r ≤ 1)
    (hl : PiecesAt K W n e (fun _ _ z => z ≤ M)) (i : ℕ) (hi : i ≤ n) (he : 2*i < e.1) :
    Cost ((K).front i) (M*M*r^(i-1)) := by
  apply Chain.front_marked K i ((f.1-1)/2) hM hr (hl.left (by omega))
  intro j hj
  split
  · exact hl.forward j (by omega) (by omega)
  rw [ordinary_P j (by omega) (by omega),ordinary_Q j (by omega) (by omega)]
  exact (ordinary h hb).2.1

/-- L10, lines 214–218. In the opposite direction the pair is
indexed by (f.1-2)/2 since it starts with the next B₁. -/
theorem placed_back (h : Admissible S) (hb : blockBound S p r) (hM : 1 ≤ M) (hr : r ≤ 1)
    (hl : PiecesAt K W n e (fun _ _ z => z ≤ M)) (i j : ℕ)
    (hi : i+j = n) (he : e.1 < 2*i+2) :
    Cost ((K).back i j) (M*M*r^(j-1)) := by
  apply Chain.back_marked K i j ((f.1-2)/2) hM hr (hl.right (by omega))
  intro k hk hk'
  split
  · exact hl.backward k (by omega) (by omega)
  rw [ordinary_P (k+1) (by omega) (by omega),ordinary_Q k (by omega) (by omega)]
  exact (ordinary h hb).2.2

/-- LADDER, lines 211–218. Two exterior losses and at most one
interior pair, uniformly down to the first order. -/
theorem two_losses (M : ℝ≥0∞) (hr : r ≤ 1) {i j : ℕ} (hi : n ≤ i+j+1) :
    M*M*r^(i-1) * (M*M*r^(j-1) * M) ≤ M^5 * r^(n-3) := by
  calc
    _ = M^5 * r^(i-1+(j-1)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le hr (by omega))

/-- LADDER, lines 211–218. An end cut leaves just one exterior. -/
theorem end_loss (hM : 1 ≤ M) (hr : r ≤ 1) :
    M*M*r^(n-1) * M ≤ M^5 * r^(n-3) := by
  rw [mul_right_comm, ← sq, ← pow_succ]
  exact mul_le_mul' (pow_le_pow_right₀ hM (by decide))
    (pow_le_pow_of_le_one bot_le hr (by omega))

end C710.Isolation
