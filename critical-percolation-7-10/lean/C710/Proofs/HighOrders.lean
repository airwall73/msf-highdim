module

public import C710.Proofs.MultiplierLimit

@[expose] public section


/-! Keep the high orders of one dominating product in each finite sum. -/
noncomputable section
namespace C710.Deconvolution.Jet

open Finset

variable {H : ℕ → ℝ} {n m : ℕ} {C B x y r : ℝ}

/-- D06, lines 357–364. An empty product represents a purely low term.
The factors used below are r^(j−2) times a high derivative size. -/
def Term (H : ℕ → ℝ) (n : ℕ) (C x : ℝ) : Prop :=
  ∃ (h : ℕ) (j : Fin h → ℕ), (∀ i, 3 ≤ j i) ∧ (∑ i, j i) ≤ n ∧ x ≤ C * ∏ i, H (j i)

theorem empty (h : x ≤ C) : Term H n C x :=
  ⟨0,Fin.elim0,fun i => Fin.elim0 i,by simp,by simpa using h⟩

theorem Term.mono (h : Term H n C x) (hxy : y ≤ x) : Term H n C y := by
  obtain ⟨u,j,hj,hn,h⟩ := h
  exact ⟨u,j,hj,hn,hxy.trans h⟩

theorem Term.order (h : Term H n C x) (hn : n ≤ m) : Term H m C x := by
  obtain ⟨u,j,hj,hk,h⟩ := h
  exact ⟨u,j,hj,hk.trans hn,h⟩

theorem Term.scale (h : Term H n C x) (hB : 0 ≤ B) : Term H n (B*C) (B*x) := by
  obtain ⟨u,j,hj,hn,h⟩ := h
  exact ⟨u,j,hj,hn,by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hB⟩

theorem Term.add (hx : Term H n C x) (hy : Term H n B y) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    Term H n (C+B) (x+y) := by
  obtain ⟨u,i,hi,hu,hx⟩ := hx
  obtain ⟨v,j,hj,hv,hy⟩ := hy
  rcases le_total (∏ a, H (i a)) (∏ b, H (j b)) with h|h
  · exact ⟨v,j,hj,hv,by rw [add_mul]; exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left h hC)) hy⟩
  · exact ⟨u,i,hi,hu,by rw [add_mul]; exact add_le_add hx (hy.trans (mul_le_mul_of_nonneg_left h hB))⟩

theorem sum {ι : Type} {X A : ι → ℝ} (t : Finset ι) (hA : ∀ i ∈ t, 0 ≤ A i)
    (h : ∀ i ∈ t, Term H n (A i) (X i)) :
    Term H n (∑ i ∈ t, A i) (∑ i ∈ t, X i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [sum_empty]; exact empty le_rfl
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have h' : ∀ j ∈ t, 0 ≤ A j := fun j hj => hA j (mem_insert_of_mem hj)
    exact (h i (mem_insert_self ..)).add (ih h' (fun j hj => h j (mem_insert_of_mem hj)))
      (hA i (mem_insert_self ..)) (sum_nonneg h')

/-- D06, lines 357–364. A factor of order m costs nothing in the
high-order list below order three, and is prepended otherwise. -/
theorem Term.factor (h : Term H n C x) (hx : 0 ≤ x) (hB : 0 ≤ B) (hH : 0 ≤ H m)
    (hl : m < 3 → y ≤ B) (hh : 3 ≤ m → y ≤ B * H m) :
    Term H (n+m) (B*C) (y*x) := by
  rcases lt_or_ge m 3 with hm|hm
  · exact ((h.scale hB).order (Nat.le_add_right _ _)).mono (mul_le_mul_of_nonneg_right (hl hm) hx)
  obtain ⟨u,j,hj,hn,h⟩ := h
  refine ⟨u+1,Fin.cons m j,?_,?_,?_⟩
  · exact Fin.cases hm hj
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    omega
  · simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    exact (mul_le_mul (hh hm) h hx (mul_nonneg hB hH)).trans (le_of_eq (by ring))

theorem single (hB : 0 ≤ B) (hH : 0 ≤ H m) (hl : m < 3 → x ≤ B)
    (hh : 3 ≤ m → x ≤ B * H m) : Term H m B x := by
  simpa using (empty (H := H) (n := 0) (le_refl (1:ℝ))).factor zero_le_one hB hH hl hh

end C710.Deconvolution.Jet
