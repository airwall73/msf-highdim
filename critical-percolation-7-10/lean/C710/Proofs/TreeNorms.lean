module

public import C710.Proofs.TreeMean
public import C710.Proofs.LineCapacity

@[expose] public section


/-! The exact translated rooted-graph inequality (8), including zero norms. -/

noncomputable section
namespace C710.Packing

open Finset Lace

variable {d k : ℕ} {f : Site d → ℝ}

/-- TREE, lines 228–237. The counting norm including the supremum
at zero capacity, for functions satisfying Fits. -/
def edgeNorm (k : ℕ) (f : Site d → ℝ) : ℝ :=
  if k = 0 then sSup (Set.range fun y => |f y|)
  else (∑' y, |f y| ^ (100/(k:ℝ))) ^ ((k:ℝ)/100)

/-- TREE, lines 241–243. Unused factors cost their supremum, with no
summability condition and no divisions by a possibly vanishing supremum. -/
theorem sup_weight (hf : Fits 0 f) : Weight 0 f (edgeNorm 0 f) (fun _ => 0) := by
  obtain ⟨C,hC⟩ := (show ∃ C, ∀ x, |f x| ≤ C from hf)
  have hb : BddAbove (Set.range fun y => |f y|) := ⟨C,by rintro _ ⟨x,rfl⟩; exact hC x⟩
  have hs (x) : |f x| ≤ edgeNorm 0 f := le_csSup hb ⟨x,rfl⟩
  refine ⟨(abs_nonneg _).trans (hs 0),fun _ => le_rfl,by simp,fun y => ?_⟩
  rw [pow_zero,mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (hs _) _

/-- TREE, lines 238–243. Removing a zero mass leaves a zero factor.
This identity also holds for an identically zero line. -/
theorem weight_cancel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (a/b) = a := by
  by_cases h : b = 0
  · have ha' : a = 0 := by linarith
    simp [ha']
  exact mul_div_cancel₀ _ h

/-- TREE, lines 238–243. For positive capacity use the normalized
100/k power. Taking one factor for each of its k copies recovers
the hundredth power of the original absolute value. -/
theorem power_weight (hk : k ≠ 0) (hf : Fits k f) :
    ∃ w, Weight k f (edgeNorm k f) w := by
  let g := fun y => |f y| ^ (100/(k:ℝ))
  let B := ∑' y, g y
  have hn (y) : 0 ≤ g y := by unfold g; positivity
  have hs : Summable g := by simpa only [Fits,ite_eq_right hk] using hf
  have hb : 0 ≤ B := tsum_nonneg hn
  have he : edgeNorm k f = B ^ ((k:ℝ)/100) := by rw [edgeNorm,ite_eq_right hk]
  refine ⟨fun y => g y / B,?_,fun y => div_nonneg (hn _) hb,?_,?_⟩
  · rw [he]
    positivity
  · intro s
    rw [← sum_div]
    rcases hb.eq_or_lt with h|h
    · simp [← h]
    rw [div_le_iff₀ h,one_mul]
    exact hs.sum_le_tsum s (fun y _ => hn y)
  intro y
  have he' : edgeNorm k f ^ 100 = B^k := by
    rw [he,← Real.rpow_mul_natCast hb,show ((k:ℝ)/100) * ((100:ℕ):ℝ) = k by norm_num,
      Real.rpow_natCast]
  rw [he',← mul_pow,weight_cancel (hn y) (hs.le_tsum y (fun _ _ => hn _))]
  change _ ≤ (|f y| ^ (100/(k:ℝ)))^k
  rw [← Real.rpow_mul_natCast (abs_nonneg _),div_mul_cancel₀ _ (by exact_mod_cast hk : (k:ℝ) ≠ 0)]
  norm_num

/-- TREE, lines 228–243. Both conventions yield normalized weights. -/
theorem has_weight (hf : Fits k f) : ∃ w, Weight k f (edgeNorm k f) w := by
  by_cases h : k = 0
  · subst k
    exact ⟨_,sup_weight hf⟩
  exact power_weight h hf

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {cap : E → ℕ}

/-- TREE, lines 228–243. The translated inequality for any supplied
packing. All fixed offsets may be chosen independently. -/
theorem of_packing (r : V) (hp : Packed (liftEnd cap u) (liftEnd cap v) 100)
    (f : E → Site d → ℝ) (hf : ∀ e, Fits (cap e) (f e)) (c : E → Site d) :
    Summable (fun x : Rooted (Site d) r => ∏ e, |f e (delta u v c x e)|) ∧
    (∑' x : Rooted (Site d) r, ∏ e, |f e (delta u v c x e)|) ≤ ∏ e, edgeNorm (cap e) (f e) := by
  choose w hw using fun e => has_weight (hf e)
  have hs := finite_tree (r := r) hp c f w _ hw
  have ht := summable_of_sum_le (fun x => prod_nonneg fun _ _ => abs_nonneg _) hs
  exact ⟨ht,ht.tsum_le_of_sum_le hs⟩

/-- TREE, lines 228–243, equation (8). The only external input is LNW.
The proof works with all natural capacities, in particular 0 through 100. -/
theorem tree (nw : NashWilliams) (r : V)
    (hc : ∀ (h : ℕ) (a : V → Fin h), Function.Surjective a →
      100*(h-1) ≤ ∑ e, if a (u e) ≠ a (v e) then cap e else 0)
    (f : E → Site d → ℝ) (hf : ∀ e, Fits (cap e) (f e)) (c : E → Site d) :
    Summable (fun x : Rooted (Site d) r => ∏ e, |f e (delta u v c x e)|) ∧
    (∑' x : Rooted (Site d) r, ∏ e, |f e (delta u v c x e)|) ≤ ∏ e, edgeNorm (cap e) (f e) := by
  let _ : Nonempty V := ⟨r⟩
  exact of_packing r (hundred_trees nw u v cap hc) f hf c

end C710.Packing
