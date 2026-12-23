module

public import C710.Proofs.ExteriorGraphs
public import C710.Proofs.InteriorGraphs

@[expose] public section


/-! Tonelli removes the identified variable before the H comparison. -/

noncomputable section
namespace C710.Isolation.Deco

open Marks Packing Routes Blocks
open scoped ENNReal

variable {d : ℕ} {D : Deco d} {dual : Bool} {s : Finset (Site d)} {w : Site d → ℝ}

variable {P Q : Piece} {U V R : ℝ≥0∞}

/-- L16, lines 211–226. Use one enumerated graph. -/
theorem represented.one (h : D.represented dual s w P U) :
    represents (realizes D.S D.p dual D.a D.b s w) P none U := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,0,ha,rfl,by simpa using hb⟩

/-- L16, lines 188–189 and 264–275. Combine the two graph comparisons. -/
theorem represented.two (h : D.represented dual s w P U)
    (h' : D.represented dual s w Q V) (hr : R ≤ U + V) :
    represents (realizes D.S D.p dual D.a D.b s w) P (some Q) R := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨c,hc,hd⟩ := h'
  exact ⟨a,c,ha,hc,hr.trans (add_le_add hb hd)⟩

/-- L16, lines 188–189 and 202–209. When the first mark lands on the
identification, H contributes zero and any allowed H estimate suffices. -/
theorem zero_bhb : D.represented dual s w .bhb 0 :=
  ⟨_,⟨5,8,fun _ => false,fun _ => 0,by decide,rfl⟩,bot_le⟩

variable (D) {n i : ℕ}

/-- L16, lines 188–189. Remove the variable identified with u.2.
The fixed factors allow either a one-ended or a two-ended block. -/
theorem remove_glue (k : ℕ) (u : Pair d) (A B : ℝ≥0∞) (C : Pair d → ℝ≥0∞) :
    (∑' v, A * (B * D.branch k u v * C v)) =
      if D.e = (k,true) then 0
      else ∑' t, ∑' z, A * (B * D.hook k u t z * C (u.2,t)) := by
  rw [ENNReal.tsum_prod',tsum_eq_single u.2]
  · by_cases he : D.e = (k,true)
    · simp [branch,he]
    simp only [branch,ite_true,ite_eq_right he,
      ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  intro y hy
  simp [branch,Ne.symm hy]

/-- L16, lines 188–189 and 211–218. Sum the second block with any
fixed prefix and suffix, separating the two crossing patterns. -/
theorem crossing_sum (hi : i < n) (u : Pair d) (A B : ℝ≥0∞) (C : Pair d → ℝ≥0∞) :
    (∑' v, A * (B * (D.chain n).Q i u v * C v)) ≤
      (∑' v, A * (B * D.quad (2*i+2) u v * C v)) +
      if D.e = (2*i+2,true) then 0
      else ∑' t, ∑' z, A * (B * D.hook (2*i+2) u t z * C (u.2,t)) := by
  rw [← remove_glue,← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro v
  rw [← mul_add,← add_mul,← mul_add]
  exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl (D.split hi u v)) le_rfl)

/-- L16, lines 214–218 and 264–275. The common one-ended pair
comparison, including a possible second mark on either layer. -/
theorem pair_sum (hn : D.e ≠ D.f) (hi : i < n) (k : ℕ) (hkj : k ≠ 2*i+2)
    (hk : D.e.1 ≠ k) (hj : D.e.1 ≠ 2*i+2) (r : Bool) (c : Pair d) :
    represents (realizes D.S D.p dual D.a D.b s w) .bq (some .bh)
      (∑' u, ∑' v, D.rail k r c u * (D.chain n).Q i u v) := by
  apply (bq_sum hn k _ hkj hk hj r c).two (bh_sum hn k _ hkj hk hj r c)
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro u
  have h : D.e ≠ (2*i+2,true) := fun he => hj (congrArg Prod.fst he)
  simpa only [ite_eq_right h,mul_one,one_mul] using
    D.crossing_sum hi u 1 (D.rail k r c u) (fun _ => 1)

end C710.Isolation.Deco
