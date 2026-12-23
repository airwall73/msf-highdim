module

public import C710.Proofs.HKSDifference
public import C710.Proofs.Inversion
public import C710.Proofs.Reduction

@[expose] public section


/-! Section 3. Closure of the three-function bootstrap on the spread-out graphs. -/
noncomputable section
namespace C710.HKS

open MeasureTheory Filter Topology Finset Lace Criterion Bootstrap
open scoped ENNReal

variable {d : ℕ} {S : Set (Site d)} {p q r a : unitInterval} {T : Site d → ℝ}

def Inside (S : Set (Site d)) (p : unitInterval) : Prop :=
  z S p ≤ 101/100 ∧ g2 S p ≤ 109/100 ∧ g3 S p ≤ 270/100

def Improved (S : Set (Site d)) (p : unitInterval) : Prop :=
  z S p ≤ 1006/1000 ∧ g2 S p ≤ 1074/1000 ∧ g3 S p ≤ 239/100

/-- HKS through S12, lines 441–501. The graph-specific initialization and
improvement tests include the diagram estimates and rational substitution. -/
structure Tests (S : Set (Site d)) : Prop where
  initial : ∀ p, z S p = 1 → z S p < zc S → Improved S p
  improve : ∀ p, 1 ≤ z S p → z S p < zc S → Inside S p → Improved S p

def gate (S : Set (Site d)) (p : unitInterval) :=
  max (z S p - 101/100) (max (g2 S p - 109/100) (g3 S p - 270/100))

theorem gate_le : gate S p ≤ 0 ↔ Inside S p := by
  simp only [gate,Inside,max_le_iff,sub_nonpos]

theorem gate_lt (hi : Improved S p) : gate S p < 0 := by
  obtain ⟨h1,h2,h3⟩ := hi
  simp only [gate,max_lt_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem z_mono (hq : q ≤ p) : z S q ≤ z S p :=
  mul_le_mul_of_nonneg_left (show (q:ℝ) ≤ p from hq) (Nat.cast_nonneg _)

theorem start_point (hz : 1 ≤ z S p) : ∃ a ≤ p, z S a = 1 := by
  have hm : 0 < (degree S : ℝ) := by
    by_contra! hh
    exact (zero_lt_one.trans_le hz).not_ge (mul_nonpos_of_nonpos_of_nonneg hh p.property.1)
  have ha := (div_le_iff₀' hm).mpr (show 1 ≤ (degree S : ℝ) * (p:ℝ) from hz)
  refine ⟨⟨1 / degree S, by positivity,ha.trans p.property.2⟩,ha,?_⟩
  change (degree S : ℝ) * (1 / degree S) = 1
  field_simp

/-- S13, lines 502–506. At a first contact the improvement test forces
all three functions back into the strict interior. -/
theorem close (hd : 0 < d) (h : Admissible S) (hne : S.Nonempty) (t : Tests S)
    (hb : ∀ q, Tails.ConnectionBK S q) (hs : Summable (tau S p))
    (hz : 1 ≤ z S p) (hp : z S p < zc S) : Improved S p := by
  obtain ⟨a,hap,ha⟩ := start_point hz
  have hpc : p < pc S := lt_of_not_ge fun he => hp.not_ge (z_mono he)
  have hc : ContinuousOn (gate S) (Set.Icc a p) :=
    (show ContinuousOn (fun q => z S q - 101/100) (Set.Icc a p) from
      (continuousOn_const.mul continuous_subtype_val.continuousOn).sub continuousOn_const).sup
      (((profile_continuous h hne hpc hs a).sub continuousOn_const).sup
        ((g3_continuous hd h hne hpc hb hs a).sub continuousOn_const))
  apply t.improve p hz hp
  apply gate_le.mp
  by_contra! hpos
  have hi := gate_lt (t.initial a ha ((z_mono hap).trans_lt hp))
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hap hc (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hi.le,hpos.le⟩)
  exact (gate_lt (t.improve q (ha.ge.trans (z_mono hq.1)) ((z_mono hq.2).trans_lt hp)
    (gate_le.mp he.le))).ne he

/-- S13, line 506. Evaluating the supremum gives the pointwise punctured
Fourier ceiling. Positivity comes from the connection matrix. -/
theorem subcritical (hd : 0 < d) (h : Admissible S) (hne : S.Nonempty) (t : Tests S)
    (hb : ∀ q, Tails.ConnectionBK S q) (hs : Marked.SubcriticalSum S) :
    Inversion.Subcritical S := by
  refine ⟨hs,fun p hz hp => ?_⟩
  obtain ⟨hz',h₂,_⟩ := close hd h hne t hb (hs p hp) hz hp
  refine ⟨by linarith,fun k hk hk0 => ⟨positive_fourier h (hs p hp) k,?_⟩⟩
  obtain ⟨C,hc,hg⟩ := generated_gap hd h
  have hpos : 0 < 1-stepSymbol S k :=
    pos_of_mul_pos_right ((pow_pos (frequency_pos hk0) 2).trans_le (hg k hk)) hc.le
  have hprof : profile S p k ≤ g2 S p := le_csSup (profile_bdd h hne p) ⟨k,hk,rfl⟩
  rw [← div_eq_mul_inv,le_div_iff₀' hpos]
  exact hprof.trans (h₂.trans (by norm_num))

theorem allSpread_map {P Q : ∀ {d : ℕ}, Set (Site d) → Prop}
    (f : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → 2 < degree S → P S → Q S)
    (hs : Main.AllSpread P) : Main.AllSpread Q := by
  obtain ⟨h7,h8,h9,hc⟩ := hs
  obtain ⟨hd7,hd8,hd9⟩ := BallCount.degrees
  exact ⟨f _ _ (by decide) (Geometry.ball_admissible 7 4 (by decide)) (by rw [hd7]; decide) h7,
    f _ _ (by decide) (Geometry.ball_admissible 8 3 (by decide)) (by rw [hd8]; decide) h8,
    f _ _ (by decide) (Geometry.ball_admissible 9 3 (by decide)) (by rw [hd9]; decide) h9,
    fun d hd => f d _ hd (Geometry.cube_admissible d)
      ((by decide : 2 < 2186).trans_le (Cube.degree_bounds hd).1) (hc d hd)⟩

/-- SB, lines 513–520. The actual graphs need walk enclosures and the two
HKS tests. LEXP and LBK are reused from the criterion. -/
theorem blocks (lit : ∀ d (S : Set (Site d)), 7 ≤ d → Admissible S → Literature S)
    (hw : Comparison.WalkEstimates) (ht : Main.AllSpread Tests) :
    Main.AllSpread Main.BlockInput := by
  apply Inversion.all_blocks hw
  refine allSpread_map ?_ ht
  intro d S hd h hm t
  exact subcritical (by omega) h ((Set.ncard_pos h.finite).mp (by exact (by decide : 0 < 2).trans hm))
    t (lit d S hd h).bk (lit d S hd h).decay

end C710.HKS
