module

public import Insertion.StripTransfer

@[expose] public section


/-! C22–C24 and M14–M17 (1175–1205, 1558–1575). A path to a
later mark can leave a minimal finite witness at its last visit.
All bonds after that visit are disjoint from the witness. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical ENNReal

def needs (F : Witness.Family) (z : Point) : Witness.Family := {D | D ∈ F ∧ off D {z} ∉ occurs F}
def supportAt (F : Witness.Family) (x z : Point) : Witness.Family := if z = x then F else needs F z

theorem small_witness {F : Witness.Family} {w : Config} (h : w ∈ occurs F) :
    ∃ D ∈ F, (D:Config) ⊆ w ∧ ∀ z : Point, (∃ e ∈ D, z ∈ e) → D ∈ needs F z := by
  have he : ∃ n : ℕ, ∃ D ∈ F, (D:Config) ⊆ w ∧ D.card = n := by
    obtain ⟨D,hD,hw⟩ := h
    exact ⟨D.card,D,hD,fun _ b => (hw b).1,rfl⟩
  obtain ⟨D,hD,hw,hd⟩ := Nat.find_spec he
  refine ⟨D,hD,hw,?_⟩
  rintro z ⟨e,heD,hz⟩
  refine ⟨hD,?_⟩
  rintro ⟨E,hE,ht⟩
  have hh : E ⊂ D := by
    refine ⟨fun _ b => (ht b).1.1,fun hs => ?_⟩
    exact (ht (hs heD)).1.2 ⟨z,rfl,hz⟩
  have hl := Nat.find_min' he (m:=E.card) ⟨E,hE,fun _ h => hw (hh.1 h),rfl⟩
  rw [← hd] at hl
  exact (card_lt_card hh).not_ge hl

theorem last_leave {x b : Point} {F : Witness.Family} {w B : Config}
    (hf : w ∈ occurs F) (hc : Conn (w \ B) x b) :
    ∃ z, w ∈ occurs (Witness.join (supportAt F x z) (reach B z b)) := by
  obtain ⟨D,hD,hw,ht⟩ := small_witness hf
  have he (z) (h : z = x ∨ ∃ e ∈ D, z ∈ e) : D ∈ supportAt F x z := by
    unfold supportAt
    split
    · exact hD
    exact ht _ (h.resolve_left (by assumption))
  have hh : ∃ z, D ∈ supportAt F x z ∧ Conn ((w \ B) \ D) z b := by
    refine follow (P:=fun y => ∃ z, D ∈ supportAt F x z ∧ Conn ((w \ B) \ D) z y)
      hc ⟨x,he x (.inl rfl),.rfl⟩ ?_
    rintro u v ⟨z,hz,h⟩ e
    by_cases hk : s(u,v) ∈ D
    · exact ⟨v,he v (.inr ⟨_,hk,by simp⟩),.rfl⟩
    exact ⟨z,hz,h.trans (Cut.link ⟨e,hk⟩)⟩
  obtain ⟨z,hz,⟨a⟩⟩ := hh
  obtain ⟨hs,ha⟩ := Tails.witness a
  exact ⟨z,joined_mem.mpr ⟨D,hz,_,⟨fun _ h => (hs h).1.2,ha⟩,
    Finset.disjoint_left.mpr (fun _ h h' => (hs h').2 h),hw,fun _ h => (hs h).1.1⟩⟩

def attachPrice (p : unitInterval) (F : Witness.Family) (B : Config) (x b : Point) :=
  ∑' z, hit p (supportAt F x z) * restricted p B z b

theorem attach_sum (hp : p < pc nnSteps) (F : Witness.Family) (B : Config) (x b : Point) :
    Summable fun z => hit p (supportAt F x z) * restricted p B z b := by
  apply (tau_shift hp b).1.of_nonneg_of_le (fun z =>
    mul_nonneg (hit_nn _ _) (res_nn _ _ _ _))
  intro z
  refine (mul_le_of_le_one_left (res_nn _ _ _ _)
    (show hit p (supportAt F x z) ≤ 1 from
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)).trans ?_
  exact (res_tau p B z b).trans (measureReal_mono fun _ h => Reachable.symm h)

theorem attach_bound (hp : p < pc nnSteps) (hb : (p:ℝ) ≤ 1/2) (F : Witness.Family)
    (B : Config) (x b : Point) :
    (law p).real (occurs F ∩ {w | Conn (w \ B) x b}) ≤ attachPrice p F B x b := by
  have hn (z) : 0 ≤ hit p (supportAt F x z) * restricted p B z b :=
    mul_nonneg (hit_nn _ _) (res_nn _ _ _ _)
  let G := fun z => occurs (Witness.join (supportAt F x z) (reach B z b))
  have hu : occurs F ∩ {w | Conn (w \ B) x b} ⊆ ⋃ z, G z :=
    fun _ h => Set.mem_iUnion.mpr (last_leave h.1 h.2)
  rw [attachPrice,← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn),measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_tsum_of_nonneg hn
    (attach_sum hp F B x b)]
  apply (measure_mono hu).trans
  apply (measure_iUnion_le _).trans
  refine ENNReal.tsum_le_tsum fun z => ?_
  have h := ENNReal.ofReal_le_ofReal ((bk hb (supportAt F x z) (reach B z b)).trans
    (mul_le_mul_of_nonneg_left (reach_le p B z b) measureReal_nonneg))
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h

end C710.NoBLE.Directed.Spatial.Cut.Strip
