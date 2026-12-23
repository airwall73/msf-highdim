module

public import Insertion.StripTerminal

@[expose] public section


/-! M14–M19, 1558–1575. The last-visit split holds with a measurable
attachment event in the same configuration. This keeps the dependencies
between the current order and the next marked vertex. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open Witness
open scoped Classical

def tagged (q : Node) (a : Point) : Node := {q with via := {a}}

def firstHit (q : Node) (u a : Point) := occurs (meeting q a u)
def armHit (q : Node) (u a : Point) := markedAt (tagged q a) u a

theorem arm_mono {q : Node} {u a : Point} (ha : a ∈ q.via) :
    markedAt q u a ⊆ armHit q u a := by
  intro w hw
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hw
  refine Set.mem_iUnion.mpr ⟨v,?_⟩
  unfold markedEvent at hv ⊢
  split at hv
  · rename_i h
    rw [ite_eq_left (show u ∉ (tagged q a).via ∧ v ∉ (tagged q a).via ∧ v ≠ u from
      ⟨fun e => h.1 (Set.mem_singleton_iff.mp e ▸ ha),
       fun e => h.2.1 (Set.mem_singleton_iff.mp e ▸ ha), h.2.2⟩)]
    exact hv
  contradiction

def share (q : Node) (u a : Point) (w : Config) :=
  ind (firstHit q u a) w + ind (armHit q u a) w / 2

theorem share_nn (q : Node) (u a : Point) (w : Config) : 0 ≤ share q u a w :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (div_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by norm_num))

theorem share_count (hp : p < pc nnSteps) (q : Node) (u : Point)
    {A : Finset Point} (hA : q.via = (A:Vert)) :
    ∀ᵐ w ∂law p, w ∈ stop q.block q.via q.origin u → 1 ≤ ∑ a ∈ A, share q u a w := by
  filter_upwards [marks hp q u] with w hw
  intro hh
  have hn : ∀ a, 0 ≤ share q u a w := fun a => share_nn _ _ _ _
  by_cases he : w ∈ shared q u
  · obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp he
    refine le_trans ?_ (single_le_sum (f:=fun a => share q u a w) (fun a _ => hn a)
      (show a ∈ A by rw [hA] at ha; exact ha))
    have ht : w ∈ firstHit q u a := h
    exact le_add_of_le_of_nonneg (by simp [ind,ht] : (1:ℝ) ≤ ind (firstHit q u a) w)
      (div_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by norm_num))
  obtain ⟨a,ha,b,hb,hd,h₁,h₂⟩ := hw ⟨hh,he⟩
  have half (c) (hc : c ∈ q.via) (h : w ∈ markedAt q u c) : 1/2 ≤ share q u c w := by
    have ht := arm_mono hc h
    have hz : 0 ≤ ind (firstHit q u c) w := Set.indicator_nonneg (fun _ _ => zero_le_one) _
    unfold share
    rw [show ind (armHit q u c) w = 1 by simp [ind,ht]]
    exact le_add_of_nonneg_left hz
  have hs : ({a,b} : Finset Point) ⊆ A := by
    rw [hA] at ha hb
    exact insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun c => share q u c w)
    hs (fun c _ _ => hn c))
  rw [sum_pair hd]
  linarith only [half a ha h₁,half b hb h₂]

def jointPrice (p : unitInterval) (q : Node) (u a : Point) (E : Event) :=
  (law p).real (E ∩ firstHit q u a) + (law p).real (E ∩ armHit q u a)/2

theorem joint_bound (hp : p < pc nnSteps) (q : Node) (u : Point)
    {A : Finset Point} (hA : q.via = (A:Vert)) {E : Event} (hE : MeasurableSet E) :
    (law p).real (E ∩ stop q.block q.via q.origin u) ≤
      ∑ a ∈ A, jointPrice p q u a E := by
  let S := E ∩ stop q.block q.via q.origin u
  let F := fun a => E ∩ firstHit q u a
  let G := fun a => E ∩ armHit q u a
  have hs : MeasurableSet S := hE.inter (((early_meas _ _ _).comp (mask_meas _)).setOf)
  have hf (a) : MeasurableSet (F a) := hE.inter (Witness.measurable _)
  have hg (a) : MeasurableSet (G a) := hE.inter (marked_meas _ _ _)
  let f := fun a w => ind (F a) w + ind (G a) w / 2
  have hi (a) : Integrable (f a) (law p) :=
    ((integrable_const _).indicator (hf a)).add (((integrable_const _).indicator (hg a)).div_const 2)
  have hx : ∀ᵐ w ∂law p, ind S w ≤ ∑ a ∈ A, f a w := by
    filter_upwards [share_count hp q u hA] with w hw
    by_cases he : w ∈ E
    · have ht (a) : f a w = share q u a w := by
        simp [f,F,G,ind,share,Set.indicator,he]
      simp only [ht]
      by_cases hu : w ∈ stop q.block q.via q.origin u
      · simpa only [ind,Set.indicator_of_mem (show w ∈ S from ⟨he,hu⟩)] using hw hu
      rw [ind,Set.indicator_of_notMem (show w ∉ S from fun h => hu h.2)]
      exact sum_nonneg fun _ _ => share_nn _ _ _ _
    simp [f,F,G,S,ind,Set.indicator,he]
  have he := integral_mono_ae ((integrable_const _).indicator hs)
    (integrable_finsetSum A (fun a _ => hi a)) hx
  rw [integral_finsetSum _ (fun a _ => hi a)] at he
  have eq (a) : (∫ w, f a w ∂law p) = jointPrice p q u a E := by
    unfold f
    rw [integral_add ((integrable_const _).indicator (hf a))
      (((integrable_const _).indicator (hg a)).div_const 2),integral_div]
    simp only [ind,integral_indicator_const _ (hf a),integral_indicator_const _ (hg a),
      smul_eq_mul,mul_one]
    rfl
  simpa only [eq,ind,integral_indicator_const _ hs,smul_eq_mul,mul_one] using! he
end C710.NoBLE.Directed.Spatial.Cut.Strip
