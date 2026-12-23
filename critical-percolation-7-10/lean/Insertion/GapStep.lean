module

public import Insertion.GapBand

@[expose] public section


/-! M17–M19 (1159–1533, 1571–1575). Evaluate the bound for the two open convolutions of a mass step. -/
noncomputable section
namespace C710.NoBLE.Directed.Spatial.Cut.Strip
open Orbit Numeric Finset MeasureTheory Lace Percolation SimpleGraph
open Continuation.Derivative
variable {p : unitInterval} {hp : p < pc nnSteps} {j : Fin 6}
open C710.Diagrams StartingPoint
open scoped ENNReal
open scoped Classical
open Finite.Floor
open ReturnCertificate.Sharp

def stepBand (j : Fin 6) (s d c : ℝ) :=
  (commonBase j s d c+splitBase j s d c)*bandOne j +
  (mD j*d+splitBase j s d c)*bandTwo j +
  d/2*(closedPrice j*bandTwo j + 42/100*bandPlus j)

variable {s d c : ℝ}

theorem Band.nonneg {p : unitInterval} {f : ℕ → Test} {a : ℝ}
    (hb : Band f a) (hf : Layers p f) : 0 ≤ a := by
  have h : 0 ≤ adj (f 1) 0 + adj (f 2) 0 :=
    add_nonneg (sum_nonneg fun i _ => hf.nn 1 _) (sum_nonneg fun i _ => hf.nn 2 _)
  linarith only [h,hb 0]

theorem step_band (h : Zone p j) (hr : Strong p j) (hs : 0 ≤ s) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (D : Finset Point) : Band (stepLayer p j s d c D) (stepBand j s d c) := by
  have hm := mD_nn j
  have hl := mass_nn j
  have ht := (reduced_nn _ _ _).trans (cube_tight h (Plaquette.ne_zero firstDir))
  have hu := (reduced_nn _ _ _).trans (cube_origin h)
  have hb : 0 ≤ splitBase j s d c := by unfold splitBase; positivity
  have ha : 0 ≤ commonBase j s d c := by unfold commonBase; positivity
  obtain ⟨h₁,h₂,h₃⟩ := bands h hr
  have hp := h₂.shifts (h₂.nonneg (pile_layers h.sub 2)) D
    (w:=fun y => puncture p y * reduced p 2 y) (fun y => mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)) (paired_legs h D)
  have hq := h₃.shifts (h₃.nonneg (plus_layers h.sub)) D
    (w:=fun y => reduced p 2 y ^ 2) (fun y => sq_nonneg _) (square_legs h D)
  exact ((h₁.scale (add_nonneg ha hb)).add (h₂.scale (add_nonneg (mul_nonneg hm hd) hb))).add
    ((hp.add hq).scale (div_nonneg hd (by norm_num)))

theorem step_mono (h : Zone p j) (hd : 0 ≤ d) (s c : ℝ) (A : Finset Point) :
    Monotone (fun K => stepLayer p j s d c (differences K A)) := by
  intro B D he n x
  have hh : differences B A ⊆ differences D A :=
    biUnion_mono fun _ _ => by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨y,he hy,rfl⟩
  unfold stepLayer
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (div_nonneg hd (by norm_num)))
  · exact sum_le_sum_of_subset_of_nonneg hh fun y _ _ => mul_nonneg
      (mul_nonneg (puncture_nn _ _) (reduced_nn _ _ _)) (reduced_nn _ _ _)
  exact sum_le_sum_of_subset_of_nonneg hh fun y _ _ =>
    mul_nonneg (sq_nonneg _) ((plus_layers h.sub).nn _ _)

end C710.NoBLE.Directed.Spatial.Cut.Strip
